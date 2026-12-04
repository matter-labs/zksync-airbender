module
public import Human.RV32
public import Human.Spec
public import Human.SpecBlake
public import Human.SpecMerkle
public import DelegationsTest
public import Image
public import ImageMop

@[expose] public section
open RV

/-! Sanity check of human/RV32 (compiled, not a proof): run both images concretely from address 0 for a few inputs
and compare the outputs with a direct computation. Prints one line per run and exits 1 on a mismatch. -/

def P : Nat := 2 ^ 31 - 1
def p : Nat := BabyBearP

/-- Memory: the image (zero elsewhere). -/
def mem0 (bytes : Array (BitVec 8)) : Word → BitVec 8 := fun a =>
  if h : a.toNat < bytes.size then bytes[a.toNat] else 0

/-- Ext4 product on limbs `(c0.c0, c0.c1, c1.c0, c1.c1)` (`w⁴ = 11`, the table of `ext4.rs`). -/
def mul4 (a b : List Nat) : List Nat :=
  let g := fun i => a.getD i 0
  let h := fun i => b.getD i 0
  [(g 0 * h 0 + 11 * (g 1 * h 1 + g 2 * h 3 + g 3 * h 2)) % p,
   (g 0 * h 1 + g 1 * h 0 + g 2 * h 2 + 11 * (g 3 * h 3)) % p,
   (g 0 * h 2 + 11 * (g 1 * h 3) + g 2 * h 0 + 11 * (g 3 * h 1)) % p,
   (g 0 * h 3 + g 1 * h 2 + g 2 * h 1 + g 3 * h 0) % p]

def add4 (a b : List Nat) : List Nat := (a.zip b).map fun (x, y) => (x + y) % p

/-- `∑_{i < 32} cᵢ yⁱ`, `cᵢ = (i + 1, 2 i + 3, i², 7)`, by Horner. -/
def poly4 (y : List Nat) : List Nat :=
  (List.range 32).reverse.foldl (fun acc i => add4 (mul4 acc y) [i + 1, 2 * i + 3, i ^ 2, 7]) [0, 0, 0, 0]

/-- Blake2s (7 rounds) of the five input words: the first two digest words. -/
def blake2 (x : Nat) (y : List Nat) : List Nat :=
  let d := Spec.blake5 #v[BitVec.ofNat 32 x, BitVec.ofNat 32 y[0]!, BitVec.ofNat 32 y[1]!, BitVec.ofNat 32 y[2]!,
    BitVec.ofNat 32 y[3]!]
  [d[0].toNat, d[1].toNat]

def expected (x : Nat) (y : List Nat) : List Nat :=
  [(3 * x + 1) % 2 ^ 32, ((List.range 100).map fun i => Spec.coeffNat i * x ^ i).sum % P] ++ poly4 y ++ blake2 x y

/-- The memory a run touches (the stack top, the copied `.rodata`, `.bss`) as an array, so that a long run does
not pile up `write` closures (test code only: the steps themselves are `RV.step`). -/
def lo : Nat := 0x13ff800
def hi : Nat := 0x1401200
def window (m : Word → BitVec 8) : Array (BitVec 8) :=
  (Array.range (hi - lo)).map fun i =>
    if lo + i < 0x1400400 ∨ 0x1401000 ≤ lo + i then m (BitVec.ofNat 32 (lo + i)) else 0

/-- `RV.run` in chunks of 100 steps (until `halt`), flattening registers and memory in between. -/
def runFlat (base : Word → BitVec 8) (k : Nat) (s : State) (halt : Nat) : IO (Option State) := do
  let mut s := s
  for c in [0:k] do
    if s.pc.toNat = halt then break
    match run 100 s with
    | none => return none
    | some s' =>
      let regs : Array Word := (Array.range 32).map fun i => s'.regFile (BitVec.ofNat 5 i)
      let arr ← IO.lazyPure fun _ => window s'.mem
      if arr.size = 0 then return none
      s := { s' with mem := fun a => if lo ≤ a.toNat ∧ a.toNat < hi then arr[a.toNat - lo]! else base a,
                     regFile := fun i => regs[i.toNat]! }
      if (← IO.getEnv "RUN_DEBUG").isSome then IO.eprintln s!"chunk {c} pc {s.pc.toNat}"
  return some s

/-- The right Fiat–Shamir claim: `poly4` at the challenge (the first four digest words, mod `p`). -/
def claim (x : Nat) (y : List Nat) : List Nat :=
  let d := Spec.blake5 #v[BitVec.ofNat 32 x, BitVec.ofNat 32 y[0]!, BitVec.ofNat 32 y[1]!, BitVec.ofNat 32 y[2]!,
    BitVec.ofNat 32 y[3]!]
  poly4 [d[0].toNat % p, d[1].toNat % p, d[2].toNat % p, d[3].toNat % p]

def seed (x : Nat) (y : List Nat) : Vector Word 8 :=
  Spec.blake5 #v[BitVec.ofNat 32 x, BitVec.ofNat 32 y[0]!, BitVec.ofNat 32 y[1]!, BitVec.ofNat 32 y[2]!,
    BitVec.ofNat 32 y[3]!]

/-- A Merkle path of `d` levels (sides alternating, pseudo-random siblings). -/
def path (x d : Nat) : List Spec.MerkleStep :=
  (List.range d).map fun k => (BitVec.ofNat 32 (k % 2 * (x + 7)),
    Vector.ofFn fun i : Fin 8 => BitVec.ofNat 32 ((x + 1) * 2654435761 * (k + 3) + i.val * 40503))

/-- The ways a run can go: all right; a wrong claim; a wrong root; too deep a path (33 levels). -/
inductive Case | ok | badClaim | badRoot | tooDeep
deriving BEq

def input (x : Nat) (y : List Nat) (c : Case) : List Word :=
  let v := if c == .badClaim then (claim x y).modifyHead (· + 1) else claim x y
  let pth := path x (if c == .tooDeep then 33 else 3)
  let root := Spec.merkleRoot (seed x y) pth
  let root := if c == .badRoot then root.set 0 (root[0] + 1) else root
  (x :: y ++ v).map (BitVec.ofNat 32 ·) ++ Spec.pathInput root pth

/-- A failing case must end in `zksync_os_finish_error`: the run gets stuck. -/
def runBad (name : String) (bytes : Array (BitVec 8)) (halt : Nat) (x : Nat) (y : List Nat) (c : Case) :
    IO Bool := do
  let base := mem0 bytes
  let s0 : State := { pc := 0, regFile := fun _ => 0, mem := base, input := input x y c }
  let what := match c with | .badClaim => "wrong claim" | .badRoot => "wrong root" | _ => "33 levels"
  match ← runFlat base 4000 s0 halt with
  | none => IO.println s!"{name} x = {x}, {what}: stuck OK"; return true
  | some s => IO.println s!"{name} x = {x}, {what}: pc = {s.pc.toNat} MISMATCH"; return false

def runOne (name : String) (bytes : Array (BitVec 8)) (halt : Nat) (x : Nat) (y : List Nat) : IO Bool := do
  let base := mem0 bytes
  let s0 : State := { pc := 0, regFile := fun _ => 0, mem := base, input := input x y .ok }
  match ← runFlat base 4000 s0 halt with
  | none => IO.println s!"{name} x = {x}, y = {y}: stuck"; return false
  | some s =>
    let got := [(s.getReg 10).toNat, (s.getReg 11).toNat % P, (s.getReg 12).toNat, (s.getReg 13).toNat,
      (s.getReg 14).toNat, (s.getReg 15).toNat, (s.getReg 16).toNat, (s.getReg 17).toNat]
    let good := s.pc.toNat == halt && got == expected x y
    IO.println s!"{name} x = {x}, y = {y}: pc = {s.pc.toNat}, outputs {got}, expected {expected x y} {if good then "OK" else "MISMATCH"}"
    return good

def main : IO UInt32 := do
  let mut ok ← delegationChecks
  for (x, y) in [(0, [0, 0, 0, 0]), (5, [1, 2, 3, 4]), (123456789, [p - 1, 7, 0, 1234567]), (P, [5, p - 2, 11, 0])] do
    ok := (← runOne "app    " Image.bytes Image.halt x y) && ok
    ok := (← runOne "app_mop" ImageMop.bytes ImageMop.halt x y) && ok
    for c in [Case.badClaim, .badRoot, .tooDeep] do
      ok := (← runBad "app    " Image.bytes Image.halt x y c) && ok
      ok := (← runBad "app_mop" ImageMop.bytes ImageMop.halt x y c) && ok
  return if ok then 0 else 1
