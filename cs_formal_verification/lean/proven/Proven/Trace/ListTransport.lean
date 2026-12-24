module
public import Human.Helpers.Core.ExternalStream

@[expose] public section
namespace Airbender.Trace.ListTransport
variable {α β γ : Type} {R : α → β → Prop}
set_option warningAsError true

 theorem mem_right {left : List α} {right : List β} (related : List.Forall₂ R left right)
    {b : β} (member : b ∈ right) : ∃ a ∈ left, R a b := by
  induction related with
  | nil => cases member
  | @cons a b left right head tail ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨a,List.mem_cons_self,head⟩
    · obtain ⟨a,inside,fact⟩ := ih member
      exact ⟨a,List.mem_cons_of_mem _ inside,fact⟩

 theorem map_eq {left : List α} {right : List β} (related : List.Forall₂ R left right)
    (f : α → γ) (g : β → γ) (same : ∀ a b, R a b → f a = g b) : left.map f = right.map g := by
  induction related with
  | nil => rfl
  | cons head tail ih => exact congrArg₂ List.cons (same _ _ head) ih

 theorem flatMap_eq {left : List α} {right : List β} (related : List.Forall₂ R left right)
    (f : α → List γ) (g : β → List γ) (same : ∀ a b, R a b → f a = g b) : left.flatMap f = right.flatMap g := by
  induction related with
  | nil => rfl
  | cons head tail ih => exact congrArg₂ List.append (same _ _ head) ih

 theorem filter {left : List α} {right : List β} (related : List.Forall₂ R left right)
    (f : α → Bool) (g : β → Bool) (same : ∀ a b, R a b → f a = g b) :
    List.Forall₂ R (left.filter f) (right.filter g) := by
  induction related with
  | nil => exact .nil
  | @cons a b left right head tail ih =>
    simp only [List.filter_cons,same a b head]
    split
    · exact .cons head ih
    · exact ih

 theorem length_eq {left : List α} {right : List β} (related : List.Forall₂ R left right) :
    left.length = right.length := by
  induction related with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

 theorem filter_length {left : List α} {right : List β} (related : List.Forall₂ R left right)
    (f : α → Bool) (g : β → Bool) (same : ∀ a b, R a b → f a = g b) :
    (left.filter f).length = (right.filter g).length :=
  length_eq (filter related f g same)

 theorem drop {left : List α} {right : List β} (related : List.Forall₂ R left right) (n : Nat) :
    List.Forall₂ R (left.drop n) (right.drop n) := by
  induction n generalizing left right with
  | zero => exact related
  | succ n ih =>
    cases related with
    | nil => exact .nil
    | cons _ tail => exact ih tail

 theorem stream {left : List α} {right : List β} (related : List.Forall₂ R left right)
    (clock : α → Nat) (nextClock : β → Nat) (read : α → Bool) (nextRead : β → Bool)
    (response : α → BitVec 32) (nextResponse : β → BitVec 32)
    (clocks : ∀ a b, R a b → clock a = nextClock b)
    (reads : ∀ a b, R a b → read a = nextRead b)
    (responses : ∀ a b, R a b → response a = nextResponse b)
    (input : List (BitVec 32)) (ports : ExternalStream.Ports clock read response left input) :
    ExternalStream.Ports nextClock nextRead nextResponse right input := by
  intro b member selected
  obtain ⟨a,present,pair⟩ := mem_right related member
  have oldRead : read a = true := (reads a b pair).trans selected
  have index : ExternalStream.index clock read left a = ExternalStream.index nextClock nextRead right b := by
    apply filter_length related
    intro earlier nextEarlier same
    rw [reads _ _ same,clocks _ _ same,clocks a b pair]
  have value := ports a present oldRead
  rw [index,responses a b pair] at value
  exact value

end Airbender.Trace.ListTransport
