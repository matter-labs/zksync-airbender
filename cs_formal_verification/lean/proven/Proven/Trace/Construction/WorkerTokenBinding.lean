module
public import Proven.Trace.Construction.WorkerObservations

@[expose] public section
namespace Airbender.Trace.Construction.WorkerSchedule
open Arithmetic
set_option warningAsError true

theorem token_ext {p : Nat} {left right : MemoryToken p}
    (address : left.address = right.address) (time : left.time = right.time) (value : left.value = right.value) :
    left = right := by
  cases left
  cases right
  simp_all

/-- A physical port binding follows from address, clock and canonical word
    equalities. No field-value comparison discards a natural code. -/
theorem token_of_fields {p : Nat} (entry : MemoryToken p) (image : TimedMemory.Image) (cell : Cell)
    (address : entry.address = cell.addressCode) (time : entry.time = Clock.encode (image cell).1)
    (word : entry.word = Word.ofBitVec (image cell).2) :
    entry = token (TimedMemory.nativeImage image) cell := by
  apply token_ext address time
  have value := congrArg (fun value : Word => Nat.pair value.lo value.hi) word
  simpa only [MemoryToken.word,Nat.pair_unpair,Registers.code,token,TimedMemory.nativeImage] using value

end Airbender.Trace.Construction.WorkerSchedule
