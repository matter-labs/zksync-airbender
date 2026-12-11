module
public import Proven.UnifiedReduced.Proth120.InlineSoundness
public import Proven.Final.Trace.UnifiedReduced.Proth120Completeness
public import Proven.Final.Trace.UnifiedReduced.Proth120Padding

@[expose] public section
namespace Airbender.UnifiedReduced.Proth120
open Trace
set_option warningAsError true

theorem inline_trace_soundness : InlineTraceSoundnessClaim := by
  intro trace initial cells tops native increasing upper domain boundary _
  have bounded (s : Fin 2) : tops[s] < 256 := by
    fin_cases s
    · exact lt_trans increasing upper
    · exact upper
  exact ⟨padded_trace_soundness trace initial cells native,
    InlineSoundness.ram_zero tops native bounded domain boundary⟩

theorem inline_trace_soundness_satisfiable : InlineTraceSoundnessSatisfiableClaim := by
  obtain ⟨cells,initial,n,after,admissible,run,one,nonempty,decoded⟩ := execution_completeness_satisfiable
  obtain ⟨native,padded,tops,_,paddedInputs,increasing,upper,domain,boundary,activeEq,fullLength,nativeLength,_⟩ :=
    execution_completeness cells initial n after admissible run
  obtain ⟨r,fetched,_⟩ := decoded
  refine ⟨padded,initial,cells,tops,paddedInputs,increasing,upper,domain,boundary,fullLength,?_,nonempty,r,fetched⟩
  rw [activeEq,nativeLength,one]

end Airbender.UnifiedReduced.Proth120
