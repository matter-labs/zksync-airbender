module
public import Human.Helpers.Context.Model

@[expose] public section
namespace Airbender.Trace.Construction
set_option warningAsError true

/-- Adjacent endpoints of the architectural execution, in its actual step order. -/
def links (initial : α) : List α → List (α × α)
  | [] => []
  | next :: rest => (initial, next) :: links next rest

def endpoint (initial : α) : List α → α
  | [] => initial
  | next :: rest => endpoint next rest

theorem endpoint_append (initial : α) (first second : List α) :
    endpoint initial (first ++ second) = endpoint (endpoint initial first) second := by
  induction first generalizing initial <;> simp_all [endpoint]

theorem links_append (initial : α) (first second : List α) :
    links initial (first ++ second) = links initial first ++ links (endpoint initial first) second := by
  induction first generalizing initial <;> simp_all [links, endpoint]

/-- State matching follows from the constructed execution path. No state-permutation
    certificate is assumed, and repeated states and self loops are allowed. -/
theorem state_permutation (initial : α) (states : List α) :
    (initial :: (links initial states).map Prod.snd).Perm
      (endpoint initial states :: (links initial states).map Prod.fst) := by
  induction states generalizing initial with
  | nil => exact List.Perm.refl _
  | cons next rest ih =>
    exact ((ih next).cons initial).trans (List.Perm.swap _ _ _)

/-- Native token encoding preserves the state permutation constructed from the path. -/
theorem encoded_state_permutation (encode : α → β) (initial : α) (states : List α) :
    (encode initial :: (links initial states).map (fun edge => encode edge.2)).Perm
      (encode (endpoint initial states) :: (links initial states).map (fun edge => encode edge.1)) := by
  simpa only [List.map_cons, List.map_map, Function.comp_def] using
    (state_permutation initial states).map encode

theorem links_length (initial : α) (states : List α) : (links initial states).length = states.length := by
  induction states generalizing initial <;> simp_all [links]

end Airbender.Trace.Construction
