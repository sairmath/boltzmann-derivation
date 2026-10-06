module

public import Boltzmann.Molecule.Cutting.ToyMainCount

/-!
# Concatenation of existing chronological free-cut records

The second block starts at the actual survivor state after the first
block's cuts. Its focus and anchor remain the same bookkeeping fields
specified by the existing refinement recorder.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- Recording concatenated cut lists is the concatenation of their actual
records, with the second block starting after all earlier cuts. No legal
UP/DOWN execution or output shape is asserted by this list identity. -/
theorem toyRefinementEntries_append (M : RawIncidence) (st : M.UpState)
    (first second : List (Finset M.Atom)) :
    toyRefinementEntries st (first ++ second) =
      toyRefinementEntries st first ++
        toyRefinementEntries
          { st with remaining := first.foldl (fun S T => S \ T) st.remaining } second := by
  induction first generalizing st with
  | nil => rfl
  | cons cut rest ih =>
      simp only [List.cons_append, toyRefinementEntries, List.foldl_cons]
      rw [ih]

end Boltzmann.Molecule.RawIncidence
