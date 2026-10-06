module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnCoreActual
public import Boltzmann.Molecule.Cutting.Section15MaintrCoreShapesNoFortyFour

/-!
# Original chronological refinement positions of MAINTRDN

Source: arXiv:2408.07818v3, dual Definition 15.9 and Proposition 15.10,
pages 184--185. Unreversing control preserves every original atom set,
recorded pre-state and ordered internal refinement. The following maps
only change the incidence parameter of bookkeeping states; no physical
data, source support, bond identity or phase coordinate is reversed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
variable (M : RawIncidence)

/-- Original atom-identical bookkeeping state of reversed control. -/
def section15MaintrDnOriginalState (state : UpState M.toyReverse) : UpState M :=
  ⟨state.remaining, state.focus, state.anchor⟩

/-- The state and cut at each internal position retain original identities. -/
def section15MaintrDnOriginalEntry (entry : UpState M.toyReverse × Finset M.Atom) :
    UpState M × Finset M.Atom := (M.section15MaintrDnOriginalState entry.1, entry.2)

/-- Exact positionwise correspondence, including pre-states after earlier
internal cuts in a greedy triple. -/
theorem section15MaintrDn_refinementEntries (state : UpState M.toyReverse)
    (pieces : List (Finset M.Atom)) :
    (toyRefinementEntries state pieces).map M.section15MaintrDnOriginalEntry =
      toyRefinementEntries (M.section15MaintrDnOriginalState state) pieces := by
  induction pieces generalizing state with
  | nil => rfl
  | cons C rest ih =>
    simp only [toyRefinementEntries, List.map_cons]
    rw [ih]
    rfl

/-- An actual unreversed action has exactly the same ordered refinements,
not merely the same union of cut atoms. -/
theorem section15MaintrDn_action_entries (op : ToyMainAction M.toyReverse)
    (state : UpState M.toyReverse) :
    (M.section15UnreverseAction op).entries (M.section15MaintrDnOriginalState state) =
      (op.entries state).map M.section15MaintrDnOriginalEntry := by
  rw [ToyMainAction.entries, M.section15UnreverseAction_refinement]
  exact (M.section15MaintrDn_refinementEntries state op.refinement).symm

/-- The full original refinement list is the exact ordered image of the
same reversed-control list; multiplicities and positions are retained. -/
theorem section15MaintrDn_core_refinements
    (steps : List (Finset M.Atom × ToyMainAction M.toyReverse)) :
    section15MaintrCoreRefinements
      (steps.map (fun entry => (entry.1, M.section15UnreverseAction entry.2))) =
      (section15MaintrCoreRefinements steps).map M.section15MaintrDnOriginalEntry := by
  induction steps with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.map_cons, section15MaintrCoreRefinements, List.flatMap_cons, List.map_append] at ⊢ ih
    rw [← ih]
    congr 1
    exact M.section15MaintrDn_action_entries entry.2 ⟨entry.1, ∅, ∅⟩

end
end Boltzmann.Molecule.RawIncidence
