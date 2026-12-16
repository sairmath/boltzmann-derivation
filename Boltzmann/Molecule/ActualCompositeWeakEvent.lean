module

public import Boltzmann.Molecule.OriginalWeakVelocityEvent
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# The original one-contact composite weak event


Locked Proposition9.2(1)/(9.14), printed77--78. The four alternatives
are a signed-clock window, an ORIGINAL distinct incident-velocity pair,
an incident position other than the retained bottom0 edge near an external
center, or an ORIGINAL distinct incident-position pair. Witnesses may
depend on the state. The eleven pieces are a cover, not a disjoint
partition or an asserted equality of original edges with distinct slots.

The later gain is C-only. For an O atom the printed serial exclusions
would be necessary; no O gain is asserted by these event definitions.
No source, support, integrability or boundary-nullity premise is used here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCompositeWeakEvent

open MeasureTheory

noncomputable section

/-- Literal original-edge disjunction. The external-position edge cannot
be the retained bottom0 edge; both pair events require distinct edges. -/
def event {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom)
    (r radius tstar : ℝ) (center : Position d) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {state | |state.2 atom - tstar| ≤ r ∨
    state ∈ OriginalWeakVelocityEvent.event atom r ∨
    (∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧ edge ≠ p.bottomEdgeAtSlot 0 ∧
      ‖(state.1 edge).1 - center‖ ≤ radius) ∨
    ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
      edge' ∈ M.edgesAtAtom atom ∧ edge ≠ edge' ∧
      ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ radius}

/-- Eleven actual coordinate pieces: time, original velocity existential,
external positions 1/2/3, then position pairs 01/02/03/12/13/23, with
slot order bottom0/bottom1/top0/top1. -/
def pieceEvent {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom)
    (r radius tstar : ℝ) (center : Position d) :
    Fin 11 → Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  ![{state | |state.2 atom - tstar| ≤ r},
    OriginalWeakVelocityEvent.event atom r,
    {state | ‖(state.1 (p.bottomEdgeAtSlot 1)).1 - center‖ ≤ radius},
    {state | ‖(state.1 (p.topEdgeAtSlot 0)).1 - center‖ ≤ radius},
    {state | ‖(state.1 (p.topEdgeAtSlot 1)).1 - center‖ ≤ radius},
    {state | ‖(state.1 (p.bottomEdgeAtSlot 0)).1 -
      (state.1 (p.bottomEdgeAtSlot 1)).1‖ ≤ radius},
    {state | ‖(state.1 (p.bottomEdgeAtSlot 0)).1 -
      (state.1 (p.topEdgeAtSlot 0)).1‖ ≤ radius},
    {state | ‖(state.1 (p.bottomEdgeAtSlot 0)).1 -
      (state.1 (p.topEdgeAtSlot 1)).1‖ ≤ radius},
    {state | ‖(state.1 (p.bottomEdgeAtSlot 1)).1 -
      (state.1 (p.topEdgeAtSlot 0)).1‖ ≤ radius},
    {state | ‖(state.1 (p.bottomEdgeAtSlot 1)).1 -
      (state.1 (p.topEdgeAtSlot 1)).1‖ ≤ radius},
    {state | ‖(state.1 (p.topEdgeAtSlot 0)).1 -
      (state.1 (p.topEdgeAtSlot 1)).1‖ ≤ radius}]

/-- Each covering piece is Borel on the unchanged original raw carrier. -/
theorem measurableSet_pieceEvent {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom)
    (r radius tstar : ℝ) (center : Position d) (i : Fin 11) :
    MeasurableSet (pieceEvent p r radius tstar center i) := by
  fin_cases i
  · dsimp [pieceEvent]
    exact measurableSet_le (by fun_prop) measurable_const
  · exact OriginalWeakVelocityEvent.measurableSet_event atom r
  all_goals
    dsimp [pieceEvent]
    exact measurableSet_le (by fun_prop) measurable_const

/-- Original existential witnesses cause no extra measurable-event input. -/
theorem measurableSet_event {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom)
    (r radius tstar : ℝ) (center : Position d) :
    MeasurableSet (event p r radius tstar center) := by
  have external : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        ∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧ edge ≠ p.bottomEdgeAtSlot 0 ∧
          ‖(state.1 edge).1 - center‖ ≤ radius} := by
    simp only [Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion fun edge =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        (measurableSet_le (by fun_prop) measurable_const))
  have pairs : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
          edge' ∈ M.edgesAtAtom atom ∧ edge ≠ edge' ∧
          ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ radius} := by
    simp only [Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion fun edge => MeasurableSet.iUnion fun edge' =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter
          (measurableSet_le (by fun_prop) measurable_const)))
  unfold event
  simp only [Set.ofPred_or]
  exact (measurableSet_le (by fun_prop) measurable_const).union
    ((OriginalWeakVelocityEvent.measurableSet_event atom r).union (external.union pairs))

/-- Genuine original incident-edge coverage yields eleven positive pieces.
Only inclusion is needed; no pair or branch is selected uniformly in state. -/
theorem event_subset_iUnion_pieceEvent
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom)
    (r radius tstar : ℝ) (center : Position d) :
    event p r radius tstar center ⊆ ⋃ i : Fin 11, pieceEvent p r radius tstar center i := by
  intro state member
  apply Set.mem_iUnion.mpr
  rcases member with clock | velocity | external | pair
  · exact ⟨0, clock⟩
  · exact ⟨1, velocity⟩
  · obtain ⟨edge, incident, different, near⟩ := external
    rcases OriginalWeakVelocityEvent.incident_eq_one_of_four p edge incident with
      rfl | rfl | rfl | rfl
    · exact False.elim (different rfl)
    · exact ⟨2, near⟩
    · exact ⟨3, near⟩
    · exact ⟨4, near⟩
  · obtain ⟨edge, edge', incident, incident', different, near⟩ := pair
    rcases OriginalWeakVelocityEvent.incident_eq_one_of_four p edge incident with
      rfl | rfl | rfl | rfl <;>
      rcases OriginalWeakVelocityEvent.incident_eq_one_of_four p edge' incident' with
        rfl | rfl | rfl | rfl
    all_goals first
      | exact False.elim (different rfl)
      | exact ⟨5, near⟩
      | exact ⟨6, near⟩
      | exact ⟨7, near⟩
      | exact ⟨8, near⟩
      | exact ⟨9, near⟩
      | exact ⟨10, near⟩
      | exact ⟨5, (norm_sub_rev _ _).le.trans near⟩
      | exact ⟨6, (norm_sub_rev _ _).le.trans near⟩
      | exact ⟨7, (norm_sub_rev _ _).le.trans near⟩
      | exact ⟨8, (norm_sub_rev _ _).le.trans near⟩
      | exact ⟨9, (norm_sub_rev _ _).le.trans near⟩
      | exact ⟨10, (norm_sub_rev _ _).le.trans near⟩

end

end Boltzmann.Molecule.ActualCompositeWeakEvent
