module

public import Boltzmann.Molecule.OriginalWeakVelocityEvent
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# The legal original one-O-atom composite weak event


Locked Proposition9.2(1)/(9.14), printed77--78. Both original velocity
and position pairs exclude the unordered serial pairs bottom0/top0 and
bottom1/top1. External positions exclude bottom0 AND top0. These are
literal original-edge exclusions, not a restriction of an ambient AE
identity or the unfiltered C weak-velocity event.

Ten pieces cover the state-dependent event: time, incoming velocity,
outgoing velocity, the two permitted cross velocities together, two
external positions, and four permitted position pairs. The cross OR is
retained inside one test, as in the existing actual O-cross provider.
No global witness, disjointness, source law or collision premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOCompositeWeakEvent

open MeasureTheory

noncomputable section

/-- Original distinct-edge pairs, with both unordered O serial pairs
excluded. The same predicate is used for velocity and position. -/
def legalPair {M : RawIncidence} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) (edge edge' : M.Edge) : Prop :=
  edge ≠ edge' ∧
    ({edge, edge'} : Finset M.Edge) ≠ {p.bottomEdgeAtSlot 0, p.topEdgeAtSlot 0} ∧
    ({edge, edge'} : Finset M.Edge) ≠ {p.bottomEdgeAtSlot 1, p.topEdgeAtSlot 1}

/-- The original-edge event with exactly the printed O exclusions. -/
def event {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom)
    (r radius tstar : ℝ) (center : Position d) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {state | |state.2 atom - tstar| ≤ r ∨
    (∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
      edge' ∈ M.edgesAtAtom atom ∧ legalPair p edge edge' ∧
      ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ r) ∨
    (∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧
      edge ≠ p.bottomEdgeAtSlot 0 ∧ edge ≠ p.topEdgeAtSlot 0 ∧
      ‖(state.1 edge).1 - center‖ ≤ radius) ∨
    ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
      edge' ∈ M.edgesAtAtom atom ∧ legalPair p edge edge' ∧
      ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ radius}

/-- Ten coordinate pieces, in order time; velocity01/23/(03 OR12);
external1/3; position01/03/12/23. Slots are bottom0/bottom1/top0/top1. -/
def pieceEvent {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom)
    (r radius tstar : ℝ) (center : Position d) :
    Fin 10 → Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  ![{state | |state.2 atom - tstar| ≤ r},
    {state | ‖(state.1 (p.bottomEdgeAtSlot 0)).2 -
      (state.1 (p.bottomEdgeAtSlot 1)).2‖ ≤ r},
    {state | ‖(state.1 (p.topEdgeAtSlot 0)).2 -
      (state.1 (p.topEdgeAtSlot 1)).2‖ ≤ r},
    {state | ‖(state.1 (p.bottomEdgeAtSlot 0)).2 -
      (state.1 (p.topEdgeAtSlot 1)).2‖ ≤ r ∨
      ‖(state.1 (p.bottomEdgeAtSlot 1)).2 -
      (state.1 (p.topEdgeAtSlot 0)).2‖ ≤ r},
    {state | ‖(state.1 (p.bottomEdgeAtSlot 1)).1 - center‖ ≤ radius},
    {state | ‖(state.1 (p.topEdgeAtSlot 1)).1 - center‖ ≤ radius},
    {state | ‖(state.1 (p.bottomEdgeAtSlot 0)).1 -
      (state.1 (p.bottomEdgeAtSlot 1)).1‖ ≤ radius},
    {state | ‖(state.1 (p.bottomEdgeAtSlot 0)).1 -
      (state.1 (p.topEdgeAtSlot 1)).1‖ ≤ radius},
    {state | ‖(state.1 (p.bottomEdgeAtSlot 1)).1 -
      (state.1 (p.topEdgeAtSlot 0)).1‖ ≤ radius},
    {state | ‖(state.1 (p.topEdgeAtSlot 0)).1 -
      (state.1 (p.topEdgeAtSlot 1)).1‖ ≤ radius}]

/-- All ten positive majorant events are Borel on the actual raw carrier. -/
theorem measurableSet_pieceEvent {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom)
    (r radius tstar : ℝ) (center : Position d) (i : Fin 10) :
    MeasurableSet (pieceEvent p r radius tstar center i) := by
  fin_cases i
  all_goals dsimp [pieceEvent]
  all_goals first
    | exact measurableSet_le (by fun_prop) measurable_const
    | exact (measurableSet_le
        (show Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
          ‖(state.1 (p.bottomEdgeAtSlot 0)).2 - (state.1 (p.topEdgeAtSlot 1)).2‖)
          from by fun_prop) measurable_const).union
        (measurableSet_le
          (show Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
            ‖(state.1 (p.bottomEdgeAtSlot 1)).2 - (state.1 (p.topEdgeAtSlot 0)).2‖)
            from by fun_prop) measurable_const)

/-- The finite original-edge witnesses impose no new measurability input. -/
theorem measurableSet_event {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom)
    (r radius tstar : ℝ) (center : Position d) :
    MeasurableSet (event p r radius tstar center) := by
  have pairMeasurable
      (f : Definition73AllEdgeRealAssociatedVariables d M → M.Edge → Velocity d)
      (hf : ∀ edge, Measurable (fun state => f state edge)) (radius : ℝ) :
      MeasurableSet {state | ∃ edge edge' : M.Edge,
        edge ∈ M.edgesAtAtom atom ∧ edge' ∈ M.edgesAtAtom atom ∧
        legalPair p edge edge' ∧ ‖f state edge - f state edge'‖ ≤ radius} := by
    simp only [Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion fun edge => MeasurableSet.iUnion fun edge' =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter
          (measurableSet_le ((hf edge).sub (hf edge')).norm measurable_const)))
  have external : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        ∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧
          edge ≠ p.bottomEdgeAtSlot 0 ∧ edge ≠ p.topEdgeAtSlot 0 ∧
          ‖(state.1 edge).1 - center‖ ≤ radius} := by
    simp only [Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion fun edge =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter
          (measurableSet_le (by fun_prop) measurable_const)))
  unfold event
  simp only [Set.ofPred_or]
  exact (measurableSet_le (by fun_prop) measurable_const).union
    ((pairMeasurable (fun state edge => (state.1 edge).2) (fun _ => by fun_prop) r).union
      (external.union
        (pairMeasurable (fun state edge => (state.1 edge).1) (fun _ => by fun_prop) radius)))

private theorem legal_pair_four_distances
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) (f : M.Edge → Velocity d)
    (r : ℝ) (edge edge' : M.Edge)
    (incident : edge ∈ M.edgesAtAtom atom) (incident' : edge' ∈ M.edgesAtAtom atom)
    (legal : legalPair p edge edge') (near : ‖f edge - f edge'‖ ≤ r) :
    ‖f (p.bottomEdgeAtSlot 0) - f (p.bottomEdgeAtSlot 1)‖ ≤ r ∨
    ‖f (p.bottomEdgeAtSlot 0) - f (p.topEdgeAtSlot 1)‖ ≤ r ∨
    ‖f (p.bottomEdgeAtSlot 1) - f (p.topEdgeAtSlot 0)‖ ≤ r ∨
    ‖f (p.topEdgeAtSlot 0) - f (p.topEdgeAtSlot 1)‖ ≤ r := by
  obtain ⟨different, nonserial0, nonserial1⟩ := legal
  rcases OriginalWeakVelocityEvent.incident_eq_one_of_four p edge incident with
    rfl | rfl | rfl | rfl <;>
    rcases OriginalWeakVelocityEvent.incident_eq_one_of_four p edge' incident' with
      rfl | rfl | rfl | rfl
  all_goals first
    | exact False.elim (different rfl)
    | exact False.elim (nonserial0 rfl)
    | exact False.elim (nonserial1 rfl)
    | exact False.elim (nonserial0 (Finset.pair_comm _ _))
    | exact False.elim (nonserial1 (Finset.pair_comm _ _))
    | exact Or.inl near
    | exact Or.inr (Or.inl near)
    | exact Or.inr (Or.inr (Or.inl near))
    | exact Or.inr (Or.inr (Or.inr near))
    | exact Or.inl ((norm_sub_rev _ _).le.trans near)
    | exact Or.inr (Or.inl ((norm_sub_rev _ _).le.trans near))
    | exact Or.inr (Or.inr (Or.inl ((norm_sub_rev _ _).le.trans near)))
    | exact Or.inr (Or.inr (Or.inr ((norm_sub_rev _ _).le.trans near)))

/-- Every state-dependent original legal witness lies in the ten-piece
cover. No all-state collision identity or globally selected pair is used. -/
theorem event_subset_iUnion_pieceEvent
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom)
    (r radius tstar : ℝ) (center : Position d) :
    event p r radius tstar center ⊆ ⋃ i : Fin 10, pieceEvent p r radius tstar center i := by
  intro state member
  apply Set.mem_iUnion.mpr
  rcases member with clock | velocity | external | pair
  · exact ⟨0, clock⟩
  · obtain ⟨edge, edge', incident, incident', legal, near⟩ := velocity
    rcases legal_pair_four_distances p (fun edge => (state.1 edge).2)
      r edge edge' incident incident' legal near with incoming | first | second | outgoing
    · exact ⟨1, incoming⟩
    · exact ⟨3, Or.inl first⟩
    · exact ⟨3, Or.inr second⟩
    · exact ⟨2, outgoing⟩
  · obtain ⟨edge, incident, notBottom, notTop, near⟩ := external
    rcases OriginalWeakVelocityEvent.incident_eq_one_of_four p edge incident with
      rfl | rfl | rfl | rfl
    · exact False.elim (notBottom rfl)
    · exact ⟨4, near⟩
    · exact False.elim (notTop rfl)
    · exact ⟨5, near⟩
  · obtain ⟨edge, edge', incident, incident', legal, near⟩ := pair
    rcases legal_pair_four_distances p (fun edge => (state.1 edge).1)
      radius edge edge' incident incident' legal near with incoming | first | second | outgoing
    · exact ⟨6, incoming⟩
    · exact ⟨7, first⟩
    · exact ⟨8, second⟩
    · exact ⟨9, outgoing⟩

end

end Boltzmann.Molecule.ActualOCompositeWeakEvent
