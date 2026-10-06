module

public import Boltzmann.Molecule.Cutting.Prop1217
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite

/-!
# Original weak velocity events and the six literal local pairs


Locked Proposition9.2(1)/(9.14)/(9.21), printed77--78, and the existing
pointwise Definition12.16 predicate. The close pair is allowed to depend
on the original state. Every distinct incident edge, fixed or free, is
retained. A genuine branch presentation covers the event by its six
unordered pairs. No pair is chosen uniformly over the source support.

This is a measurable event and exact predicate/coordinate bridge only.
No collision support, measure identity, algorithmic selection or estimate
is inferred from it. Canonical-exponent specialization requires the
existing splitting data's scale and velocity readers to match exactly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalWeakVelocityEvent

open MeasureTheory
open RawIncidence.Definition73AtomBranchPresentation

noncomputable section

/-- Existence of a close DISTINCT pair among the actual incident edges. -/
def event {M : RawIncidence} {d : ℕ} (atom : M.Atom) (r : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {state | ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
    edge' ∈ M.edgesAtAtom atom ∧ edge ≠ edge' ∧
      ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ r}

/-- Finite original coordinates make the existential event measurable. -/
theorem measurableSet_event {M : RawIncidence} {d : ℕ}
    (atom : M.Atom) (r : ℝ) : MeasurableSet (event (d := d) atom r) := by
  classical
  unfold event
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro edge
  apply MeasurableSet.iUnion
  intro edge'
  by_cases first : edge ∈ M.edgesAtAtom atom
  · by_cases second : edge' ∈ M.edgesAtAtom atom
    · by_cases different : edge ≠ edge'
      · simp only [first, second, true_and]
        have level : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
            ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ r} := measurableSet_le
          (show Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
            ‖(state.1 edge).2 - (state.1 edge').2‖) from by fun_prop) measurable_const
        have sameSet : {state : Definition73AllEdgeRealAssociatedVariables d M |
            edge ≠ edge' ∧ ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ r} =
            {state : Definition73AllEdgeRealAssociatedVariables d M |
              ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ r} := by
          ext state
          exact ⟨fun h => h.2, fun h => ⟨different, h⟩⟩
        rw [sameSet]
        exact level
      · simp only [first, second, different, false_and, true_and, Set.ofPred_false,
          MeasurableSet.empty]
    · simp only [first, second, false_and, true_and, Set.ofPred_false, MeasurableSet.empty]
  · simp only [first, false_and, Set.ofPred_false, MeasurableSet.empty]

/-- Every original incident edge is one of the four literal presentation
slots. No no-empty-edge or global fullness assumption is needed. -/
theorem incident_eq_one_of_four {M : RawIncidence} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) (edge : M.Edge)
    (member : edge ∈ M.edgesAtAtom atom) :
    edge = p.bottomEdgeAtSlot 0 ∨ edge = p.bottomEdgeAtSlot 1 ∨
      edge = p.topEdgeAtSlot 0 ∨ edge = p.topEdgeAtSlot 1 := by
  obtain ⟨port, atAtom, atEdge⟩ := (M.mem_edgesAtAtom atom edge).mp member
  cases side : M.portSide port with
  | bottom =>
      have atBottom := (M.mem_bottomPortsAt atom port).mpr ⟨atAtom, side⟩
      rcases p.bottom_exhaustive port atBottom with first | second
      · exact Or.inl (atEdge.symm.trans (congrArg M.portEdge first))
      · exact Or.inr (Or.inl (atEdge.symm.trans (congrArg M.portEdge second)))
  | top =>
      have atTop := (M.mem_topPortsAt atom port).mpr ⟨atAtom, side⟩
      rcases p.top_exhaustive port atTop with first | second
      · exact Or.inr (Or.inr (Or.inl (atEdge.symm.trans (congrArg M.portEdge first))))
      · exact Or.inr (Or.inr (Or.inr (atEdge.symm.trans (congrArg M.portEdge second))))

/-- The weak pair may vary with the state, but always lies in the exact
six unordered literal pairs. Reversing an ordered witness preserves norm. -/
theorem mem_event_implies_six_pairs {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) (r : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (member : state ∈ event atom r) :
    ‖(state.1 (p.bottomEdgeAtSlot 0)).2 - (state.1 (p.bottomEdgeAtSlot 1)).2‖ ≤ r ∨
    ‖(state.1 (p.bottomEdgeAtSlot 0)).2 - (state.1 (p.topEdgeAtSlot 0)).2‖ ≤ r ∨
    ‖(state.1 (p.bottomEdgeAtSlot 0)).2 - (state.1 (p.topEdgeAtSlot 1)).2‖ ≤ r ∨
    ‖(state.1 (p.bottomEdgeAtSlot 1)).2 - (state.1 (p.topEdgeAtSlot 0)).2‖ ≤ r ∨
    ‖(state.1 (p.bottomEdgeAtSlot 1)).2 - (state.1 (p.topEdgeAtSlot 1)).2‖ ≤ r ∨
    ‖(state.1 (p.topEdgeAtSlot 0)).2 - (state.1 (p.topEdgeAtSlot 1)).2‖ ≤ r := by
  obtain ⟨edge, edge', first, second, different, near⟩ := member
  rcases incident_eq_one_of_four p edge first with rfl | rfl | rfl | rfl <;>
    rcases incident_eq_one_of_four p edge' second with rfl | rfl | rfl | rfl
  all_goals first
    | exact False.elim (different rfl)
    | exact Or.inl near
    | exact Or.inr (Or.inl near)
    | exact Or.inr (Or.inr (Or.inl near))
    | exact Or.inr (Or.inr (Or.inr (Or.inl near)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl near))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr near))))
    | exact Or.inl (by simpa only [norm_sub_rev] using near)
    | exact Or.inr (Or.inl (by simpa only [norm_sub_rev] using near))
    | exact Or.inr (Or.inr (Or.inl (by simpa only [norm_sub_rev] using near)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [norm_sub_rev] using near))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [norm_sub_rev] using near)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa only [norm_sub_rev] using near)))))

/-- Canonical specialization is the EXISTING pointwise weak-atom
predicate, with unchanged incident labels and matching original readers. -/
theorem mem_event_iff_weaklyDegenerateAtom {M : RawIncidence} {d : ℕ}
    (atom : M.Atom) (kind : M.atomKind atom = .C) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) (D : M.SplittingData d)
    (sameScale : D.eps = epsilon)
    (sameVelocity : ∀ edge : M.Edge, D.v edge = (state.1 edge).2) :
    state ∈ event atom (epsilon ^ RawIncidence.upsilon d) ↔
      M.definition1216WeaklyDegenerateAtom D atom := by
  constructor
  · rintro ⟨edge, edge', first, second, different, near⟩
    refine ⟨edge, edge', kind, first, second, different, ?_⟩
    simpa only [RawIncidence.SplittingData.epsUpsilon, sameScale,
      sameVelocity edge, sameVelocity edge', dist_eq_norm] using near
  · rintro ⟨edge, edge', _kind, first, second, different, near⟩
    refine ⟨edge, edge', first, second, different, ?_⟩
    simpa only [RawIncidence.SplittingData.epsUpsilon, sameScale,
      sameVelocity edge, sameVelocity edge', dist_eq_norm] using near

end

end Boltzmann.Molecule.OriginalWeakVelocityEvent
