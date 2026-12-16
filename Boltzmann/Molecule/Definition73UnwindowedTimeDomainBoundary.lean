module

public import Boltzmann.Molecule.Definition73RegularLayerEndpointAvoidance
public import Boltzmann.Molecule.Definition73ScheduledJointSupport
public import Mathlib.Topology.Order.OrderClosed

/-!
# Unwindowed event-time exclusion and the boundary of the original domain



The actual ordinary-bottom clock-nullity theorem is lifted through the
actual raw bottom kernel, using its proved bottom readback and simultaneous
regular-contact support. The resulting scheduled-joint assertion is
UNWINDOWED: it assumes no membership in the real associated time domain.
All real radii, natural dimensions and original bottom ends are retained.

Separately, the frontier of the literal strict real domain (7.5) is covered
by its original layer endpoints and parent-time equalities. This is a pure
topological inclusion, not a nullity assertion for those equalities. In
particular no domain-restricted tie theorem is used to discard the domain
boundary. The whole-{33A} unwindowed tie/null-frontier application remains
separate, as do physical Delta and prescribed-fiber identifications.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.UnwindowedTimeDomainBoundary

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

set_option maxHeartbeats 400000 in
/-- The original unwindowed scheduled joint measure avoids any prescribed
real event time at every atom. No layer or parent-time restriction is used. -/
theorem ae_scheduledRegularJointMeasure_avoids_atomTimes
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (excludedTimes : M.Atom → ℝ) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      ∀ atom : M.Atom, state.2 atom ≠ excludedTimes atom := by
  have endpoints := schedule.ae_regularContact_avoids_atomTimes
    (d := d) hpath presentations epsilon excludedTimes
  have bottomVolume :
      (letI : Fintype M.BottomEnd := Fintype.ofFinite M.BottomEnd
       (volume : Measure (Definition73BottomEndPhaseConfiguration d M))) =
        (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    have same : Fintype.ofFinite M.BottomEnd = Subtype.fintype M.IsBottomEnd :=
      Subsingleton.elim _ _
    exact congrArg (fun enumeration : Fintype M.BottomEnd ↦
      (show Measure (Definition73BottomEndPhaseConfiguration d M) from
      @volume (Definition73BottomEndPhaseConfiguration d M)
        (@MeasureSpace.pi M.BottomEnd enumeration (fun _ ↦ PhasePoint d)
          (fun _ ↦ inferInstance)))) same
  rw [bottomVolume] at endpoints
  have measurableAvoidance : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        ∀ atom : M.Atom, state.2 atom ≠ excludedTimes atom} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom ↦
      (measurableSet_eq_fun
        ((measurable_pi_apply atom).comp measurable_snd) measurable_const).compl
  unfold RawIncidence.Definition73AtomLinearization.definition73ScheduledRegularJointMeasure
  rw [bottomVolume]
  change ∀ᵐ state ∂((schedule.definition73RawBottomBoundaryKernel presentations epsilon) ∘ₘ
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M))),
    ∀ atom : M.Atom, state.2 atom ≠ excludedTimes atom
  apply Measure.ae_comp_of_ae_ae measurableAvoidance
  filter_upwards [endpoints] with bottom avoids
  filter_upwards
    [schedule.definition73RawBottomBoundaryKernel_ae_bottomEndPhase
        hpath presentations epsilon bottom,
      schedule.ae_definition73RawBottomBoundaryKernel_contact
        hpath presentations epsilon bottom] with state boundary contact
  exact avoids state boundary contact

/-- Every boundary point of the original strict domain lies at a literal
layer endpoint or a parent-time tie. This does not assert any measure-null
property and does not assume membership in the domain. -/
theorem frontier_realAssociatedTimeDomain_subset
    {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth) :
    frontier (definition73RealAssociatedTimeDomain layers tau) ⊆
      {times : Definition73RealAtomTimes M |
        ∃ atom : M.Atom,
          times atom = definition75AtomLayerLowerTime layers tau atom ∨
          times atom = definition75AtomLayerUpperTime layers tau atom} ∪
      {times : Definition73RealAtomTimes M |
        ∃ parent child : M.Atom, M.Parent parent child ∧ times child = times parent} := by
  intro times boundary
  let D := definition73RealAssociatedTimeDomain layers tau
  have inClosure : times ∈ closure D := frontier_subset_closure boundary
  have outside : times ∉ D := by
    rw [(isOpen_definition73RealAssociatedTimeDomain layers tau).frontier_eq] at boundary
    exact boundary.2
  have lower (atom : M.Atom) :
      definition75AtomLayerLowerTime layers tau atom ≤ times atom := by
    have subset : D ⊆ {other : Definition73RealAtomTimes M |
        definition75AtomLayerLowerTime layers tau atom < other atom} :=
      fun _ domain ↦ (domain.1 atom).1
    exact (closure_lt_subset_le continuous_const (continuous_apply atom))
      (closure_mono subset inClosure)
  have upper (atom : M.Atom) :
      times atom ≤ definition75AtomLayerUpperTime layers tau atom := by
    have subset : D ⊆ {other : Definition73RealAtomTimes M |
        other atom < definition75AtomLayerUpperTime layers tau atom} :=
      fun _ domain ↦ (domain.1 atom).2
    exact (closure_lt_subset_le (continuous_apply atom) continuous_const)
      (closure_mono subset inClosure)
  have parentOrder (parent child : M.Atom) (relation : M.Parent parent child) :
      times child ≤ times parent := by
    have subset : D ⊆ {other : Definition73RealAtomTimes M | other child < other parent} :=
      fun _ domain ↦ domain.2 parent child relation
    exact (closure_lt_subset_le (continuous_apply child) (continuous_apply parent))
      (closure_mono subset inClosure)
  by_contra absent
  apply outside
  refine ⟨?_, ?_⟩
  · intro atom
    constructor
    · exact lt_of_le_of_ne (lower atom)
        (fun equal ↦ absent (Or.inl ⟨atom, Or.inl equal.symm⟩))
    · exact lt_of_le_of_ne (upper atom)
        (fun equal ↦ absent (Or.inl ⟨atom, Or.inr equal⟩))
  · intro parent child relation
    exact lt_of_le_of_ne (parentOrder parent child relation)
      (fun equal ↦ absent (Or.inr ⟨parent, child, relation, equal⟩))

end

end Boltzmann.Molecule.UnwindowedTimeDomainBoundary
