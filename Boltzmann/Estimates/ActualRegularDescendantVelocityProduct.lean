module

public import Boltzmann.Molecule.ActualRegularLocalEnergy
public import Boltzmann.Estimates.ActualDescendantVelocityProduct

/-!
# The descendant velocity product on the actual regular sources

Locked arXiv:2408.07818v3, printed pages 90--91, (9.83) and (9.87)--(9.90).
The pointwise descendant product estimate is applied to the SAME original
edge velocities on the proved simultaneous regular-contact support. Its
local energy premise is therefore derived, not supplied by the caller.

For every literal bottom configuration, the actual raw bottom-boundary
kernel also preserves that configuration almost everywhere. This makes
the incident-bottom exponential a constant on that fiber. The dependent
sum below reads the supplied configuration at actual bottom-end subtypes;
it neither extends the boundary arbitrarily nor selects a new enumeration
for its native phase volume. The joint result keeps the original state
velocities in the same incident-bottom sum.

Only bottom ends incident to an atom enter this exponential. Isolated
empty edges are retained in the source carrier but are not charged to an
atom. Parent acyclicity and the at-most-one-parent property remain explicit;
they are not asserted for a general incidence. All dimensions and real
diameters, including zero source fibers, remain in scope.

No source law, local energy equality, L1, finite mass, positivity or ambient
almost-everywhere trace is assumed. This is a regular-source product bound,
not the chronological volume estimate or the full physical Proposition 9.8.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRegularDescendantVelocityProduct

open Classical MeasureTheory
open scoped BigOperators

noncomputable section

/-- The original incoming-velocity product is bounded almost everywhere
under EACH actual raw bottom-boundary fiber. The exponential depends only
on the supplied incident bottom phases, not on the sampled final state. -/
theorem ae_rawBottomBoundaryKernel_velocity_product_le
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    let incident := M.bottomEndEdges.filter (fun edge =>
      ∃ atom : M.Atom, M.EdgeAtAtomOnSide atom .bottom edge)
    ∀ᵐ state ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom,
      (∏ atom : M.Atom,
        (1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) ≤
        (∏ atom : M.Atom, ((M.descendantsOf atom).card : ℝ)) ^ (5 / 6 : ℝ) *
          (4 + ActualAncestorWeightSummability.ancestorWeightConstant) ^ M.atomCount *
          Real.exp ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
            ∑ edge ∈ incident.attach,
              ‖(bottom ⟨edge.1, (Finset.mem_filter.mp edge.2).1⟩).2‖ ^ (4 / 3 : ℝ)) := by
  dsimp only
  let incident := M.bottomEndEdges.filter (fun edge =>
    ∃ atom : M.Atom, M.EdgeAtAtomOnSide atom .bottom edge)
  filter_upwards [ActualRegularLocalEnergy.ae_rawBottomBoundaryKernel_local_energy
    schedule hpath presentations epsilon bottom,
    schedule.definition73RawBottomBoundaryKernel_ae_bottomEndPhase
      hpath presentations epsilon bottom] with state energy readback
  have estimate := ActualDescendantVelocityProduct.velocity_product_le_incident_descendant_product_exp
    M hpath hacyclic oneParent presentations (fun edge => (state.1 edge).2) energy
  have sameSum : (∑ edge ∈ incident, ‖(state.1 edge).2‖ ^ (4 / 3 : ℝ)) =
      ∑ edge ∈ incident.attach,
        ‖(bottom ⟨edge.1, (Finset.mem_filter.mp edge.2).1⟩).2‖ ^ (4 / 3 : ℝ) := by
    calc
      (∑ edge ∈ incident, ‖(state.1 edge).2‖ ^ (4 / 3 : ℝ)) =
          ∑ edge ∈ incident.attach, ‖(state.1 edge.1).2‖ ^ (4 / 3 : ℝ) :=
        (Finset.sum_attach incident (fun edge => ‖(state.1 edge).2‖ ^ (4 / 3 : ℝ))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro edge _
        have bottomEnd : M.IsBottomEnd edge.1 := (Finset.mem_filter.mp edge.2).1
        have same := congrFun readback (⟨edge.1, bottomEnd⟩ : M.BottomEnd)
        change state.1 edge.1 = bottom ⟨edge.1, bottomEnd⟩ at same
        rw [same]
  rw [sameSum] at estimate
  exact estimate

/-- The same original product estimate holds under the genuine scheduled
joint regular measure, with the literal incident-bottom velocities of its
own state. No ambient-volume almost-everywhere transfer is used. -/
theorem ae_scheduledRegularJointMeasure_velocity_product_le
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      (∏ atom : M.Atom,
        (1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) ≤
        (∏ atom : M.Atom, ((M.descendantsOf atom).card : ℝ)) ^ (5 / 6 : ℝ) *
          (4 + ActualAncestorWeightSummability.ancestorWeightConstant) ^ M.atomCount *
          Real.exp ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
            ∑ edge ∈ M.bottomEndEdges.filter (fun edge =>
              ∃ atom : M.Atom, M.EdgeAtAtomOnSide atom .bottom edge),
              ‖(state.1 edge).2‖ ^ (4 / 3 : ℝ)) := by
  filter_upwards [ActualRegularLocalEnergy.ae_scheduledRegularJointMeasure_local_energy
    schedule hpath presentations epsilon] with state energy
  exact ActualDescendantVelocityProduct.velocity_product_le_incident_descendant_product_exp
    M hpath hacyclic oneParent presentations (fun edge => (state.1 edge).2) energy

end

end Boltzmann.Molecule.ActualRegularDescendantVelocityProduct
