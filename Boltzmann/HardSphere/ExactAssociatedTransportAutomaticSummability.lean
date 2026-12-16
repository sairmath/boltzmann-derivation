module

public import Boltzmann.Molecule.AssociatedReductionFinitePredecessors
public import Boltzmann.Molecule.LabeledAssociatedTopologicalReduction
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Automatic summability of exact certificate-supported associated transport

Locked source: arXiv:2408.07818v3, equations (3.8) and (3.10),
Definition 3.22 and Remark 3.24, printed pages 32--33.
For the EXISTING bare or labeled actual associated-reduction predicate,
the nonzero summands in every original modified-flow fiber are finite.
Their physical initial configurations belong to the proved finite set of
actual predecessors of the fixed molecule at its exact associated duration.
The subtype projection is injective, so no reduction-witness multiplicity
or alternate summation carrier is introduced.

Consequently every real-valued input satisfies the EXISTING
AssociatedTransportSummable obligation, without an integrability,
measurability, L1-preservation or raw-fiber-finiteness premise. The raw
modified-flow fiber may still be infinite: outside actual reduction
support the original molecule indicator is zero. In particular this does
not construct the universal rawSummable field of a transport realization,
prove an ungated raw/PAPER operator claim, or construct prescribed dynamics.
The supplied dynamics and its prescription certificate are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set Boltzmann.HardSphere

noncomputable section

private theorem associatedTransportSummable_of_actualReductionSoundness
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (tau : PositiveLayerWidth) (reducesToM : TopologicallyReducesToM d data)
    (sound : ∀ initial : Configuration d data.incidence.lineCount,
      reducesToM (flow.trajectory initial) →
        Nonempty (AssociatedTopologicalReduction data epsilon (flow.trajectory initial) tau.1))
    (f : Configuration d data.incidence.lineCount → ℝ) :
    AssociatedTransportSummable flow reducesToM tau f := by
  intro output
  apply summable_of_hasFiniteSupport
  change (Function.support (fun input : ModifiedFlowPreimage flow.dynamics.realization
    (associatedTransportTime data tau.1) output =>
      moleculeIndicatorOperator flow reducesToM f input.1)).Finite
  have queryIn : associatedTransportTime data tau.1 ∈
      associatedReductionTimeWindow data tau.1 := ⟨bot_le, le_rfl⟩
  have finitePredecessors := finite_associatedReduction_physicalQuery_predecessors
    (epsilon := epsilon) tau.1 (associatedTransportTime data tau.1) queryIn output
  apply Set.Finite.of_injOn
    (f := fun input : ModifiedFlowPreimage flow.dynamics.realization
      (associatedTransportTime data tau.1) output => input.1)
    ?_ Subtype.val_injective.injOn finitePredecessors
  intro input nonzero
  change moleculeIndicatorOperator flow reducesToM f input.1 ≠ 0 at nonzero
  have reduces : reducesToM (flow.trajectory input.1) := by
    by_contra absent
    exact nonzero (moleculeIndicatorOperator_of_not_reduces
      flow reducesToM f input.1 absent)
  obtain ⟨reduction⟩ := sound input.1 reduces
  exact ⟨flow.trajectory input.1, reduction, flow.trajectory_zero input.1, input.property⟩

/-- Every real input has a summable original preimage series AFTER the
existing bare actual-reduction indicator. Only its nonzero support is finite;
no finiteness claim is made for the original ungated flow fiber. -/
theorem associatedTransportSummable_of_associatedReductionCertificate
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (tau : PositiveLayerWidth)
    (f : Configuration d data.incidence.lineCount → ℝ) :
    AssociatedTransportSummable flow
      (reducesByAssociatedTopologicalReductionCertificate d data epsilon tau) tau f :=
  associatedTransportSummable_of_actualReductionSoundness flow tau
    (reducesByAssociatedTopologicalReductionCertificate d data epsilon tau)
    (fun _ witness => witness) f

/-- The same automatic summability holds for the EXISTING label-compatible
certificate predicate, using its actual stored reduction. No converse from
bare support or additional compatibility/analytic premise is assumed. -/
theorem associatedTransportSummable_of_labeledAssociatedReductionCertificate
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (tau : PositiveLayerWidth) (labels : NormalizedLineLabeling data.incidence)
    (f : Configuration d data.incidence.lineCount → ℝ) :
    AssociatedTransportSummable flow
      (reducesByLabeledAssociatedTopologicalReductionCertificate
        d data epsilon tau labels) tau f := by
  apply associatedTransportSummable_of_actualReductionSoundness flow tau
    (reducesByLabeledAssociatedTopologicalReductionCertificate
      d data epsilon tau labels) ?_ f
  intro initial witness
  obtain ⟨labeled⟩ := witness
  exact ⟨labeled.reduction⟩

end

end Boltzmann.Molecule
