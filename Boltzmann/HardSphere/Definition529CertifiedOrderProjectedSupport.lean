module

public import Boltzmann.HardSphere.Definition57CertifiedOverlapSupport
public import Boltzmann.HardSphere.Definition514LabeledAssociatedSupportFactorization
public import Boltzmann.HardSphere.Definition529AllowedPrimeComponentOwnership

/-!
# The original retained certified order factor as projected support

The certified `Unit` factor of the retained equation-(5.10) multiplier is
exactly a finite product of labeled associated supports on literal component
PROJECTIONS of the SAME full-retained-set truncated partial trajectory.

Its ambient admissibility is derived from the supplied subset dynamics
certificate and the exact finite-label coordinate equivalence.  The local
clock stays `[0,tau]`; both the ambient and component normalized line labels
are the existing canonical `Identity.equivFin` maps.

These projected trajectories are not asserted equal to independently evolved
component truncated partial trajectories.  No local-flow compatibility,
paper overlap-time identification, or complete equation-(5.59) factorization
is assumed or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal BigOperators

noncomputable section

/-- The exact one-layer truncated partial trajectory is admissible on any
specified time set: this is the actual subset certificate transported by
its literal canonical finite-label chart, not an extra premise. -/
theorem definition57ExactMoleculePartialTrajectory_admissibleOn
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (ambient : Definition57ExactAmbientRealization N M)
    (z0 : Definition51FullConfiguration d N) (times : Set ℝ≥0) :
    AdmissibleTrajectoryOn epsilon
      (definition57ExactMoleculePartialTrajectory truncated M ambient z0) times := by
  let certificate := definition51PartialDynamicsCertificate truncated.partialDynamics
    ambient.particleSet (definition51RestrictConfiguration ambient.particleSet z0)
  have hconjugate : TrajectoryConjugate certificate.trajectory
      (definition57ExactMoleculePartialTrajectory truncated M ambient z0)
      ambient.lineToSubsetIndexEquiv.symm := by
    intro time particle
    change certificate.trajectory time particle = certificate.trajectory time
      (ambient.lineToSubsetIndexEquiv (ambient.lineToSubsetIndexEquiv.symm particle))
    rw [Equiv.apply_symm_apply]
  exact hconjugate.admissibleTrajectoryOn_map
    (admissibleTrajectoryOn_of_admissibleTrajectory certificate.admissible
      certificate.freeFlightTrajectory times)

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (Hprev : Finset ℕ)

/-- Actual labeled support of one component on the literal projection of
the ORIGINAL entire-retained-set truncated trajectory.  It is deliberately
not a separately evolved subset trajectory or a replacement local flow. -/
def retainedCertifiedOrderProjectedComponentSupport
    (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (z0 : Definition51FullConfiguration d N) : Prop :=
  reducesByLabeledAssociatedTopologicalReductionCertificate d
    (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).data
    epsilon tau Identity.equivFin
    (definition514ProjectedComponentTrajectory realization.retainedExactFAtRoot Hprev
      Identity.equivFin part Identity.equivFin
      (definition57ExactMoleculePartialTrajectory realization.truncated
        realization.retained realization.equation510Boundary.ambient z0))

/-- Exact splitting of the ORIGINAL retained certified order event into
actual component supports of one and the same physical trajectory.  Ambient
admissibility on the unchanged `[0,tau]` window is derived, not assumed. -/
theorem retainedCertifiedOrderEvent_iff_projectedComponentSupports
    (z0 : Definition51FullConfiguration d N) :
    Definition57ExactCertifiedOverlapOrderEvent realization.truncated
        realization.retained realization.equation510Boundary.ambient z0 ↔
      ∀ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        realization.retainedCertifiedOrderProjectedComponentSupport Hprev part z0 := by
  let trajectory := definition57ExactMoleculePartialTrajectory realization.truncated
    realization.retained realization.equation510Boundary.ambient z0
  have hadmissible : AdmissibleTrajectoryOn epsilon trajectory
      (associatedReductionTimeWindow realization.retainedExactFAtRoot.1.data tau.1) := by
    change AdmissibleTrajectoryOn epsilon trajectory
      (Set.Icc 0 (associatedTransportTime realization.retained.molecule.data tau.1))
    rw [definition57ExactAssociatedTransportTime_eq realization.retained tau.1]
    exact definition57ExactMoleculePartialTrajectory_admissibleOn
      realization.truncated realization.retained realization.equation510Boundary.ambient
      z0 (Set.Icc 0 tau.1)
  have hcertified := definition57ExactCertifiedOverlapOrderEvent_iff_labeledAssociatedSupport
    realization.truncated realization.retained realization.equation510Boundary.ambient z0
  have hsplit :=
    definition514LabeledAssociatedSupport_iff_ambientAdmissible_and_componentSupports
      (epsilon := epsilon)
      realization.retainedExactFAtRoot Hprev tau Identity.equivFin
      (fun _ => Identity.equivFin) trajectory
  constructor
  · intro hcert
    exact (hsplit.mp (hcertified.mp hcert)).2
  · intro hcomponents
    exact hcertified.mpr (hsplit.mpr ⟨hadmissible, hcomponents⟩)

/-- Real-indicator product form of the exact projected-support splitting.
The residual slot is included, even for an empty component carrier. -/
theorem retainedCertifiedOrderIndicator_eq_prod_projectedComponentSupports
    (z0 : Definition51FullConfiguration d N) :
    definition57PropositionIndicator
        (Definition57ExactCertifiedOverlapOrderEvent realization.truncated
          realization.retained realization.equation510Boundary.ambient z0) =
      ∏ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        definition57PropositionIndicator
          (realization.retainedCertifiedOrderProjectedComponentSupport Hprev part z0) := by
  simp only [definition57PropositionIndicator]
  rw [definition55_finiteIndicatorProduct_eq_indicator_forall]
  rw [realization.retainedCertifiedOrderEvent_iff_projectedComponentSupports Hprev z0]
  split_ifs <;> rfl

/-- The existing `Unit`-indexed retained multiplier is exactly this product
of projected supports.  No field of the original retained boundary changes. -/
theorem retainedTruncatedUnitFactor_eq_prod_projectedComponentSupports
    (z0 : Definition51FullConfiguration d N) :
    realization.retainedTruncatedAmbientFactor (Sum.inr (Sum.inr Unit.unit)) z0 =
      ∏ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        definition57PropositionIndicator
          (realization.retainedCertifiedOrderProjectedComponentSupport Hprev part z0) :=
  realization.retainedCertifiedOrderIndicator_eq_prod_projectedComponentSupports Hprev z0

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
