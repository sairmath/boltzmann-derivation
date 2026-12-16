module

public import Boltzmann.HardSphere.Proposition512Equation536CurrentLayerBridge
public import Boltzmann.Molecule.AssociatedIntegralNaturality
public import Boltzmann.Molecule.AssociatedReductionIsoTransport

/-!
# Input-specific naturality of prescribed-flow fibers

For two specified certified molecule-prescribed flows, terminal point-map
conjugacy at the same actual associated duration gives an equivalence of
every corresponding modified-flow fiber. Equal layer bounds identify the
source and target durations; neither a one-layer reduction nor a new time
scale is used. The existing generic point-map fiber equivalence is reused.

Only summability for the supplied source input is required. It transfers
to the coordinate-reindexed target input before the two genuine real flow
operators are compared. No finite-fiber or universal summability hypothesis,
trajectory uniqueness, reduction-support covariance, or integral statement
is asserted. These are the raw fibers of (3.4), at the duration in (3.10),
not yet the full associated integrals (3.11)--(3.12).
-/

@[expose] public section

namespace Boltzmann.Molecule.MoleculeDataIso

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {d : ℕ} {source target : MoleculeData} {epsilon : ℝ}
    {sourcePrescribed : MoleculePrescriptionPredicate d source epsilon}
    {targetPrescribed : MoleculePrescriptionPredicate d target epsilon}
    (iso : MoleculeDataIso source target)
    (sourceFlow : CertifiedMoleculePrescribedDynamics d source epsilon sourcePrescribed)
    (targetFlow : CertifiedMoleculePrescribedDynamics d target epsilon targetPrescribed)
    (tau : PositiveLayerWidth)
    (hflow : ∀ z, iso.configurationEquiv d
        (targetFlow.flowMap (associatedTransportTime source tau.1) z) =
      sourceFlow.flowMap (associatedTransportTime source tau.1)
        (iso.configurationEquiv d z))

include hflow

private theorem terminalFlowMap_conjugacy :
    ∀ z, iso.configurationEquiv d
        (targetFlow.flowMap (associatedTransportTime target tau.1) z) =
      sourceFlow.flowMap (associatedTransportTime source tau.1)
        (iso.configurationEquiv d z) := by
  intro z
  rw [← associatedTransportTime_eq_of_bounds iso.bounds_eq tau.1]
  exact hflow z

/-- The actual target fiber at `z` is equivalent to the actual source fiber
at the isomorphism-reindexed output, with both original layer durations. -/
def associatedFlowPreimageEquiv
    (z : Boltzmann.Configuration d target.incidence.lineCount) :
    ModifiedFlowPreimage targetFlow.dynamics.realization
        (associatedTransportTime target tau.1) z ≃
      ModifiedFlowPreimage sourceFlow.dynamics.realization
        (associatedTransportTime source tau.1) (iso.configurationEquiv d z) :=
  definition512FlowPreimageEquiv (iso.configurationEquiv d)
    (targetFlow.flowMap (associatedTransportTime target tau.1))
    (sourceFlow.flowMap (associatedTransportTime source tau.1))
    (terminalFlowMap_conjugacy iso sourceFlow targetFlow tau hflow) z

/-- Summability of this source input, on every source fiber, supplies
summability of its actual coordinate pullback on every target fiber. -/
theorem modifiedFlowFiberSummable_comp_configurationEquiv
    (f : Boltzmann.Configuration d source.incidence.lineCount → ℝ)
    (hsummable : ModifiedFlowFiberSummable sourceFlow.dynamics.realization
      (associatedTransportTime source tau.1) f) :
    ModifiedFlowFiberSummable targetFlow.dynamics.realization
      (associatedTransportTime target tau.1) (f ∘ iso.configurationEquiv d) := by
  exact definition512FlowFiberSummable_of_conjugacy (iso.configurationEquiv d)
    (targetFlow.flowMap (associatedTransportTime target tau.1))
    (sourceFlow.flowMap (associatedTransportTime source tau.1))
    (terminalFlowMap_conjugacy iso sourceFlow targetFlow tau hflow) f hsummable

/-- The two actual real raw-flow operators agree after coordinate
reindexing. The target summability certificate is derived from the source
input, rather than required separately or supplied universally. -/
theorem modifiedFlowOperator_comp_configurationEquiv
    (f : Boltzmann.Configuration d source.incidence.lineCount → ℝ)
    (hsummable : ModifiedFlowFiberSummable sourceFlow.dynamics.realization
      (associatedTransportTime source tau.1) f)
    (z : Boltzmann.Configuration d target.incidence.lineCount) :
    modifiedFlowOperator targetFlow.dynamics.realization
        (associatedTransportTime target tau.1) (f ∘ iso.configurationEquiv d)
        (iso.modifiedFlowFiberSummable_comp_configurationEquiv
          sourceFlow targetFlow tau hflow f hsummable) z =
      modifiedFlowOperator sourceFlow.dynamics.realization
        (associatedTransportTime source tau.1) f hsummable
        (iso.configurationEquiv d z) := by
  rw [modifiedFlowOperator_eq_tsum, modifiedFlowOperator_eq_tsum]
  exact (iso.associatedFlowPreimageEquiv sourceFlow targetFlow tau hflow z).tsum_eq
    (fun input ↦ f input.1)

end

end Boltzmann.Molecule.MoleculeDataIso
