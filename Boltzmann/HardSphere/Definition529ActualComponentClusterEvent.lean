module

public import Boltzmann.HardSphere.Definition529ActualComponentReconstructionIso
public import Boltzmann.HardSphere.InteractionIndicatorsRelabelMolecule

/-!
# Actual local and original reconstructed cluster events

The actual component reconstruction and its corresponding ORIGINAL supplied
cluster reconstruction have the same complete Definition-5.3 truncated
molecule event. The full data isomorphism, exact physical particle subset,
and original line-label correspondence transport every clause: associated
reduction, particle-line matching, and absence of unexpected precollisions.

Both sides use the SAME retained boundary's supplied truncated partial
dynamics and the SAME full ambient initial configuration. No alternative
flow, relabel covariance, or reduction-equivalence premise is introduced.
The actual partial trajectories are conjugate through the full data
isomorphism, and the real cluster indicators are equal pointwise.

Only individual corresponding cluster factors are compared. This does not
identify pair-interaction factors, the certified overlap-order factor, an
independently prescribed component flow, or the full operator in (5.59).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (cluster : Definition57ExactCluster
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part).molecule)
    (z0 : Definition51FullConfiguration d N)

/-- The same supplied partial dynamics give conjugate actual local and
original reconstructed-cluster trajectories at the same ambient datum. -/
theorem retainedActualComponentCluster_partialTrajectory_conjugate :
    TrajectoryConjugate
      (definition53MoleculePartialTrajectory realization.truncated
        ((realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
          cluster) z0)
      (definition53MoleculePartialTrajectory realization.truncated
        (realization.equation510Boundary.clusters.molecule
          (realization.retainedActualComponentClusterEquiv Hprev part cluster).1) z0)
      (realization.retainedActualComponentReconstructionDataIso Hprev part cluster
        ).incidenceIso.lineIndexEquiv := by
  exact definition53MoleculePartialTrajectory_trajectoryConjugate
    (truncated := realization.truncated)
    (first := (realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
      cluster)
    (second := realization.equation510Boundary.clusters.molecule
      (realization.retainedActualComponentClusterEquiv Hprev part cluster).1)
    (realization.retainedActualComponentReconstructionDataIso Hprev part cluster)
    (realization.retainedActualComponentCluster_particleSet_eq Hprev part cluster).symm
    (fun line => (realization.retainedActualComponentReconstructionDataIso_particleLabel
      Hprev part cluster line).symm) z0

/-- Every clause of the complete truncated cluster event transports in
BOTH directions between the actual local and original reconstructions. -/
theorem retainedActualComponentCluster_truncatedMoleculeEvent_iff :
    Definition53TruncatedMoleculeEvent realization.truncated
        ((realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
          cluster) z0 ↔
      Definition53TruncatedMoleculeEvent realization.truncated
        (realization.equation510Boundary.clusters.molecule
          (realization.retainedActualComponentClusterEquiv Hprev part cluster).1) z0 := by
  let localCluster : Definition53OneLayerCMolecule N ell :=
    (realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule cluster
  let originalCluster : Definition53OneLayerCMolecule N ell :=
    realization.equation510Boundary.clusters.molecule
      (realization.retainedActualComponentClusterEquiv Hprev part cluster).1
  let iso : MoleculeDataIso localCluster.data originalCluster.data :=
    realization.retainedActualComponentReconstructionDataIso Hprev part cluster
  have hset : originalCluster.particleSet = localCluster.particleSet :=
    (realization.retainedActualComponentCluster_particleSet_eq Hprev part cluster).symm
  have hlabel : ∀ line : localCluster.data.incidence.Line,
      (originalCluster.lineLabelEquiv (iso.incidenceIso.lineEquiv line)).1 =
        (localCluster.lineLabelEquiv line).1 :=
    fun line => (realization.retainedActualComponentReconstructionDataIso_particleLabel
      Hprev part cluster line).symm
  change Definition53TruncatedMoleculeEvent realization.truncated localCluster z0 ↔
    Definition53TruncatedMoleculeEvent realization.truncated originalCluster z0
  constructor
  · exact definition53TruncatedMoleculeEvent_isoMap
      (truncated := realization.truncated) (first := localCluster) (second := originalCluster)
      iso hset hlabel z0
  · intro hglobal
    exact definition53TruncatedMoleculeEvent_isoMap
      (truncated := realization.truncated) (first := originalCluster) (second := localCluster)
      iso.symm hset.symm
      (by
        intro line
        have hread := hlabel (iso.incidenceIso.lineEquiv.symm line)
        rw [Equiv.apply_symm_apply] at hread
        exact hread.symm) z0 hglobal

/-- The actual local and original scalar cluster factors are identical at
every ambient configuration, with the same supplied truncated dynamics. -/
theorem retainedActualComponentCluster_truncatedMoleculeIndicator_eq :
    definition53TruncatedMoleculeIndicator realization.truncated
        ((realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
          cluster) z0 =
      definition53TruncatedMoleculeIndicator realization.truncated
        (realization.equation510Boundary.clusters.molecule
          (realization.retainedActualComponentClusterEquiv Hprev part cluster).1) z0 := by
  classical
  exact congrArg (fun event : Prop => if event then (1 : ℝ) else 0)
    (propext (realization.retainedActualComponentCluster_truncatedMoleculeEvent_iff
      Hprev part cluster z0))

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
