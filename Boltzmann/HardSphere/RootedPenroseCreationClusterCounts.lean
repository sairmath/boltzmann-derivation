module

public import Boltzmann.HardSphere.RootedPenroseRetainedCarrier

/-!
# Particle counts along a Penrose creation trace

Certified O-creation preserves particle-line identities.  The cumulative
line equivalence of a Proposition-5.10 creation trace therefore identifies the
particle lines of each exact target deleted cluster with the particle lines
of its corresponding complete component in the base C-molecule.

This file proves that identification and its exact cardinality consequence.
It does not claim the analogous recollision-number equality: that statement
also needs a carrier-exact comparison of the post-deletion C-bond graphs.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510CreationTrace

variable {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)}
  {schedule : Definition510OverlapSchedule base G}
  {target : LabeledMolecule}

/-- The particle lines of one exact target cluster correspond exactly to the
particle lines in the associated complete component of the base C-molecule.
The equivalence includes atom-free lines. -/
def targetClusterLineEquivBaseComponentLine
    (trace : Definition510CreationTrace base G schedule target)
    (cluster : Definition57ExactCluster target) :
    {line : target.data.incidence.Line //
      line ∈ definition57ExactClusterLines target cluster} ≃
      {line : base.1.data.incidence.Line //
        line ∈ base.1.data.incidence.moleculeComponentLines
          base.1.wellFormed.lineEndWellFormed
          (trace.baseClusterEquivTargetDeletedCluster.symm cluster)} where
  toFun line := ⟨trace.chain.lineToStartEquiv line.1, by
    rw [base.1.data.incidence.mem_moleculeComponentLines]
    have hcluster :=
      (definition57_mem_exactClusterLines_iff target cluster line.1).mp line.2
    have hmap :=
      trace.baseClusterEquivTargetDeletedCluster_symm_clusterOfLine line.1
    rw [hcluster] at hmap
    exact hmap.symm⟩
  invFun line := ⟨trace.chain.lineToStartEquiv.symm line.1, by
    apply (definition57_mem_exactClusterLines_iff target cluster _).mpr
    apply trace.baseClusterEquivTargetDeletedCluster.symm.injective
    rw [trace.baseClusterEquivTargetDeletedCluster_symm_clusterOfLine,
      trace.chain.lineToStartEquiv.apply_symm_apply]
    exact (base.1.data.incidence.mem_moleculeComponentLines
      base.1.wellFormed.lineEndWellFormed
      (trace.baseClusterEquivTargetDeletedCluster.symm cluster) line.1).mp
        line.2⟩
  left_inv line := by
    apply Subtype.ext
    exact trace.chain.lineToStartEquiv.symm_apply_apply line.1
  right_inv line := by
    apply Subtype.ext
    exact trace.chain.lineToStartEquiv.apply_symm_apply line.1

/-- Exact cluster particle number in the creation target equals the
particle-line count of the corresponding base C-component. -/
theorem targetExactClusterParticleNumber_eq_baseComponentParticleLineNumber
    (trace : Definition510CreationTrace base G schedule target)
    (cluster : Definition57ExactCluster target) :
    definition57ExactClusterParticleNumber target cluster =
      base.1.data.incidence.moleculeComponentParticleLineNumber
        base.1.wellFormed.lineEndWellFormed
        (trace.baseClusterEquivTargetDeletedCluster.symm cluster) := by
  unfold definition57ExactClusterParticleNumber
    RawIncidence.moleculeComponentParticleLineNumber
  calc
    (definition57ExactClusterLines target cluster).card =
        Fintype.card {line : target.data.incidence.Line //
          line ∈ definition57ExactClusterLines target cluster} :=
      (Fintype.card_coe _).symm
    _ = Fintype.card {line : base.1.data.incidence.Line //
          line ∈ base.1.data.incidence.moleculeComponentLines
            base.1.wellFormed.lineEndWellFormed
            (trace.baseClusterEquivTargetDeletedCluster.symm cluster)} :=
      Fintype.card_congr
        (trace.targetClusterLineEquivBaseComponentLine cluster)
    _ = (base.1.data.incidence.moleculeComponentLines
          base.1.wellFormed.lineEndWellFormed
          (trace.baseClusterEquivTargetDeletedCluster.symm cluster)).card :=
      Fintype.card_coe _

/-- The base component particle cap transfers to every exact target cluster.
The recollision half of `Definition55AllComponentsBounded` is intentionally
not consumed here. -/
theorem targetExactClusterParticleNumber_le_of_baseComponentsBounded
    (trace : Definition510CreationTrace base G schedule target)
    {Lambda Gamma : ℕ}
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base)
    (cluster : Definition57ExactCluster target) :
    definition57ExactClusterParticleNumber target cluster ≤ Lambda := by
  rw [trace.targetExactClusterParticleNumber_eq_baseComponentParticleLineNumber]
  exact (hbounded
    (trace.baseClusterEquivTargetDeletedCluster.symm cluster)).1

end Definition510CreationTrace

end

end Boltzmann.HardSphere
