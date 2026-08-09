import Boltzmann.HardSphere.ExactPenroseEquation510CoherenceAudit

/-!
# Permutation-conjugated ambient coherence

Footnote 8 compares the equation-(5.10) data at two molecules related by
an order-preserving non-root relabeling only up to the induced
permutation of the ambient particles.  The induced permutation is
constructed here from the two ambient realizations: on the source label
image it carries the label of a line to the label of the corresponding
line, extended to all ambient labels by a complement bijection.  The two
label-side clauses of the chart-free boundary then hold as theorems — the
permutation maps the source particle set onto the target particle set and
intertwines the line labels — so the permuted coherence boundary retains
only the three event clauses, each conjugated by the permutation on the
shared ambient configuration.

The chart computation and the equation-(5.29) wiring at this weaker
boundary are staged work.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- Relabel a full ambient configuration by precomposition with a
permutation of the ambient particle labels. -/
def definition51RelabelFullConfiguration {d N : ℕ}
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (z : Definition51FullConfiguration d N) :
    Definition51FullConfiguration d N :=
  fun label => z (sigma label)

@[simp]
theorem definition51RelabelFullConfiguration_apply {d N : ℕ}
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (z : Definition51FullConfiguration d N)
    (label : Definition46ParticleLabel N) :
    definition51RelabelFullConfiguration sigma z label = z (sigma label) :=
  rfl

/-- The ambient particle permutation induced by an order-preserving
non-root relabeling between two ambient realizations: on the source label
image it carries the label of a line to the label of the corresponding
target line. -/
def definition57ExactEquation510InducedAmbientPermutation
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (sourceAmbient : Definition57ExactAmbientRealization N source)
    (targetAmbient : Definition57ExactAmbientRealization N target) :
    Equiv.Perm (Definition46ParticleLabel N) :=
  Equiv.extendSubtype
    ((sourceAmbient.lineLabelEquiv.symm.trans
      relabeling.dataIso.incidenceIso.lineEquiv).trans
      targetAmbient.lineLabelEquiv)

/-- The induced permutation intertwines the line labels: the first
label-side clause of the chart-free boundary holds as a theorem. -/
theorem definition57ExactEquation510InducedAmbientPermutation_lineLabel
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (sourceAmbient : Definition57ExactAmbientRealization N source)
    (targetAmbient : Definition57ExactAmbientRealization N target)
    (line : source.molecule.data.incidence.Line) :
    definition57ExactEquation510InducedAmbientPermutation
        relabeling sourceAmbient targetAmbient
        (sourceAmbient.lineLabelEquiv line).1 =
      (targetAmbient.lineLabelEquiv
        (relabeling.dataIso.incidenceIso.lineEquiv line)).1 := by
  unfold definition57ExactEquation510InducedAmbientPermutation
  rw [Equiv.extendSubtype_apply_of_mem _ _
    (sourceAmbient.lineLabelEquiv line).2]
  exact congrArg
    (fun l => (targetAmbient.lineLabelEquiv
      (relabeling.dataIso.incidenceIso.lineEquiv l)).1)
    (sourceAmbient.lineLabelEquiv.symm_apply_apply line)

/-- The induced permutation carries the source particle set onto the
target particle set: the second label-side clause of the chart-free
boundary holds as a theorem. -/
theorem definition57ExactEquation510InducedAmbientPermutation_image_particleSet
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (sourceAmbient : Definition57ExactAmbientRealization N source)
    (targetAmbient : Definition57ExactAmbientRealization N target) :
    Finset.image
        (definition57ExactEquation510InducedAmbientPermutation
          relabeling sourceAmbient targetAmbient)
        sourceAmbient.particleSet =
      targetAmbient.particleSet := by
  unfold definition57ExactEquation510InducedAmbientPermutation
  apply Finset.eq_of_subset_of_card_le
  · intro label hmem
    rcases Finset.mem_image.mp hmem with ⟨current, hcurrent, rfl⟩
    exact Equiv.extendSubtype_mem _ current hcurrent
  · rw [Finset.card_image_of_injective _ (Equiv.injective _)]
    have hcard :
        Fintype.card
            (Definition51SubsetLabel sourceAmbient.particleSet) =
          Fintype.card
            (Definition51SubsetLabel targetAmbient.particleSet) :=
      Fintype.card_congr
        ((sourceAmbient.lineLabelEquiv.symm.trans
          relabeling.dataIso.incidenceIso.lineEquiv).trans
          targetAmbient.lineLabelEquiv)
    rw [Fintype.card_coe, Fintype.card_coe] at hcard
    exact le_of_eq hcard.symm

/-- The induced permutation carries the complement of the source particle
set into the complement of the target particle set. -/
theorem definition57ExactEquation510InducedAmbientPermutation_not_mem
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (sourceAmbient : Definition57ExactAmbientRealization N source)
    (targetAmbient : Definition57ExactAmbientRealization N target)
    {label : Definition46ParticleLabel N}
    (hlabel : label ∉ sourceAmbient.particleSet) :
    definition57ExactEquation510InducedAmbientPermutation
        relabeling sourceAmbient targetAmbient label ∉
      targetAmbient.particleSet := by
  unfold definition57ExactEquation510InducedAmbientPermutation
  exact Equiv.extendSubtype_not_mem _ label hlabel

/-- The permuted chart computation: the zero-filled merged configuration
produced by the source boundary's normalized chart at the transported
normalized configuration is the pullback, through the induced ambient
permutation, of the merged configuration produced by the target boundary's
chart.  This replaces the chart computation of the chart-free boundary,
whose particle-set and label hypotheses are unsatisfiable for genuine
relabelings. -/
theorem definition57ExactEquation510_permuted_merged_eq
    {source target : Definition57OneLayerMolecule ell}
    (sourceBoundary : Definition57ExactEquation510CarrierBoundary
      N ell source)
    (targetBoundary : Definition57ExactEquation510CarrierBoundary
      N ell target)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (targetZ : Boltzmann.Configuration d
      target.molecule.data.incidence.lineCount) :
    definition51MergeConfiguration sourceBoundary.ambient.particleSet
        ((definition57ExactEquation510CarrierChart (d := d)
          sourceBoundary).symm
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ)) 0 =
      definition51RelabelFullConfiguration
        (definition57ExactEquation510InducedAmbientPermutation
          relabeling sourceBoundary.ambient targetBoundary.ambient)
        (definition51MergeConfiguration targetBoundary.ambient.particleSet
          ((definition57ExactEquation510CarrierChart (d := d)
            targetBoundary).symm targetZ) 0) := by
  funext label
  rw [definition51RelabelFullConfiguration_apply]
  by_cases hmemS : label ∈ sourceBoundary.ambient.particleSet
  · have hsigma :
        definition57ExactEquation510InducedAmbientPermutation
            relabeling sourceBoundary.ambient targetBoundary.ambient
            label =
          (targetBoundary.ambient.lineLabelEquiv
            (relabeling.dataIso.incidenceIso.lineEquiv
              (sourceBoundary.ambient.lineLabelEquiv.symm
                ⟨label, hmemS⟩))).1 := by
      have h := definition57ExactEquation510InducedAmbientPermutation_lineLabel
        relabeling sourceBoundary.ambient targetBoundary.ambient
        (sourceBoundary.ambient.lineLabelEquiv.symm ⟨label, hmemS⟩)
      rw [Equiv.apply_symm_apply] at h
      exact h
    have hmemT :
        definition57ExactEquation510InducedAmbientPermutation
            relabeling sourceBoundary.ambient targetBoundary.ambient
            label ∈
          targetBoundary.ambient.particleSet := by
      rw [hsigma]
      exact (targetBoundary.ambient.lineLabelEquiv _).2
    rw [definition51MergeConfiguration_apply_mem _ _ _ label hmemS,
      definition51MergeConfiguration_apply_mem _ _ _ _ hmemT]
    show definition57MoleculeDataIsoConfigurationEquiv (d := d)
        relabeling.dataIso targetZ
        (Identity.equivFin
          (sourceBoundary.ambient.lineLabelEquiv.symm ⟨label, hmemS⟩)) =
      targetZ (Identity.equivFin
        (targetBoundary.ambient.lineLabelEquiv.symm ⟨_, hmemT⟩))
    rw [definition57MoleculeDataIsoConfigurationEquiv_apply,
      Equiv.symm_apply_apply]
    have hline :
        targetBoundary.ambient.lineLabelEquiv.symm
            ⟨definition57ExactEquation510InducedAmbientPermutation
              relabeling sourceBoundary.ambient targetBoundary.ambient
              label, hmemT⟩ =
          relabeling.dataIso.incidenceIso.lineEquiv
            (sourceBoundary.ambient.lineLabelEquiv.symm
              ⟨label, hmemS⟩) := by
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext hsigma
    rw [hline]
    rfl
  · have hmemT :
        definition57ExactEquation510InducedAmbientPermutation
            relabeling sourceBoundary.ambient targetBoundary.ambient
            label ∉
          targetBoundary.ambient.particleSet :=
      definition57ExactEquation510InducedAmbientPermutation_not_mem
        relabeling sourceBoundary.ambient targetBoundary.ambient hmemS
    rw [definition51MergeConfiguration_apply_not_mem _ _ _ label hmemS,
      definition51MergeConfiguration_apply_not_mem _ _ _ _ hmemT]
    rfl

/-- Permutation-conjugated ambient coherence of a uniform carrier boundary
family: footnote 8's representation independence.  The label-side clauses
of the chart-free boundary are theorems of the induced permutation, so
only the three event clauses remain, each comparing the target event at a
shared ambient configuration with the source event at the configuration
pulled back through the induced permutation.  No inhabitant is asserted.

Audit note: the reconstructed-cluster clause below still demands literal
equality of the reconstructed standalone molecules, which carry ambient
labels, so it repeats the label-preservation forcing at the molecule
level; its permutation-conjugated restatement — target molecule equal to
the induced relabeling of the source molecule — is staged work. -/
structure Definition57ExactEquation510PermutedAmbientCoherenceBoundary
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (family :
      Definition57ExactEquation510UniformCarrierBoundaryFamily N ell) :
    Prop where
  cluster_molecule_eq : ∀
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (cluster : Definition57ExactCluster source.molecule),
    (family target).clusters.molecule
        (definition57ExactEquation510UniformClusterEquiv
          relabeling cluster) =
      (family source).clusters.molecule cluster
  pair_event_iff : ∀
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (pair : Definition57ExactJoinedClusterEdgePair source)
    (z0 : Definition51FullConfiguration d N),
    Definition57ExactJoinedPairInteractionEvent truncated target
        (family target) z0
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair) ↔
      Definition57ExactJoinedPairInteractionEvent truncated source
        (family source)
        (definition51RelabelFullConfiguration
          (definition57ExactEquation510InducedAmbientPermutation
            relabeling (family source).ambient (family target).ambient)
          z0) pair
  order_event_iff : ∀
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (z0 : Definition51FullConfiguration d N),
    Definition57ExactCertifiedOverlapOrderEvent truncated target
        (family target).ambient z0 ↔
      Definition57ExactCertifiedOverlapOrderEvent truncated source
        (family source).ambient
        (definition51RelabelFullConfiguration
          (definition57ExactEquation510InducedAmbientPermutation
            relabeling (family source).ambient (family target).ambient)
          z0)

end

end Boltzmann.HardSphere
