module

public import Boltzmann.HardSphere.Section5TopologicalComponentIsolation
public import Boltzmann.HardSphere.Section5ActualSubsetComparison

/-!
# A genuine whole-component restriction reads the actual subsystem

The restriction's original line equivalence and physical naming identify
its exact particle subset. Actual body collisions stay in their original
complete component, so the proved nested-subset comparison applies. Thus
the independently selected truncated subsystem agrees on the original
closed interval with the retained particles of the actual source path.
No isolation, certificate, or flow-agreement premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

private theorem native_label {N ell : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (particle : Fin (Fintype.card (Definition51SubsetLabel M.particleSet))) :
    M.particleLabel (Identity.equivFin.symm (M.lineToSubsetIndexEquiv.symm particle)) =
      ((Fintype.equivFin (Definition51SubsetLabel M.particleSet)).symm particle).1 := by
  simp only [Definition53OneLayerCMolecule.particleLabel,
    Definition53OneLayerCMolecule.lineToSubsetIndexEquiv, Equiv.symm_trans_apply,
    Equiv.apply_symm_apply]

/-- A physical complete-component restriction has exactly the actual
source trajectory on its retained particles throughout the CLOSED original
interval. The AE set precedes all source/target molecules, component sets,
restriction presentations and original body witnesses. -/
theorem ae_componentPartialTrajectory_eq_restriction
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell : ℕ) (source target : Definition53OneLayerCMolecule N ell)
        (components : Finset source.data.incidence.MoleculeComponent)
        (restriction : ComponentRestrictionRealization source.data target.data components)
        (_labels : ∀ line, target.particleLabel line = source.particleLabel (restriction.lineEquiv.symm line).1)
        (tau : ℝ≥0)
        (_witness : TopologicalMoleculeWitness (epsilon := epsilon) tau source
          (moleculePartialTrajectory hd positive Lambda Gamma source initial)),
        ∀ query ≤ tau, ∀ line : target.data.incidence.Line,
          moleculePartialTrajectory hd positive Lambda Gamma target initial query (Identity.equivFin line) =
            moleculePartialTrajectory hd positive Lambda Gamma source initial query
              (Identity.equivFin (restriction.lineEquiv.symm line).1) := by
  filter_upwards [ae_nestedSubset_prefixEquivalent_of_isolated (N := N) hd positive Lambda Gamma]
    with initial compare
  intro ell source target components restriction labels tau witness
  have included : target.particleSet ⊆ source.particleSet := by
    intro label member
    let line := target.lineLabelEquiv.symm ⟨label, member⟩
    have same : target.particleLabel line = label :=
      congrArg Subtype.val (target.lineLabelEquiv.apply_symm_apply ⟨label, member⟩)
    rw [← same, labels]
    exact source.particleLabel_mem _
  have selected (line : source.data.incidence.Line) :
      source.particleLabel line ∈ target.particleSet ↔
        source.data.incidence.moleculeComponentOfLine source.wellFormed.lineEndWellFormed line ∈ components := by
    constructor
    · intro member
      let localLine := target.lineLabelEquiv.symm ⟨source.particleLabel line, member⟩
      have named : target.particleLabel localLine = source.particleLabel line :=
        congrArg Subtype.val (target.lineLabelEquiv.apply_symm_apply _)
      have sameLine : (restriction.lineEquiv.symm localLine).1 = line :=
        source.lineLabelEquiv.injective (Subtype.ext ((labels localLine).symm.trans named))
      simpa only [sameLine] using restriction.sourceComponentOf_targetLine_mem localLine
    · intro member
      let retained : ComponentRestrictionLine source.data source.wellFormed.lineEndWellFormed components :=
        ⟨line, (source.data.mem_linesInMoleculeComponents_iff _ _ _).mpr member⟩
      let localLine := restriction.lineEquiv retained
      have sameLine : (restriction.lineEquiv.symm localLine).1 = line :=
        congrArg Subtype.val (restriction.lineEquiv.symm_apply_apply retained)
      have named := labels localLine
      rw [sameLine] at named
      rw [← named]
      exact target.particleLabel_mem _
  let embed := subsetInclusionEmbedding included
  have embedLabel (particle : Fin (Fintype.card (Definition51SubsetLabel target.particleSet))) :
      ((Fintype.equivFin (Definition51SubsetLabel source.particleSet)).symm (embed particle)).1 =
        ((Fintype.equivFin (Definition51SubsetLabel target.particleSet)).symm particle).1 := by
    simp only [embed, subsetInclusionEmbedding, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply]
  have rangeLabel (particle : Fin (Fintype.card (Definition51SubsetLabel source.particleSet)))
      (member : ((Fintype.equivFin (Definition51SubsetLabel source.particleSet)).symm particle).1 ∈ target.particleSet) :
      particle ∈ Set.range embed := by
    refine ⟨(Fintype.equivFin (Definition51SubsetLabel target.particleSet))
      ⟨((Fintype.equivFin (Definition51SubsetLabel source.particleSet)).symm particle).1, member⟩, ?_⟩
    apply (Fintype.equivFin (Definition51SubsetLabel source.particleSet)).symm.injective
    apply Subtype.ext
    rw [embedLabel, Equiv.symm_apply_apply]
  have paths : TrajectoryConjugate
      (moleculePartialTrajectory hd positive Lambda Gamma source initial)
      (subsetRawTrajectory hd positive Lambda Gamma source.particleSet
        (definition51RestrictConfiguration source.particleSet initial)) source.lineToSubsetIndexEquiv := by
    intro time particle
    rfl
  have isolated : ∀ time ∈ Set.Icc 0 tau,
      ∀ (first : Fin (Fintype.card (Definition51SubsetLabel target.particleSet)))
        (other : Fin (Fintype.card (Definition51SubsetLabel source.particleSet))) (normal : Velocity d),
        CollisionAtPair epsilon
          (subsetRawTrajectory hd positive Lambda Gamma source.particleSet
            (definition51RestrictConfiguration source.particleSet initial)) time (embed first) other normal →
        other ∈ Set.range embed := by
    intro time inWindow first other normal collision
    have pulled : CollisionAtPair epsilon
        (moleculePartialTrajectory hd positive Lambda Gamma source initial) time
        (source.lineToSubsetIndexEquiv.symm (embed first)) (source.lineToSubsetIndexEquiv.symm other) normal := by
      apply (paths.collisionAtPair_iff epsilon time _ _ normal).mpr
      simpa only [Equiv.apply_symm_apply] using collision
    have firstMember : source.particleLabel
        (Identity.equivFin.symm (source.lineToSubsetIndexEquiv.symm (embed first))) ∈ target.particleSet := by
      rw [native_label, embedLabel]
      exact ((Fintype.equivFin (Definition51SubsetLabel target.particleSet)).symm first).2
    have otherRetained := collision_partner_in_selected_components witness components inWindow.2
      ((selected _).mp firstMember) pulled
    have otherMember := (selected _).mpr otherRetained
    rw [native_label] at otherMember
    exact rangeLabel other otherMember
  have historyEq := compare target.particleSet source.particleSet included tau isolated
  intro query bounded line
  let localParticle := target.lineToSubsetIndexEquiv (Identity.equivFin line)
  have embeddingRead : embed localParticle =
      source.lineToSubsetIndexEquiv (Identity.equivFin (restriction.lineEquiv.symm line).1) := by
    apply (Fintype.equivFin (Definition51SubsetLabel source.particleSet)).symm.injective
    apply Subtype.ext
    rw [embedLabel]
    simpa only [localParticle, Definition53OneLayerCMolecule.lineToSubsetIndexEquiv,
      Equiv.trans_apply, Equiv.symm_apply_apply,
      Definition53OneLayerCMolecule.particleLabel] using labels line
  have read := congrFun ((trajectoryPrefixEquivalent_iff.mp historyEq) query bounded) localParticle
  change _ = subsetRawTrajectory hd positive Lambda Gamma source.particleSet
    (definition51RestrictConfiguration source.particleSet initial) query (embed localParticle) at read
  rw [embeddingRead] at read
  exact read

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
