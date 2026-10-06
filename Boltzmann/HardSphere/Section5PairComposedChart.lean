module

public import Boltzmann.HardSphere.Section5ActualPairChartComparison
public import Boltzmann.HardSphere.Section5ActualAEInteractionPresentation

/-!
# Composed pair histories across actual ambient coordinate charts

The existing exact union-label equivalence transports the two edge
particles. Once the two actual component histories are identified, their
literal composed union histories and raw truncation Boolean use this SAME
coordinate equivalence, independently of ambient particle counts.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d K N ell : ℕ}
  {source : Definition53DisjointMoleculePair K ell} {target : Definition53DisjointMoleculePair N ell}
  (firstIso : MoleculeDataIso source.first.data target.first.data)
  (secondIso : MoleculeDataIso source.second.data target.second.data)

private theorem unionIndex_first (edge : source.first.data.incidence.Edge) :
    actualSubsetIndexEquiv (pairDataIsoUnionLabelEquiv firstIso secondIso) (source.firstEdgeParticle edge) =
      target.firstEdgeParticle (firstIso.incidenceIso.edgeEquiv edge) := by
  simp only [actualSubsetIndexEquiv, Definition53DisjointMoleculePair.firstEdgeParticle,
    Definition53DisjointMoleculePair.unionLabelEquivFin, Equiv.trans_apply, Equiv.symm_apply_apply,
    pairDataIsoUnionLabelEquiv_first, moleculeDataIsoLabelEquiv,
    firstIso.incidenceIso.lineOfEdge_map]

private theorem unionIndex_second (edge : source.second.data.incidence.Edge) :
    actualSubsetIndexEquiv (pairDataIsoUnionLabelEquiv firstIso secondIso) (source.secondEdgeParticle edge) =
      target.secondEdgeParticle (secondIso.incidenceIso.edgeEquiv edge) := by
  simp only [actualSubsetIndexEquiv, Definition53DisjointMoleculePair.secondEdgeParticle,
    Definition53DisjointMoleculePair.unionLabelEquivFin, Equiv.trans_apply, Equiv.symm_apply_apply,
    pairDataIsoUnionLabelEquiv_second, moleculeDataIsoLabelEquiv,
    secondIso.incidenceIso.lineOfEdge_map]

/-- The complete original interacting particle pair maps through the
same actual union chart, including its unordered orientation. -/
theorem pairDataIsoUnionIndex_edgeParticlePair
    (firstEdge : source.first.data.incidence.Edge) (secondEdge : source.second.data.incidence.Edge) :
    distinctLabelPairCongr (actualSubsetIndexEquiv (pairDataIsoUnionLabelEquiv firstIso secondIso))
      (source.edgeParticlePair firstEdge secondEdge) =
      target.edgeParticlePair (firstIso.incidenceIso.edgeEquiv firstEdge)
        (secondIso.incidenceIso.edgeEquiv secondEdge) := by
  apply Subtype.ext
  change Sym2.mk
      (actualSubsetIndexEquiv (pairDataIsoUnionLabelEquiv firstIso secondIso) (source.firstEdgeParticle firstEdge))
      (actualSubsetIndexEquiv (pairDataIsoUnionLabelEquiv firstIso secondIso) (source.secondEdgeParticle secondEdge)) = _
  rw [unionIndex_first, unionIndex_second]
  rfl

variable (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
  (firstInput : Definition51FullConfiguration d K) (secondInput : Definition51FullConfiguration d N)

/-- The two actual component histories determine the actual composed
union history under the exact same physical label chart. -/
theorem composedUnionTrajectory_dataIso
    (firstPaths : TrajectoryConjugate
      (moleculePartialTrajectory hd positive Lambda Gamma source.first firstInput)
      (moleculePartialTrajectory hd positive Lambda Gamma target.first secondInput) firstIso.incidenceIso.lineIndexEquiv)
    (secondPaths : TrajectoryConjugate
      (moleculePartialTrajectory hd positive Lambda Gamma source.second firstInput)
      (moleculePartialTrajectory hd positive Lambda Gamma target.second secondInput) secondIso.incidenceIso.lineIndexEquiv) :
    TrajectoryConjugate (composedUnionTrajectory hd positive Lambda Gamma source firstInput)
      (composedUnionTrajectory hd positive Lambda Gamma target secondInput)
      (actualSubsetIndexEquiv (pairDataIsoUnionLabelEquiv firstIso secondIso)) := by
  have firstRead (time : ℝ≥0) (edge : source.first.data.incidence.Edge) :
      composedUnionTrajectory hd positive Lambda Gamma source firstInput time (source.firstEdgeParticle edge) =
        composedUnionTrajectory hd positive Lambda Gamma target secondInput time
          (actualSubsetIndexEquiv (pairDataIsoUnionLabelEquiv firstIso secondIso) (source.firstEdgeParticle edge)) := by
    rw [unionIndex_first, composedUnionTrajectory_firstEdgeParticle, composedUnionTrajectory_firstEdgeParticle]
    simpa only [Definition53OneLayerCMolecule.edgeParticle, RawIncidenceIso.lineIndexEquiv,
      Equiv.trans_apply, Equiv.symm_apply_apply, firstIso.incidenceIso.lineOfEdge_map] using
      (firstPaths time (source.first.edgeParticle edge))
  have secondRead (time : ℝ≥0) (edge : source.second.data.incidence.Edge) :
      composedUnionTrajectory hd positive Lambda Gamma source firstInput time (source.secondEdgeParticle edge) =
        composedUnionTrajectory hd positive Lambda Gamma target secondInput time
          (actualSubsetIndexEquiv (pairDataIsoUnionLabelEquiv firstIso secondIso) (source.secondEdgeParticle edge)) := by
    rw [unionIndex_second, composedUnionTrajectory_secondEdgeParticle, composedUnionTrajectory_secondEdgeParticle]
    simpa only [Definition53OneLayerCMolecule.edgeParticle, RawIncidenceIso.lineIndexEquiv,
      Equiv.trans_apply, Equiv.symm_apply_apply, secondIso.incidenceIso.lineOfEdge_map] using
      (secondPaths time (source.second.edgeParticle edge))
  intro time particle
  obtain ⟨label, rfl⟩ := source.unionLabelEquivFin.surjective particle
  obtain ⟨part, rfl⟩ := (Equiv.Finset.union source.first.particleSet source.second.particleSet
    source.particleSets_disjoint).surjective label
  cases part with
  | inl label =>
      let line := source.first.lineLabelEquiv.symm label
      let edge := (source.first.wellFormed.lineEndWellFormed.bottomEndOf line).1
      have named : source.first.lineLabelEquiv (source.first.data.incidence.lineOfEdge edge) = label := by
        rw [source.first.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf]
        exact source.first.lineLabelEquiv.apply_symm_apply label
      change composedUnionTrajectory hd positive Lambda Gamma source firstInput time
        (source.unionLabelEquivFin (source.firstLabelInUnion label)) = _
      rw [← named]
      exact firstRead time edge
  | inr label =>
      let line := source.second.lineLabelEquiv.symm label
      let edge := (source.second.wellFormed.lineEndWellFormed.bottomEndOf line).1
      have named : source.second.lineLabelEquiv (source.second.data.incidence.lineOfEdge edge) = label := by
        rw [source.second.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf]
        exact source.second.lineLabelEquiv.apply_symm_apply label
      change composedUnionTrajectory hd positive Lambda Gamma source firstInput time
        (source.unionLabelEquivFin (source.secondLabelInUnion label)) = _
      rw [← named]
      exact secondRead time edge

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
