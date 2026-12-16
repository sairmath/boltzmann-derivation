module

public import Boltzmann.HardSphere.Section5PairComposedChart

/-!
# Genuine timed interactions across different ambient particle carriers

The accepted actual molecule comparison supplies both component histories.
The exact composed union chart preserves their original full edge pieces,
precollision clocks and raw truncation Boolean. No interaction or contact
identity is assumed at the final actual AE endpoint.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

private def chartWitness
    {d K N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {first : Definition53OneLayerCMolecule K ell} {second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data)
    {firstPath : RawTrajectory d first.data.incidence.lineCount}
    {secondPath : RawTrajectory d second.data.incidence.lineCount}
    (paths : TrajectoryConjugate firstPath secondPath iso.incidenceIso.lineIndexEquiv)
    (witness : TopologicalMoleculeWitness (epsilon := epsilon) tau first firstPath) :
    TopologicalMoleculeWitness (epsilon := epsilon) tau second secondPath where
  reduction := witness.reduction.isoTransport iso paths second.wellFormed
  particleLines := by
    intro targetEdge
    obtain ⟨edge, rfl⟩ := iso.incidenceIso.edgeEquiv.surjective targetEdge
    rw [← iso.incidenceIso.cSkeletonEdgeEquiv_maximalOvSegmentOf,
      AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_particle, witness.particleLines]
    change iso.incidenceIso.lineIndexEquiv (Identity.equivFin (first.data.incidence.lineOfEdge edge)) =
      Identity.equivFin (second.data.incidence.lineOfEdge (iso.incidenceIso.edgeEquiv edge))
    rw [iso.incidenceIso.lineOfEdge_map]
    simp only [RawIncidenceIso.lineIndexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]

private theorem chartPieceTimes
    {d K N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {first : Definition53OneLayerCMolecule K ell} {second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data)
    {firstPath : RawTrajectory d first.data.incidence.lineCount}
    {secondPath : RawTrajectory d second.data.incidence.lineCount}
    (paths : TrajectoryConjugate firstPath secondPath iso.incidenceIso.lineIndexEquiv)
    (source : TopologicalMoleculeWitness (epsilon := epsilon) tau first firstPath)
    (target : TopologicalMoleculeWitness (epsilon := epsilon) tau second secondPath)
    (edge : first.data.incidence.Edge) :
    (source.reduction.segmentPieceEquiv (first.data.incidence.maximalOvSegmentOf edge)).1.times =
      (target.reduction.segmentPieceEquiv
        (second.data.incidence.maximalOvSegmentOf (iso.incidenceIso.edgeEquiv edge))).1.times := by
  let transported := chartWitness iso paths source
  have identical := definition53Reduction_edgePiece_eq second.wellFormed
    transported.particleLines target.particleLines (iso.incidenceIso.edgeEquiv edge)
  have times := AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_times iso paths
    second.wellFormed source.reduction (first.data.incidence.maximalOvSegmentOf edge)
  rw [iso.incidenceIso.cSkeletonEdgeEquiv_maximalOvSegmentOf] at times
  exact times.symm.trans (congrArg (fun piece => piece.1.times) identical)

variable {d K N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
  {Lambda Gamma : ℕ} {tau : ℝ≥0}
  {source : Definition53DisjointMoleculePair K ell} {target : Definition53DisjointMoleculePair N ell}
  (firstIso : MoleculeDataIso source.first.data target.first.data)
  (secondIso : MoleculeDataIso source.second.data target.second.data)
  {firstInput : Definition51FullConfiguration d K} {secondInput : Definition51FullConfiguration d N}
  (firstPaths : TrajectoryConjugate
    (moleculePartialTrajectory hd positive Lambda Gamma source.first firstInput)
    (moleculePartialTrajectory hd positive Lambda Gamma target.first secondInput) firstIso.incidenceIso.lineIndexEquiv)
  (secondPaths : TrajectoryConjugate
    (moleculePartialTrajectory hd positive Lambda Gamma source.second firstInput)
    (moleculePartialTrajectory hd positive Lambda Gamma target.second secondInput) secondIso.incidenceIso.lineIndexEquiv)

include firstPaths secondPaths

private theorem chartContact
    (firstContext : EdgeContext hd positive Lambda Gamma tau source firstInput)
    (secondContext : EdgeContext hd positive Lambda Gamma tau target secondInput)
    (firstEdge : source.first.data.incidence.Edge) (secondEdge : source.second.data.incidence.Edge)
    (time : ℝ≥0) :
    EdgePrecollisionAt firstContext firstEdge secondEdge time ↔
      EdgePrecollisionAt secondContext (firstIso.incidenceIso.edgeEquiv firstEdge)
        (secondIso.incidenceIso.edgeEquiv secondEdge) time := by
  have paths := composedUnionTrajectory_dataIso firstIso secondIso hd positive Lambda Gamma
    firstInput secondInput firstPaths secondPaths
  have physical := paths.particlePairPrecollisionalAt_iff epsilon time (source.edgeParticlePair firstEdge secondEdge)
  rw [pairDataIsoUnionIndex_edgeParticlePair] at physical
  have firstTimes := chartPieceTimes firstIso firstPaths firstContext.firstReduction secondContext.firstReduction firstEdge
  have secondTimes := chartPieceTimes secondIso secondPaths firstContext.secondReduction secondContext.secondReduction secondEdge
  unfold EdgePrecollisionAt EdgeContext.firstEdgePiece EdgeContext.secondEdgePiece
  rw [firstTimes, secondTimes]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl physical))

private theorem chartInteraction
    (firstContext : EdgeContext hd positive Lambda Gamma tau source firstInput)
    (secondContext : EdgeContext hd positive Lambda Gamma tau target secondInput)
    (firstEdge : source.first.data.incidence.Edge) (secondEdge : source.second.data.incidence.Edge) :
    EdgeInteraction firstContext firstEdge secondEdge ↔
      EdgeInteraction secondContext (firstIso.incidenceIso.edgeEquiv firstEdge)
        (secondIso.incidenceIso.edgeEquiv secondEdge) := by
  apply not_congr
  have contacts := chartContact firstIso secondIso firstPaths secondPaths firstContext secondContext firstEdge secondEdge
  unfold EdgeNoninteraction NoOverlap TruncatedOverlap
  apply or_congr
  · exact forall_congr' (fun time => not_congr (contacts time))
  · apply exists_congr
    intro time
    apply and_congr (contacts time)
    have gate := rawCausalGoverningValue_conjugate (epsilon := epsilon)
      (composedUnionTrajectory_dataIso firstIso secondIso hd positive Lambda Gamma
        firstInput secondInput firstPaths secondPaths)
      Lambda Gamma time (source.edgeParticlePair firstEdge secondEdge)
    rw [pairDataIsoUnionIndex_edgeParticlePair] at gate
    rw [gate]

/-- Actual component history comparison preserves the entire timed
interaction, including both original maximal pieces and the raw gate. -/
theorem exists_interaction_contact_dataIso
    (firstEdge : source.first.data.incidence.Edge) (secondEdge : source.second.data.incidence.Edge)
    (time : ℝ≥0) :
    (∃ context : EdgeContext hd positive Lambda Gamma tau source firstInput,
      EdgeInteraction context firstEdge secondEdge ∧ EdgePrecollisionAt context firstEdge secondEdge time) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau target secondInput,
      EdgeInteraction context (firstIso.incidenceIso.edgeEquiv firstEdge) (secondIso.incidenceIso.edgeEquiv secondEdge) ∧
        EdgePrecollisionAt context (firstIso.incidenceIso.edgeEquiv firstEdge)
          (secondIso.incidenceIso.edgeEquiv secondEdge) time) := by
  constructor
  · rintro ⟨context, interaction, contact⟩
    let mapped : EdgeContext hd positive Lambda Gamma tau target secondInput :=
      ⟨chartWitness firstIso firstPaths context.firstReduction, chartWitness secondIso secondPaths context.secondReduction⟩
    exact ⟨mapped,
      (chartInteraction firstIso secondIso firstPaths secondPaths context mapped firstEdge secondEdge).mp interaction,
      (chartContact firstIso secondIso firstPaths secondPaths context mapped firstEdge secondEdge time).mp contact⟩
  · rintro ⟨context, interaction, contact⟩
    let mapped : EdgeContext hd positive Lambda Gamma tau source firstInput :=
      ⟨chartWitness firstIso.symm firstPaths.symm context.firstReduction,
        chartWitness secondIso.symm secondPaths.symm context.secondReduction⟩
    exact ⟨mapped,
      (chartInteraction firstIso secondIso firstPaths secondPaths mapped context firstEdge secondEdge).mpr interaction,
      (chartContact firstIso secondIso firstPaths secondPaths mapped context firstEdge secondEdge time).mpr contact⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
