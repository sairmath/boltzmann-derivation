module

public import Boltzmann.HardSphere.Section5TopologicalInteractionTimeRigidity
public import Boltzmann.Molecule.AssociatedReductionTrajectoryRecovery

/-!
# Cross-particle contacts occur on original component edges

The existing GLOBAL maximal-piece coverage gives the original edge on
each actual component at any closed-window time, including collision
endpoints. Physical labels and the unordered pair are unchanged. No
extra piece-coverage or first-contact premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

private theorem edge_at_label
    {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
    {Lambda Gamma : ℕ} {tau : ℝ≥0} {M : Definition53OneLayerCMolecule N ell}
    {initial : Definition51FullConfiguration d N}
    (witness : ActualMoleculeWitness hd positive Lambda Gamma tau M initial)
    (label : Definition51SubsetLabel M.particleSet) (time : ℝ≥0) (bounded : time ≤ tau) :
    ∃ edge : M.data.incidence.Edge,
      M.lineLabelEquiv (M.data.incidence.lineOfEdge edge) = label ∧
      time ∈ (witness.reduction.segmentPieceEquiv (M.data.incidence.maximalOvSegmentOf edge)).1.times := by
  let line := M.lineLabelEquiv.symm label
  obtain ⟨piece, properties, _⟩ := existsUnique_maximalTrajectoryLinearPiece_through_time
    (moleculePartialTrajectory hd positive Lambda Gamma M initial)
    (associatedTransportTime M.data tau) (Identity.equivFin line) time
    (by simpa only [M.associatedTransportTime_eq] using bounded)
  obtain ⟨segment, represented⟩ := witness.reduction.segmentPieceEquiv.surjective piece
  have member : time ∈ (witness.reduction.segmentPieceEquiv segment).1.times := by
    rw [represented]
    exact properties.2
  obtain ⟨edge, edgeMember, _cell⟩ :=
    witness.reduction.mem_definition73OvSegmentTimeCell_of_mem_segmentPiece segment time member
  have canonical : M.data.incidence.maximalOvSegmentOf edge = segment :=
    (M.data.incidence.eq_maximalOvSegmentOf_of_mem segment edgeMember).symm
  have named : witness.reduction.lineParticle line = Identity.equivFin line :=
    DFunLike.congr_fun witness.lineParticleEquiv_eq line
  have sameLine : M.data.incidence.lineOfEdge edge = line := by
    apply witness.reduction.lineParticle_injective
    rw [← witness.reduction.segmentPiece_particle_eq_lineParticle edge, canonical, represented, named]
    exact properties.1
  refine ⟨edge, ?_, ?_⟩
  · rw [sameLine]
    exact M.lineLabelEquiv.apply_symm_apply label
  · simpa only [canonical] using member

/-- Every actual composed cross-particle precollision on the closed window
has an original edge in BOTH complete component pieces, with exactly the
same physical unordered pair. -/
theorem exists_edgePrecollisionAt_of_crossPrecollision
    {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
    {Lambda Gamma : ℕ} {tau : ℝ≥0} {molecules : Definition53DisjointMoleculePair N ell}
    {initial : Definition51FullConfiguration d N}
    (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (time : ℝ≥0) (window : time ∈ Set.Icc 0 tau)
    (first : Definition51SubsetLabel molecules.first.particleSet)
    (second : Definition51SubsetLabel molecules.second.particleSet)
    (precollision : ParticlePairPrecollisionalAt epsilon
      (composedUnionTrajectory hd positive Lambda Gamma molecules initial) time
      (distinctParticlePair
        (molecules.unionLabelEquivFin (molecules.firstLabelInUnion first))
        (molecules.unionLabelEquivFin (molecules.secondLabelInUnion second)) (by
          apply molecules.unionLabelEquivFin.injective.ne
          exact molecules.firstLabelInUnion_ne_secondLabelInUnion _ _))) :
    ∃ (firstEdge : molecules.first.data.incidence.Edge)
      (secondEdge : molecules.second.data.incidence.Edge),
      molecules.firstEdgeParticle firstEdge = molecules.unionLabelEquivFin (molecules.firstLabelInUnion first) ∧
      molecules.secondEdgeParticle secondEdge = molecules.unionLabelEquivFin (molecules.secondLabelInUnion second) ∧
      EdgePrecollisionAt context firstEdge secondEdge time := by
  obtain ⟨firstEdge, firstNamed, firstMember⟩ := edge_at_label context.firstReduction first time window.2
  obtain ⟨secondEdge, secondNamed, secondMember⟩ := edge_at_label context.secondReduction second time window.2
  have firstEq : molecules.firstEdgeParticle firstEdge =
      molecules.unionLabelEquivFin (molecules.firstLabelInUnion first) := by
    unfold Definition53DisjointMoleculePair.firstEdgeParticle
    rw [firstNamed]
  have secondEq : molecules.secondEdgeParticle secondEdge =
      molecules.unionLabelEquivFin (molecules.secondLabelInUnion second) := by
    unfold Definition53DisjointMoleculePair.secondEdgeParticle
    rw [secondNamed]
  refine ⟨firstEdge, secondEdge, firstEq, secondEq, window, firstMember, secondMember, ?_⟩
  simpa only [Definition53DisjointMoleculePair.edgeParticlePair, firstEq, secondEq] using precollision

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
