module

public import Boltzmann.HardSphere.Section5ActualAEMoleculePresentation
public import Boltzmann.HardSphere.Section5TopologicalMoleculePresentation
public import Boltzmann.HardSphere.Section5TopologicalInteractions
public import Boltzmann.HardSphere.Section5ActualAERawGateRelabel

/-!
# Actual edge interactions under complete physical presentation changes

The two canonical subset sets determine the same actual ambient composition.
The original union chart, represented edge particles and maximal-piece
transport supply both complete contact carriers. Existing witness uniqueness
compares arbitrary target witnesses. The actual raw truncation Boolean is
transported by its proved conjugacy theorem. All conclusions are pointwise,
including the false interaction event off component support. The body and
stronger event share the piece/contact/raw-gate comparison; each event keeps
its own constructed witness transport.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Equal component particle sets give the same actual composed path
under the original identity-on-physical-labels union chart. -/
theorem composedUnionTrajectory_sameParticleSets
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (source target : Definition53DisjointMoleculePair N ell)
    (firstSet : target.first.particleSet = source.first.particleSet)
    (secondSet : target.second.particleSet = source.second.particleSet)
    (initial : Definition51FullConfiguration d N) :
    TrajectoryConjugate (composedUnionTrajectory hd positive Lambda Gamma source initial)
      (composedUnionTrajectory hd positive Lambda Gamma target initial)
      (definition53SameParticleSetsUnionIndexEquiv source target firstSet secondSet) := by
  intro time particle
  have indexEq : (Fintype.equivFin (Definition51SubsetLabel target.unionParticleSet)).symm
      (definition53SameParticleSetsUnionIndexEquiv source target firstSet secondSet particle) =
    definition53SameParticleSetsUnionCastEquiv source target firstSet secondSet
      ((Fintype.equivFin (Definition51SubsetLabel source.unionParticleSet)).symm particle) := by
    simp only [definition53SameParticleSetsUnionIndexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  change ambientComposedPartialFlowMap hd positive Lambda Gamma source.composedSubsets time initial
      ((Fintype.equivFin (Definition51SubsetLabel source.unionParticleSet)).symm particle).1 =
    ambientComposedPartialFlowMap hd positive Lambda Gamma target.composedSubsets time initial
      ((Fintype.equivFin (Definition51SubsetLabel target.unionParticleSet)).symm
        (definition53SameParticleSetsUnionIndexEquiv source target firstSet secondSet particle)).1
  rw [indexEq, definition53SameParticleSetsUnionCastEquiv_coe,
    definition53ComposedSubsets_congr source target firstSet secondSet]

namespace Topological

private theorem witnessPieceTimes_iso
    {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
    {Lambda Gamma : ℕ} {tau : ℝ≥0} {initial : Definition51FullConfiguration d N}
    {first second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data)
    (labels : ∀ line, second.particleLabel (iso.incidenceIso.lineEquiv line) = first.particleLabel line)
    (source : ActualMoleculeWitness hd positive Lambda Gamma tau first initial)
    (target : ActualMoleculeWitness hd positive Lambda Gamma tau second initial)
    (edge : first.data.incidence.Edge) :
    (source.reduction.segmentPieceEquiv (first.data.incidence.maximalOvSegmentOf edge)).1.times =
      (target.reduction.segmentPieceEquiv
        (second.data.incidence.maximalOvSegmentOf (iso.incidenceIso.edgeEquiv edge))).1.times := by
  let transported := ActualMoleculeWitness.physicalIsoMap iso labels source
  have identical := definition53Reduction_edgePiece_eq second.wellFormed
    transported.particleLines target.particleLines (iso.incidenceIso.edgeEquiv edge)
  have times := AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_times iso
    (moleculePartialTrajectory_isoConjugate hd positive Lambda Gamma iso labels initial)
    second.wellFormed source.reduction (first.data.incidence.maximalOvSegmentOf edge)
  rw [iso.incidenceIso.cSkeletonEdgeEquiv_maximalOvSegmentOf] at times
  exact times.symm.trans (congrArg (fun piece => piece.1.times) identical)

variable {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
  {Lambda Gamma : ℕ} {tau : ℝ≥0} {initial : Definition51FullConfiguration d N}
  {source target : Definition53DisjointMoleculePair N ell}
  (firstIso : MoleculeDataIso source.first.data target.first.data)
  (firstLabels : ∀ line, target.first.particleLabel (firstIso.incidenceIso.lineEquiv line) =
    source.first.particleLabel line)
  (secondIso : MoleculeDataIso source.second.data target.second.data)
  (secondLabels : ∀ line, target.second.particleLabel (secondIso.incidenceIso.lineEquiv line) =
    source.second.particleLabel line)

include firstLabels secondLabels

/-- Actual contacts preserve the original closed window and BOTH full
edge-piece carriers under physical presentation isomorphism, for any
independently selected genuine contexts on the two sides. -/
theorem edgePrecollisionAt_iso_iff
    (firstContext : EdgeContext hd positive Lambda Gamma tau source initial)
    (secondContext : EdgeContext hd positive Lambda Gamma tau target initial)
    (firstEdge : source.first.data.incidence.Edge)
    (secondEdge : source.second.data.incidence.Edge) (time : ℝ≥0) :
    EdgePrecollisionAt firstContext firstEdge secondEdge time ↔
      EdgePrecollisionAt secondContext (firstIso.incidenceIso.edgeEquiv firstEdge)
        (secondIso.incidenceIso.edgeEquiv secondEdge) time := by
  let firstSet := section5ParticleSet_eq_of_labelMap firstIso firstLabels
  let secondSet := section5ParticleSet_eq_of_labelMap secondIso secondLabels
  have paths := composedUnionTrajectory_sameParticleSets hd positive Lambda Gamma
    source target firstSet secondSet initial
  have physical := paths.particlePairPrecollisionalAt_iff epsilon time
    (source.edgeParticlePair firstEdge secondEdge)
  rw [definition53SameParticleSetsUnionIndexEquiv_edgeParticlePair
    source target firstSet secondSet firstIso firstLabels secondIso secondLabels] at physical
  have firstTimes := witnessPieceTimes_iso firstIso firstLabels
    firstContext.firstReduction secondContext.firstReduction firstEdge
  have secondTimes := witnessPieceTimes_iso secondIso secondLabels
    firstContext.secondReduction secondContext.secondReduction secondEdge
  unfold EdgePrecollisionAt EdgeContext.firstEdgePiece EdgeContext.secondEdgePiece
  rw [firstTimes, secondTimes]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl physical))

private theorem edgeNoninteraction_iso_iff
    (firstContext : EdgeContext hd positive Lambda Gamma tau source initial)
    (secondContext : EdgeContext hd positive Lambda Gamma tau target initial)
    (firstEdge : source.first.data.incidence.Edge)
    (secondEdge : source.second.data.incidence.Edge) :
    EdgeNoninteraction firstContext firstEdge secondEdge ↔
      EdgeNoninteraction secondContext (firstIso.incidenceIso.edgeEquiv firstEdge)
        (secondIso.incidenceIso.edgeEquiv secondEdge) := by
  have contacts := edgePrecollisionAt_iso_iff firstIso firstLabels secondIso secondLabels
    firstContext secondContext firstEdge secondEdge
  unfold EdgeNoninteraction NoOverlap TruncatedOverlap
  apply or_congr
  · exact forall_congr' (fun time => not_congr (contacts time))
  · apply exists_congr
    intro time
    apply and_congr (contacts time)
    let firstSet := section5ParticleSet_eq_of_labelMap firstIso firstLabels
    let secondSet := section5ParticleSet_eq_of_labelMap secondIso secondLabels
    have gate := rawCausalGoverningValue_conjugate (epsilon := epsilon)
      (composedUnionTrajectory_sameParticleSets hd positive Lambda Gamma
        source target firstSet secondSet initial)
      Lambda Gamma time (source.edgeParticlePair firstEdge secondEdge)
    rw [definition53SameParticleSetsUnionIndexEquiv_edgeParticlePair
      source target firstSet secondSet firstIso firstLabels secondIso secondLabels] at gate
    rw [gate]

/-- The original existential interaction event is presentation independent
on every actual input, with the neutral off-component-support extension
justified in both directions by constructed molecule witnesses. -/
theorem exists_edgeInteraction_iso_iff
    (firstEdge : source.first.data.incidence.Edge)
    (secondEdge : source.second.data.incidence.Edge) :
    (∃ context : EdgeContext hd positive Lambda Gamma tau source initial,
      EdgeInteraction context firstEdge secondEdge) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau target initial,
      EdgeInteraction context (firstIso.incidenceIso.edgeEquiv firstEdge)
        (secondIso.incidenceIso.edgeEquiv secondEdge)) := by
  have firstEvents := actualTopologicalMoleculeEvent_physicalIso_iff hd positive Lambda Gamma tau
    firstIso firstLabels initial
  have secondEvents := actualTopologicalMoleculeEvent_physicalIso_iff hd positive Lambda Gamma tau
    secondIso secondLabels initial
  constructor
  · rintro ⟨context, interaction⟩
    obtain ⟨first⟩ := firstEvents.mp ⟨context.firstReduction⟩
    obtain ⟨second⟩ := secondEvents.mp ⟨context.secondReduction⟩
    let mapped : EdgeContext hd positive Lambda Gamma tau target initial := ⟨first, second⟩
    exact ⟨mapped, (not_congr (edgeNoninteraction_iso_iff firstIso firstLabels
      secondIso secondLabels context mapped firstEdge secondEdge)).mp interaction⟩
  · rintro ⟨context, interaction⟩
    obtain ⟨first⟩ := firstEvents.mpr ⟨context.firstReduction⟩
    obtain ⟨second⟩ := secondEvents.mpr ⟨context.secondReduction⟩
    let mapped : EdgeContext hd positive Lambda Gamma tau source initial := ⟨first, second⟩
    exact ⟨mapped, (not_congr (edgeNoninteraction_iso_iff firstIso firstLabels
      secondIso secondLabels mapped context firstEdge secondEdge)).mpr interaction⟩


end Topological

variable {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
  {Lambda Gamma : ℕ} {tau : ℝ≥0} {initial : Definition51FullConfiguration d N}
  {source target : Definition53DisjointMoleculePair N ell}
  (firstIso : MoleculeDataIso source.first.data target.first.data)
  (firstLabels : ∀ line, target.first.particleLabel (firstIso.incidenceIso.lineEquiv line) =
    source.first.particleLabel line)
  (secondIso : MoleculeDataIso source.second.data target.second.data)
  (secondLabels : ∀ line, target.second.particleLabel (secondIso.incidenceIso.lineEquiv line) =
    source.second.particleLabel line)

include firstLabels secondLabels

/-- The stronger-event interface consumes the shared body comparison. -/
theorem edgePrecollisionAt_iso_iff
    (firstContext : EdgeContext hd positive Lambda Gamma tau source initial)
    (secondContext : EdgeContext hd positive Lambda Gamma tau target initial)
    (firstEdge : source.first.data.incidence.Edge)
    (secondEdge : source.second.data.incidence.Edge) (time : ℝ≥0) :
    EdgePrecollisionAt firstContext firstEdge secondEdge time ↔
      EdgePrecollisionAt secondContext (firstIso.incidenceIso.edgeEquiv firstEdge)
        (secondIso.incidenceIso.edgeEquiv secondEdge) time := by
  exact Topological.edgePrecollisionAt_iso_iff firstIso firstLabels secondIso secondLabels
    ⟨firstContext.firstReduction.toTopological, firstContext.secondReduction.toTopological⟩
    ⟨secondContext.firstReduction.toTopological, secondContext.secondReduction.toTopological⟩
    firstEdge secondEdge time

/-- The stronger-event interface consumes the shared body comparison. -/
private theorem edgeNoninteraction_iso_iff
    (firstContext : EdgeContext hd positive Lambda Gamma tau source initial)
    (secondContext : EdgeContext hd positive Lambda Gamma tau target initial)
    (firstEdge : source.first.data.incidence.Edge)
    (secondEdge : source.second.data.incidence.Edge) :
    EdgeNoninteraction firstContext firstEdge secondEdge ↔
      EdgeNoninteraction secondContext (firstIso.incidenceIso.edgeEquiv firstEdge)
        (secondIso.incidenceIso.edgeEquiv secondEdge) := by
  exact Topological.edgeNoninteraction_iso_iff firstIso firstLabels secondIso secondLabels
    ⟨firstContext.firstReduction.toTopological, firstContext.secondReduction.toTopological⟩
    ⟨secondContext.firstReduction.toTopological, secondContext.secondReduction.toTopological⟩
    firstEdge secondEdge

/-- The original existential interaction event is presentation independent
on every actual input, with the neutral off-component-support extension
justified in both directions by constructed molecule witnesses. -/
theorem exists_edgeInteraction_iso_iff
    (firstEdge : source.first.data.incidence.Edge)
    (secondEdge : source.second.data.incidence.Edge) :
    (∃ context : EdgeContext hd positive Lambda Gamma tau source initial,
      EdgeInteraction context firstEdge secondEdge) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau target initial,
      EdgeInteraction context (firstIso.incidenceIso.edgeEquiv firstEdge)
        (secondIso.incidenceIso.edgeEquiv secondEdge)) := by
  have firstEvents := actualMoleculeEvent_iso_iff hd positive Lambda Gamma tau
    firstIso firstLabels initial
  have secondEvents := actualMoleculeEvent_iso_iff hd positive Lambda Gamma tau
    secondIso secondLabels initial
  constructor
  · rintro ⟨context, interaction⟩
    obtain ⟨first⟩ := firstEvents.mp ⟨context.firstReduction⟩
    obtain ⟨second⟩ := secondEvents.mp ⟨context.secondReduction⟩
    let mapped : EdgeContext hd positive Lambda Gamma tau target initial := ⟨first, second⟩
    exact ⟨mapped, (not_congr (edgeNoninteraction_iso_iff firstIso firstLabels
      secondIso secondLabels context mapped firstEdge secondEdge)).mp interaction⟩
  · rintro ⟨context, interaction⟩
    obtain ⟨first⟩ := firstEvents.mpr ⟨context.firstReduction⟩
    obtain ⟨second⟩ := secondEvents.mpr ⟨context.secondReduction⟩
    let mapped : EdgeContext hd positive Lambda Gamma tau source initial := ⟨first, second⟩
    exact ⟨mapped, (not_congr (edgeNoninteraction_iso_iff firstIso firstLabels
      secondIso secondLabels mapped context firstEdge secondEdge)).mpr interaction⟩

end
end Boltzmann.HardSphere.Section5ActualAE
