module

public import Boltzmann.HardSphere.Section5ActualSubsetCollision
public import Boltzmann.HardSphere.Section5TopologicalComponentEvent
public import Boltzmann.HardSphere.Section5ActualComponentFlow

/-!
# An actual ambient body event gives the original pair-union no-cross event

Exact component realizations identify membership by the original ambient
component of each physical line. The actual body collision correspondence
therefore isolates each pair union inside the actual ambient subsystem.
Existing actual subset comparison and collision lifting read the SAME
physical collision back in the ambient trajectory, where distinct original
components cannot collide. The closed endpoint is included by the existing
fixed-time nullity result. No no-cross or component-event premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Exact physical component realization identifies subset membership with
the original ambient line component, for every chosen component family. -/
theorem particleLabel_mem_exactComponent_iff
    {N ell k : ℕ} {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      (Definition55ExactComponentRealization N ell) ambient)
    (index : Definition55ComponentLabel k) (line : ambient.1.data.incidence.Line) :
    ambient.1.particleLabel line ∈ (family.component index).particleSet ↔
      ambient.1.data.incidence.moleculeComponentOfLine ambient.1.wellFormed.lineEndWellFormed line =
        family.componentEquiv index := by
  obtain ⟨restriction, particles⟩ := family.particleSet_pinned index
  rw [particles]
  constructor
  · intro member
    obtain ⟨localLine, _, named⟩ := Finset.mem_image.mp member
    have sameLine : (restriction.lineEquiv.symm localLine).1 = line :=
      ambient.1.lineLabelEquiv.injective (Subtype.ext named)
    have member := restriction.sourceComponentOf_targetLine_mem localLine
    rw [sameLine] at member
    exact Finset.mem_singleton.mp member
  · intro sameComponent
    let retained : ComponentRestrictionLine ambient.1.data ambient.1.wellFormed.lineEndWellFormed
        {family.componentEquiv index} :=
      ⟨line, (ambient.1.data.mem_linesInMoleculeComponents_iff _ _ _).mpr
        (Finset.mem_singleton.mpr sameComponent)⟩
    refine Finset.mem_image.mpr ⟨restriction.lineEquiv retained, Finset.mem_univ _, ?_⟩
    rw [Equiv.symm_apply_apply]

/-- One original input conull set gives pair-UNION no-cross on the CLOSED
interval for all exact ambient component families. Both pair orientations
are proved from the same body witness, not supplied as additional data. -/
theorem ae_actualTopologicalMoleculeEvent_componentPairNoCross
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell k : ℕ) (ambient : Definition55FullOneLayerCMolecule N ell)
        (family : Definition55IndexedComponentFamily (k := k)
          (Definition55ExactComponentRealization N ell) ambient),
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau ambient.1 initial →
        componentPairNoCross hd positive Lambda Gamma family tau initial := by
  filter_upwards [ae_nestedSubset_collision_lifts_of_isolated (N := N)
    hd positive Lambda Gamma tau] with initial lifts
  intro ell k ambient family event
  obtain ⟨witness⟩ := event
  let source := subsetRawTrajectory hd positive Lambda Gamma ambient.1.particleSet
    (definition51RestrictConfiguration ambient.1.particleSet initial)
  have paths : TrajectoryConjugate
      (moleculePartialTrajectory hd positive Lambda Gamma ambient.1 initial)
      source ambient.1.lineToSubsetIndexEquiv := by
    intro time particle
    rfl
  let sourceLine : Fin (Fintype.card (Definition51SubsetLabel ambient.1.particleSet)) →
      ambient.1.data.incidence.Line := fun particle =>
    Identity.equivFin.symm (ambient.1.lineToSubsetIndexEquiv.symm particle)
  have sourceLabel (particle : Fin (Fintype.card (Definition51SubsetLabel ambient.1.particleSet))) :
      ambient.1.particleLabel (sourceLine particle) =
        ((Fintype.equivFin (Definition51SubsetLabel ambient.1.particleSet)).symm particle).1 := by
    simp only [sourceLine, Definition53OneLayerCMolecule.particleLabel,
      Definition53OneLayerCMolecule.lineToSubsetIndexEquiv, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  have componentMember (index : Definition55ComponentLabel k)
      (particle : Fin (Fintype.card (Definition51SubsetLabel ambient.1.particleSet))) :
      ((Fintype.equivFin (Definition51SubsetLabel ambient.1.particleSet)).symm particle).1 ∈
          (family.component index).particleSet ↔
        ambient.1.data.incidence.moleculeComponentOfLine ambient.1.wellFormed.lineEndWellFormed
          (sourceLine particle) = family.componentEquiv index := by
    rw [← sourceLabel]
    exact particleLabel_mem_exactComponent_iff family index _
  have sameComponent {time : ℝ≥0} (bounded : time ≤ tau)
      {first second : Fin (Fintype.card (Definition51SubsetLabel ambient.1.particleSet))}
      {normal : Velocity d} (collision : CollisionAtPair epsilon source time first second normal) :
      ambient.1.data.incidence.moleculeComponentOfLine ambient.1.wellFormed.lineEndWellFormed (sourceLine first) =
        ambient.1.data.incidence.moleculeComponentOfLine ambient.1.wellFormed.lineEndWellFormed (sourceLine second) := by
    apply collision_same_original_component witness bounded
    apply (paths.collisionAtPair_iff epsilon time _ _ normal).mpr
    simpa only [Equiv.apply_symm_apply] using collision
  intro first second different
  let pair := family.pair first second different
  have included : pair.unionParticleSet ⊆ ambient.1.particleSet := by
    intro label _
    rw [ambient.2]
    exact Finset.mem_univ _
  let embed := subsetInclusionEmbedding included
  have embedLabel (particle : Fin (Fintype.card (Definition51SubsetLabel pair.unionParticleSet))) :
      ((Fintype.equivFin (Definition51SubsetLabel ambient.1.particleSet)).symm (embed particle)).1 =
        ((Fintype.equivFin (Definition51SubsetLabel pair.unionParticleSet)).symm particle).1 := by
    simp only [embed, subsetInclusionEmbedding, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply]
  have rangeLabel (particle : Fin (Fintype.card (Definition51SubsetLabel ambient.1.particleSet)))
      (member : ((Fintype.equivFin (Definition51SubsetLabel ambient.1.particleSet)).symm particle).1 ∈
        pair.unionParticleSet) : particle ∈ Set.range embed := by
    refine ⟨(Fintype.equivFin (Definition51SubsetLabel pair.unionParticleSet))
      ⟨((Fintype.equivFin (Definition51SubsetLabel ambient.1.particleSet)).symm particle).1, member⟩, ?_⟩
    apply (Fintype.equivFin (Definition51SubsetLabel ambient.1.particleSet)).symm.injective
    apply Subtype.ext
    rw [embedLabel, Equiv.symm_apply_apply]
  have isolated : ∀ time ∈ Set.Icc 0 tau,
      ∀ (particle : Fin (Fintype.card (Definition51SubsetLabel pair.unionParticleSet)))
        (other : Fin (Fintype.card (Definition51SubsetLabel ambient.1.particleSet))) (normal : Velocity d),
        CollisionAtPair epsilon source time (embed particle) other normal → other ∈ Set.range embed := by
    intro time inWindow particle other normal collision
    have same := sameComponent inWindow.2 collision
    have member := ((Fintype.equivFin (Definition51SubsetLabel pair.unionParticleSet)).symm particle).2
    change _ ∈ (family.component first).particleSet ∪ (family.component second).particleSet at member
    rw [← embedLabel] at member
    apply rangeLabel
    rcases Finset.mem_union.mp member with left | right
    · exact Finset.mem_union_left _ ((componentMember first other).mpr
        (same.symm.trans ((componentMember first (embed particle)).mp left)))
    · exact Finset.mem_union_right _ ((componentMember second other).mpr
        (same.symm.trans ((componentMember second (embed particle)).mp right)))
  have liftPair := lifts pair.unionParticleSet ambient.1.particleSet included isolated
  intro time inWindow left right collision
  obtain ⟨normal, localCollision⟩ := (particlePairCollisionAt_distinctParticlePair_iff _).mp collision
  obtain ⟨ambientNormal, ambientCollision⟩ := liftPair time inWindow.2 _ _ normal localCollision
  have same := sameComponent inWindow.2 ambientCollision
  have leftMember : ((Fintype.equivFin (Definition51SubsetLabel ambient.1.particleSet)).symm
      (embed (pair.unionLabelEquivFin (pair.firstLabelInUnion left)))).1 ∈ (family.component first).particleSet := by
    rw [embedLabel]
    change ((Fintype.equivFin (Definition51SubsetLabel pair.unionParticleSet)).symm
      ((Fintype.equivFin (Definition51SubsetLabel pair.unionParticleSet)) (pair.firstLabelInUnion left))).1 ∈ _
    rw [Equiv.symm_apply_apply]
    exact left.2
  have rightMember : ((Fintype.equivFin (Definition51SubsetLabel ambient.1.particleSet)).symm
      (embed (pair.unionLabelEquivFin (pair.secondLabelInUnion right)))).1 ∈ (family.component second).particleSet := by
    rw [embedLabel]
    change ((Fintype.equivFin (Definition51SubsetLabel pair.unionParticleSet)).symm
      ((Fintype.equivFin (Definition51SubsetLabel pair.unionParticleSet)) (pair.secondLabelInUnion right))).1 ∈ _
    rw [Equiv.symm_apply_apply]
    exact right.2
  exact different (family.componentEquiv.injective
    (((componentMember first _).mp leftMember).symm.trans
      (same.trans ((componentMember second _).mp rightMember))))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
