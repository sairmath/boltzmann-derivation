module

public import Boltzmann.HardSphere.Section5ExactComponentAssembledHistory
public import Boltzmann.HardSphere.Section5ActualFullMoleculeChart
public import Boltzmann.HardSphere.Section5TopologicalAmbientComponentFlow

/-!
# Actual component conditions imply the original ambient BODY event

Genuine component BODY witnesses construct the original ambient associated
history. The actual pair-UNION no-cross conditions identify the selected
full flow with the actual component product. The original particle charts
then give the same closed ambient history. Derived terminal regularity
and existing global-piece transport produce the actual ambient BODY event.
The final equivalence keeps the original exact family and actual events.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

private theorem product_component_read_fin
    {d N ell k : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      (Definition55ExactComponentRealization N ell) ambient)
    (initial : Definition51FullConfiguration d N) (time : ℝ≥0)
    (index : Fin k) (line : (family.componentAtFin index).data.incidence.Line) :
    ambientComposedPartialFlowMap hd positive Lambda Gamma family.particleSubsets time initial
        ((family.componentAtFin index).particleLabel line) =
      moleculePartialTrajectory hd positive Lambda Gamma (family.componentAtFin index) initial time
        (Identity.equivFin line) := by
  rw [ambientComposedPartialFlowMap_apply_mem hd positive Lambda Gamma family.particleSubsets
    time initial index _ ((family.componentAtFin index).particleLabel_mem line)]
  change subsetRawTrajectory hd positive Lambda Gamma (family.componentAtFin index).particleSet
      (definition51RestrictConfiguration _ initial) time
      ((Fintype.equivFin (Definition51SubsetLabel (family.componentAtFin index).particleSet))
        ⟨(family.componentAtFin index).particleLabel line, _⟩) =
    subsetRawTrajectory hd positive Lambda Gamma (family.componentAtFin index).particleSet
      (definition51RestrictConfiguration _ initial) time
      ((family.componentAtFin index).lineToSubsetIndexEquiv (Identity.equivFin line))
  simp only [Definition53OneLayerCMolecule.lineToSubsetIndexEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply, Definition53OneLayerCMolecule.particleLabel]

private theorem product_component_read
    {d N ell k : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      (Definition55ExactComponentRealization N ell) ambient)
    (initial : Definition51FullConfiguration d N) (time : ℝ≥0)
    (index : Definition55ComponentLabel k) :
    ∀ line : (family.component index).data.incidence.Line,
      ambientComposedPartialFlowMap hd positive Lambda Gamma family.particleSubsets time initial
          ((family.component index).particleLabel line) =
        moleculePartialTrajectory hd positive Lambda Gamma (family.component index) initial time
          (Identity.equivFin line) := by
  obtain ⟨native, rfl⟩ := (definition46ParticleLabelEquivFin k).symm.surjective index
  exact product_component_read_fin hd positive Lambda Gamma family initial time native

/-- The actual original component BODY events and pair-UNION no-cross
conditions construct the actual ambient BODY event on one input AE set.
No ambient reduction, regularity, flow agreement or target support is
assumed. The original CLOSED observation interval is unchanged. -/
theorem ae_actualAmbientEvent_of_componentConditions
    {d N ell k : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      (Definition55ExactComponentRealization N ell) ambient) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      componentConditions hd positive Lambda Gamma family tau.1 initial →
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 ambient.1 initial := by
  let restrictions := fun index => Classical.choose (family.realizesComponent index)
  have labels (index : Definition55ComponentLabel k) (line : (family.component index).data.incidence.Line) :
      (family.component index).particleLabel line = ambient.1.particleLabel
        ((restrictions index).lineEquiv.symm line).1 := by
    have named := (Classical.choose_spec (family.realizesComponent index))
      ((restrictions index).lineEquiv.symm line)
    change (family.component index).particleLabel
      ((restrictions index).lineEquiv ((restrictions index).lineEquiv.symm line)) = _ at named
    rwa [Equiv.apply_symm_apply] at named
  filter_upwards [ae_componentWitnesses_assembledAmbientHistory hd positive Lambda Gamma tau family restrictions,
    ae_moleculePartialTrajectory_eq_actualFullFlow hd positive Lambda Gamma ambient,
    ae_actualFullFlow_eq_componentProduct (N := N) hd positive Lambda Gamma,
    ae_allSubset_certificates (N := N) hd positive Lambda Gamma,
    ae_allSubset_noCollisionAt (N := N) hd positive Lambda Gamma tau.1]
    with initial assembled fullChart comparison certificates noTerminal
  intro supported
  let witnesses := fun index => Classical.choice (supported.1 index)
  obtain ⟨gamma, reduction, admissible, named, domain, reads⟩ := assembled witnesses
  let delta := moleculePartialTrajectory hd positive Lambda Gamma ambient.1 initial
  have productEq := comparison ell k (Definition55ExactComponentRealization N ell) ambient family tau.1 supported.2
  have history : TrajectoryPrefixEquivalent (associatedTransportTime ambient.1.data tau.1) gamma delta := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro query bounded
    rw [ambient.1.associatedTransportTime_eq] at bounded
    funext particle
    obtain ⟨line, rfl⟩ := (Identity.equivFin : ambient.1.data.incidence.Line ≃ _).surjective particle
    have covered : ambient.1.particleLabel line ∈
        Finset.univ.biUnion (fun index => (family.component index).particleSet) := by
      rw [family.particleSets_cover]
      exact Finset.mem_univ _
    obtain ⟨index, _, member⟩ := Finset.mem_biUnion.mp covered
    let localLine := (family.component index).lineLabelEquiv.symm ⟨ambient.1.particleLabel line, member⟩
    have localLabel : (family.component index).particleLabel localLine = ambient.1.particleLabel line :=
      congrArg Subtype.val ((family.component index).lineLabelEquiv.apply_symm_apply _)
    have originalLine : ((restrictions index).lineEquiv.symm localLine).1 = line :=
      ambient.1.lineLabelEquiv.injective (Subtype.ext ((labels index localLine).symm.trans localLabel))
    have sourceRead := reads index query bounded localLine
    rw [originalLine] at sourceRead
    have productRead := product_component_read hd positive Lambda Gamma family initial query index localLine
    rw [localLabel, ← productEq query bounded] at productRead
    exact sourceRead.trans (productRead.symm.trans (fullChart query line).symm)
  have noSource : ¬ CollisionAt epsilon gamma (associatedTransportTime ambient.1.data tau.1) := by
    intro collision
    let occurrence : CollisionOccurrenceOn epsilon gamma (associatedTransportTime ambient.1.data tau.1) :=
      ⟨_, ⟨zero_le, le_rfl⟩, collision⟩
    let atom := reduction.events.collisionEquiv.symm occurrence
    have equal : reduction.events.eventTime atom.1 = associatedTransportTime ambient.1.data tau.1 := by
      rw [reduction.events.collision_time]
      exact congrArg CollisionOccurrenceOn.time (reduction.events.collisionEquiv.apply_symm_apply occurrence)
    have before := (definition73AllEdgeClockOrigin_symm_time_mem_localWindows ambient.1.data tau
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) domain atom.1).2.2
    change reduction.absoluteClockAtomTimes atom.1 - reduction.realClockOrigin < _ at before
    rw [AssociatedTopologicalReduction.absoluteClockAtomTimes, add_sub_cancel_right, equal] at before
    exact (lt_irrefl _) before
  obtain ⟨certificate, selected, _regular⟩ := certificates ambient.1.particleSet
  have conjugation : TrajectoryConjugate delta certificate.trajectory ambient.1.lineToSubsetIndexEquiv := by
    rw [selected]
    intro time particle
    rfl
  have targetAdmissible : AdmissibleTrajectory epsilon delta :=
    conjugation.symm.admissibleTrajectory_map certificate.admissible
  have noTarget : ¬ CollisionAt epsilon delta (associatedTransportTime ambient.1.data tau.1) := by
    intro collision
    have nativeCollision := (conjugation.collisionAt_iff epsilon _).mp collision
    rw [selected, ambient.1.associatedTransportTime_eq] at nativeCollision
    exact noTerminal ambient.1.particleSet nativeCollision
  have noOverlap : IsEmpty ambient.1.data.incidence.OverlapAtom := by
    refine ⟨fun atom => ?_⟩
    have impossible := (ambient.1.isCMolecule atom.1).symm.trans atom.2
    cases impossible
  let transported := reduction.transportClosedHistoryOfNoOverlapAtoms history
    (continuousAt_pi.mp (admissible.continuousAt_of_not_collisionAt noSource))
    (continuousAt_pi.mp (targetAdmissible.continuousAt_of_not_collisionAt noTarget))
    noSource noTarget noOverlap
    (conjugation.symm.admissibleTrajectoryOn_map
      (admissibleTrajectoryOn_of_admissibleTrajectory certificate.admissible
        certificate.freeFlightTrajectory (associatedReductionTimeWindow ambient.1.data tau.1)))
  refine ⟨{ reduction := transported, particleLines := ?_ }⟩
  intro edge
  change (transported.segmentPieceEquiv (ambient.1.data.incidence.maximalOvSegmentOf edge)).1.particle = _
  rw [reduction.transportClosedHistoryOfNoOverlapAtoms_particle,
    reduction.segmentPiece_particle_eq_lineParticle]
  exact DFunLike.congr_fun named (ambient.1.data.incidence.lineOfEdge edge)

/-- The actual ambient BODY event is equivalent to the original actual
component conditions, for any exact Definition 5.5 family, almost everywhere
on the ORIGINAL physical input. Pair conditions retain both orientations. -/
theorem ae_actualAmbientEvent_iff_componentConditions
    {d N ell k : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      (Definition55ExactComponentRealization N ell) ambient) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 ambient.1 initial ↔
        componentConditions hd positive Lambda Gamma family tau.1 initial := by
  filter_upwards [ae_componentConditions_of_actualAmbientEvent (N := N) hd positive Lambda Gamma tau,
    ae_actualAmbientEvent_of_componentConditions hd positive Lambda Gamma tau family]
    with initial forward backward
  exact ⟨forward ell k ambient family, backward⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
