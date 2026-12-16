module

public import Boltzmann.HardSphere.Section5ActualComponentFlow
public import Boltzmann.Molecule.AssociatedReductionPhysicalNullImage
public import Boltzmann.Molecule.FiniteCollisionReachabilityPartition

/-!
# Actual component products have null images on their body support

The original component family partitions every physical particle. Genuine
body reductions supply local finite collision paths, which the existing
partition theorem combines in the original absolute clock. The resulting
null-image law holds on ALL supported inputs, including simultaneous clocks
in different components. It uses no later estimate or total realization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {N ell k : ℕ} {IsComponent : Definition55ComponentRealizationPredicate N ell}
  {ambient : Definition55FullOneLayerCMolecule N ell}
  (family : Definition55IndexedComponentFamily (k := k) IsComponent ambient)

private def ambientLineLabels : ambient.1.data.incidence.Line ≃ Definition46ParticleLabel N :=
  Equiv.ofBijective (fun line => (ambient.1.lineLabelEquiv line).1) ⟨by
    intro first second same
    exact ambient.1.lineLabelEquiv.injective (Subtype.ext same), by
    intro label
    have member : label ∈ ambient.1.particleSet := by
      rw [ambient.2]
      exact Finset.mem_univ _
    exact ⟨ambient.1.lineLabelEquiv.symm ⟨label, member⟩,
      congrArg Subtype.val (ambient.1.lineLabelEquiv.apply_symm_apply _)⟩⟩

private def componentLineLabels :
    (Σ index : Fin k, (family.componentAtFin index).data.incidence.Line) ≃ Definition46ParticleLabel N :=
  Equiv.ofBijective (fun point => ((family.componentAtFin point.1).lineLabelEquiv point.2).1) ⟨by
    rintro ⟨first, firstLine⟩ ⟨second, secondLine⟩ same
    dsimp only at same
    have owners : first = second := family.particleSubsets.index_unique
      ((family.componentAtFin first).lineLabelEquiv firstLine).2
      (by rw [same]; exact ((family.componentAtFin second).lineLabelEquiv secondLine).2)
    subst second
    have lines := (family.componentAtFin first).lineLabelEquiv.injective (Subtype.ext same)
    cases lines
    rfl, by
    intro label
    have covered : label ∈ Finset.univ.biUnion family.particleSubsets.subset := by
      rw [family.particleSubsets_cover]
      exact Finset.mem_univ _
    obtain ⟨index, _, member⟩ := Finset.mem_biUnion.mp covered
    exact ⟨⟨index, (family.componentAtFin index).lineLabelEquiv.symm ⟨label, member⟩⟩,
      congrArg Subtype.val ((family.componentAtFin index).lineLabelEquiv.apply_symm_apply _)⟩⟩

private def componentLinePartition :
    (Σ index : Fin k, (family.componentAtFin index).data.incidence.Line) ≃ ambient.1.data.incidence.Line :=
  (componentLineLabels family).trans (ambientLineLabels (ambient := ambient)).symm

private def componentClockChart (d : ℕ) (clock : ℝ) :
    Definition51FullConfiguration d N ≃ᵐ Definition73LinePhaseConfiguration d ambient.1.data.incidence :=
  MeasurableEquiv.arrowCongr' (ambientLineLabels (ambient := ambient)).symm
    (Kinetic.freeTransportMeasurableEquiv (-clock))

private theorem componentClockChart_preserving (d : ℕ) (clock : ℝ) :
    MeasurePreserving (componentClockChart (ambient := ambient) d clock) volume volume := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have phase : MeasurePreserving (Kinetic.freeTransportMeasurableEquiv (d := d) (-clock)) := by
    change MeasurePreserving (Kinetic.freeTransport (-clock)) volume volume
    exact Kinetic.measurePreserving_freeTransport (-clock)
  exact volume_preserving_arrowCongr' (ambientLineLabels (ambient := ambient)).symm
    (Kinetic.freeTransportMeasurableEquiv (d := d) (-clock)) phase

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)

private theorem componentProduct_read (initial : Definition51FullConfiguration d N)
    (query : ℝ≥0) (index : Fin k) (line : (family.componentAtFin index).data.incidence.Line) :
    ambientComposedPartialFlowMap hd positive Lambda Gamma family.particleSubsets query initial
      ((family.componentAtFin index).lineLabelEquiv line).1 =
    moleculePartialTrajectory hd positive Lambda Gamma (family.componentAtFin index) initial query
      (Identity.equivFin line) := by
  rw [ambientComposedPartialFlowMap_apply_mem hd positive Lambda Gamma family.particleSubsets query initial
    index _ ((family.componentAtFin index).lineLabelEquiv line).2]
  change _ = subsetRawTrajectory hd positive Lambda Gamma (family.componentAtFin index).particleSet
    (definition51RestrictConfiguration _ initial) query
      ((family.componentAtFin index).lineToSubsetIndexEquiv (Identity.equivFin line))
  simp only [Definition53OneLayerCMolecule.lineToSubsetIndexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private theorem componentProduct_reachable (tau query : ℝ≥0) (bounded : query ≤ tau)
    (initial : Definition51FullConfiguration d N)
    (supported : ∀ index : Definition55ComponentLabel k,
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau (family.component index) initial) :
    Relation.ReflTransGen (Definition73ActualCollisionStep epsilon)
      (componentClockChart (ambient := ambient) d (((ell : ℝ) - 1) * (tau : ℝ)) initial)
      (componentClockChart (ambient := ambient) d ((query : ℝ) + ((ell : ℝ) - 1) * (tau : ℝ))
        (ambientComposedPartialFlowMap hd positive Lambda Gamma family.particleSubsets query initial)) := by
  let product := ambientComposedPartialFlowMap hd positive Lambda Gamma family.particleSubsets
  have initialized : product 0 initial = initial := ambientComposedPartialFlowMap_zero _ _ _ _ _ _
  rw [show componentClockChart (ambient := ambient) d (((ell : ℝ) - 1) * (tau : ℝ)) initial =
    componentClockChart (ambient := ambient) d (((ell : ℝ) - 1) * (tau : ℝ)) (product 0 initial)
      from congrArg _ initialized.symm]
  apply definition73ActualCollision_reflTransGen_of_partition
    (fun index => (family.componentAtFin index).data.incidence) (componentLinePartition family)
  intro index
  let witness := Classical.choice (supported ((definition46ParticleLabelEquivFin k).symm index))
  have inWindow : query ∈ associatedReductionTimeWindow (family.componentAtFin index).data tau := by
    simpa only [associatedReductionTimeWindow, Definition53OneLayerCMolecule.associatedTransportTime_eq]
      using (show query ∈ Set.Icc 0 tau from ⟨zero_le, bounded⟩)
  have path := witness.reduction.absoluteClock_physicalQuery_finiteCollisionReachability query inWindow
  rw [witness.reduction.absoluteBottom_eq_physicalLineClock] at path
  have origin : witness.reduction.realClockOrigin = ((ell : ℝ) - 1) * (tau : ℝ) := by
    change ((((family.componentAtFin index).data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ)) = _
    rw [(family.componentAtFin index).lowestLayer_eq]
  have labels (line : (family.componentAtFin index).data.incidence.Line) :
      witness.reduction.lineParticleEquiv line = Identity.equivFin line :=
    DFunLike.congr_fun witness.lineParticleEquiv_eq line
  have firstRead : definition73PhysicalLineClockMeasurableEquiv witness.reduction.lineParticleEquiv
      witness.reduction.realClockOrigin
      (moleculePartialTrajectory hd positive Lambda Gamma (family.componentAtFin index) initial 0) =
      (fun line => Kinetic.freeTransport (-(((ell : ℝ) - 1) * (tau : ℝ)))
        (moleculePartialTrajectory hd positive Lambda Gamma (family.componentAtFin index) initial 0
          (Identity.equivFin line))) := by
    funext line
    rw [definition73PhysicalLineClockMeasurableEquiv_apply, origin, labels]
  simp only [Definition55IndexedComponentFamily.componentAtFin] at firstRead
  rw [firstRead] at path
  have chartRead (clock : ℝ) (time : ℝ≥0) (line : (family.componentAtFin index).data.incidence.Line) :
      componentClockChart (ambient := ambient) d clock (product time initial)
        (componentLinePartition family ⟨index, line⟩) =
      Kinetic.freeTransport (-clock)
        (moleculePartialTrajectory hd positive Lambda Gamma (family.componentAtFin index) initial time
          (Identity.equivFin line)) := by
    change Kinetic.freeTransport (-clock) ((product time initial)
      ((ambientLineLabels (ambient := ambient))
        ((ambientLineLabels (ambient := ambient)).symm (componentLineLabels family ⟨index, line⟩)))) = _
    rw [Equiv.apply_symm_apply]
    exact congrArg (Kinetic.freeTransport (-clock))
      (componentProduct_read family hd positive Lambda Gamma initial time index line)
  have inputRead := funext (chartRead (((ell : ℝ) - 1) * (tau : ℝ)) 0)
  have outputRead := funext (chartRead ((query : ℝ) + ((ell : ℝ) - 1) * (tau : ℝ)) query)
  change Relation.ReflTransGen (Definition73ActualCollisionStep epsilon)
    (fun line => componentClockChart (ambient := ambient) d (((ell : ℝ) - 1) * (tau : ℝ))
      (product 0 initial) (componentLinePartition family ⟨index, line⟩))
    (fun line => componentClockChart (ambient := ambient) d ((query : ℝ) + ((ell : ℝ) - 1) * (tau : ℝ))
      (product query initial) (componentLinePartition family ⟨index, line⟩))
  rw [inputRead, outputRead]
  simpa only [origin, labels, Definition55IndexedComponentFamily.componentAtFin] using path

/-- The SAME actual component product maps arbitrary outer-null inputs
to a null image on its entire genuine body support. No genericity or
noninteraction restriction is imposed on the individual supported input. -/
theorem volume_componentProduct_supported_image_eq_zero
    (tau query : ℝ≥0) (bounded : query ≤ tau)
    (bad : Set (Definition51FullConfiguration d N)) (badNull : volume bad = 0) :
    volume ((ambientComposedPartialFlowMap hd positive Lambda Gamma family.particleSubsets query) ''
      (bad ∩ {initial | ∀ index : Definition55ComponentLabel k,
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau (family.component index) initial})) = 0 := by
  let origin : ℝ := ((ell : ℝ) - 1) * (tau : ℝ)
  let inputChart := componentClockChart (ambient := ambient) d origin
  let outputChart := componentClockChart (ambient := ambient) d ((query : ℝ) + origin)
  have inputNull : volume (inputChart '' bad) = 0 := by
    rw [inputChart.image_eq_preimage_symm]
    exact ((componentClockChart_preserving (ambient := ambient) d origin).symm inputChart).quasiMeasurePreserving.preimage_null badNull
  let reached := {output : Definition73LinePhaseConfiguration d ambient.1.data.incidence |
    ∃ initial ∈ inputChart '' bad, Relation.ReflTransGen (Definition73ActualCollisionStep epsilon) initial output}
  have reachedNull : volume reached = 0 :=
    volume_definition73ActualCollision_reflTransGen_image_eq_zero (by omega : 0 < d) positive _ inputNull
  have outputNull : volume (outputChart ⁻¹' reached) = 0 :=
    (componentClockChart_preserving (ambient := ambient) d ((query : ℝ) + origin)).quasiMeasurePreserving.preimage_null reachedNull
  apply measure_mono_null ?_ outputNull
  rintro output ⟨initial, ⟨badInitial, supported⟩, rfl⟩
  exact ⟨inputChart initial, ⟨initial, badInitial, rfl⟩,
    componentProduct_reachable family hd positive Lambda Gamma tau query bounded initial supported⟩

end
end Boltzmann.HardSphere.Section5ActualAE
