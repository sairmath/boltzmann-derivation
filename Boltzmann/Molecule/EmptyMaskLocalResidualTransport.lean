module

public import Boltzmann.Molecule.OriginalLocalLiteralResidualTransport
public import Boltzmann.Molecule.WeightedResidualEventComposition
public import Boltzmann.Molecule.Definition814ConsumedBranchLocalCompression

/-!
# Empty-mask native coordinates for the actual full local residual law

Locked source: Definition 7.3, Proposition 7.5 and Proposition 8.14,
printed pp.64--67 and 72--74. At a C atom no branch is consumed. Its exact
ordered phase-pair/time carrier is therefore the empty-mask complementary
carrier, with false reading the first phase and true the second.


The chart is the existing compressOutput and its inverse is the existing
decodeOutput, for ANY supplied incoming pair. Finite Pi reindexing proves
native volume preservation. Conjugating the existing full local literal
residual theorem then gives its exact arbitrary strict joint-event law on
the mask carrier, without another determinant calculation. Every dimension,
real epsilon and empty incoming stratum remains; only the original radial
flux is used. No global history or hybrid-source law is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.EmptyMaskLocalResidualTransport

open Classical MeasureTheory Set
open MaskedOverlapLocalDisintegration ConsumedBranchLocalCompression
open OriginalLocalLiteralResidualTransport
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The genuine ordered phase-pair/time chart, with no phase removed. -/
def emptyOutputEquiv (d : ℕ) :
    Definition73LocalPhaseTimeOutput d ≃ᵐ CompressedOutput d ∅ where
  toFun := compressOutput ∅
  invFun := decodeOutput ∅ (0, 0)
  left_inv := decodeOutput_compressOutput_empty (0, 0)
  right_inv := compressOutput_decodeOutput ∅ (0, 0)
  measurable_toFun := measurable_compressOutput ∅
  measurable_invFun := measurable_decodeOutput_fixed ∅ (0, 0)

theorem emptyOutputEquiv_apply (output : Definition73LocalPhaseTimeOutput d) :
    emptyOutputEquiv d output = compressOutput ∅ output := rfl

/-- No incoming phase is used when the selected mask is empty. -/
theorem emptyOutputEquiv_symm_eq_decode (incoming : PhasePoint d × PhasePoint d) :
    ⇑(emptyOutputEquiv d).symm = decodeOutput ∅ incoming := by
  funext output
  apply (emptyOutputEquiv d).injective
  change emptyOutputEquiv d ((emptyOutputEquiv d).symm output) =
    compressOutput ∅ (decodeOutput ∅ incoming output)
  rw [(emptyOutputEquiv d).apply_symm_apply, compressOutput_decodeOutput]

/-- Exact scalar-one native volume, including the actual false/true order
and the same signed real time. No cardinality or volume premise is supplied. -/
theorem measurePreserving_emptyOutputEquiv (d : ℕ) :
    MeasurePreserving (emptyOutputEquiv d)
      (volume : Measure (Definition73LocalPhaseTimeOutput d)) volume := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (RemainingPhases d ∅)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let index : Remaining (∅ : Finset Bool) ≃ Fin 2 :=
    { toFun := fun branch => finTwoEquiv.symm branch.val
      invFun := fun i => ⟨finTwoEquiv i, Finset.notMem_empty _⟩
      left_inv := fun branch => Subtype.ext (finTwoEquiv.apply_symm_apply branch.val)
      right_inv := fun i => finTwoEquiv.symm_apply_apply i }
  let phaseChart : RemainingPhases d ∅ ≃ᵐ (PhasePoint d × PhasePoint d) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => PhasePoint d) index).trans
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => PhasePoint d))
  have phaseVolume : MeasurePreserving phaseChart volume volume :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => PhasePoint d)).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin 2 => PhasePoint d) index)
  have inverse : ⇑(emptyOutputEquiv d).symm =
      fun output : CompressedOutput d ∅ => (phaseChart output.1, output.2) := by
    funext output
    apply Prod.ext _ rfl
    apply Prod.ext
    · exact decodeOutput_remaining ∅ (0, 0) output ⟨false, Finset.notMem_empty _⟩
    · exact decodeOutput_remaining ∅ (0, 0) output ⟨true, Finset.notMem_empty _⟩
  have inverseVolume : MeasurePreserving (emptyOutputEquiv d).symm
      (volume : Measure (CompressedOutput d ∅)) volume := by
    rw [inverse]
    exact phaseVolume.prod (MeasurePreserving.id (volume : Measure ℝ))
  exact inverseVolume.symm (emptyOutputEquiv d).symm

/-- Literal full local residuals, expressed in the SAME empty-mask Bool
coordinates by the actual decoder and compressor. C is a direct instance. -/
def literalResidualCoordinates (kind : AtomKind) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) (output : CompressedOutput d ∅) :
    CompressedOutput d ∅ :=
  compressOutput ∅
    (definition73PrintedRadiusResidualMeasurableEquiv epsilon
      (definition73PrintedPhaseRadiusCoordinates kind epsilon incoming
        (decodeOutput ∅ incoming output)))

private theorem map_emptyOutputEquiv_symm_radialFlux (incoming : PhasePoint d × PhasePoint d)
    (event : Set (CompressedOutput d ∅)) :
    Measure.map (emptyOutputEquiv d).symm
      (((volume : Measure (CompressedOutput d ∅)).restrict event).withDensity
        (fun output => definition73RadialFlux (incoming.1.1 - incoming.2.1)
          (incoming.1.2 - incoming.2.2) output.2)) =
      ((volume : Measure (Definition73LocalPhaseTimeOutput d)).restrict
        ((emptyOutputEquiv d).symm '' event)).withDensity
          (fun output => definition73RadialFlux (incoming.1.1 - incoming.2.1)
            (incoming.1.2 - incoming.2.2) output.2) := by
  let weight : CompressedOutput d ∅ → ℝ≥0∞ := fun output =>
    definition73RadialFlux (incoming.1.1 - incoming.2.1)
      (incoming.1.2 - incoming.2.2) output.2
  have hweight : Measurable weight := by
    dsimp [weight, definition73RadialFlux]
    fun_prop
  exact WeightedResidualEventComposition.map_equiv_restrict_withDensity
    (volume : Measure (CompressedOutput d ∅))
    (volume : Measure (Definition73LocalPhaseTimeOutput d)) (emptyOutputEquiv d).symm
    ((measurePreserving_emptyOutputEquiv d).symm (emptyOutputEquiv d))
    event weight hweight

/-- The existing full local law on arbitrary measurable strict joint events,
now on the exact empty-mask carrier. In particular this is the C-atom local
law needed by a mixed consumed-O/complementary-C schedule. -/
theorem map_literalResidualCoordinates_radialFlux_event
    (kind : AtomKind) (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d)
    {event : Set (CompressedOutput d ∅)} (measurable : MeasurableSet event)
    (strict : event ⊆ Prod.snd ⁻¹' definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)) :
    Measure.map (literalResidualCoordinates kind epsilon incoming)
      (((volume : Measure (CompressedOutput d ∅)).restrict event).withDensity
        (fun output => definition73RadialFlux (incoming.1.1 - incoming.2.1)
          (incoming.1.2 - incoming.2.2) output.2)) =
      (volume : Measure (CompressedOutput d ∅)).restrict
        (literalResidualCoordinates kind epsilon incoming '' event) := by
  let e := emptyOutputEquiv d
  let original := fun output : Definition73LocalPhaseTimeOutput d =>
    definition73PrintedRadiusResidualMeasurableEquiv epsilon
      (definition73PrintedPhaseRadiusCoordinates kind epsilon incoming output)
  let source := ((volume : Measure (CompressedOutput d ∅)).restrict event).withDensity
    (fun output => definition73RadialFlux (incoming.1.1 - incoming.2.1)
      (incoming.1.2 - incoming.2.2) output.2)
  have originalMeasurable : Measurable original :=
    Measurable.comp
      (g := definition73PrintedRadiusResidualMeasurableEquiv (d := d) epsilon)
      (f := definition73PrintedPhaseRadiusCoordinates kind epsilon incoming)
      (definition73PrintedRadiusResidualMeasurableEquiv epsilon).measurable
      (Measurable.comp
        (g := fun input : (PhasePoint d × PhasePoint d) × Definition73LocalPhaseTimeOutput d =>
          definition73PrintedPhaseRadiusCoordinates kind epsilon input.1 input.2)
        (f := fun output : Definition73LocalPhaseTimeOutput d => (incoming, output))
        (measurable_definition73PrintedPhaseRadiusCoordinates kind epsilon)
        (measurable_const.prodMk measurable_id))
  have conjugate : e ∘ original ∘ e.symm =
      literalResidualCoordinates kind epsilon incoming := by
    funext output
    change compressOutput ∅ (original ((emptyOutputEquiv d).symm output)) = _
    rw [emptyOutputEquiv_symm_eq_decode incoming]
    rfl
  have originalEventMeasurable : MeasurableSet (e.symm '' event) :=
    e.symm.measurableSet_image.mpr measurable
  have originalStrict : e.symm '' event ⊆ Prod.snd ⁻¹' definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) := by
    rintro output ⟨compressed, member, rfl⟩
    exact strict member
  have finalRestriction : Measure.map e
      ((volume : Measure (Definition73LocalPhaseTimeOutput d)).restrict
        (original '' (e.symm '' event))) =
      volume.restrict (e '' (original '' (e.symm '' event))) := by
    have law := e.restrict_map (volume : Measure (Definition73LocalPhaseTimeOutput d))
      (e '' (original '' (e.symm '' event)))
    rw [e.injective.preimage_image, (measurePreserving_emptyOutputEquiv d).map_eq] at law
    exact law.symm
  calc
    _ = Measure.map e (Measure.map original (Measure.map e.symm source)) := by
      rw [Measure.map_map originalMeasurable e.symm.measurable,
        Measure.map_map e.measurable (originalMeasurable.comp e.symm.measurable), conjugate]
    _ = Measure.map e
        (Measure.map original ((volume.restrict (e.symm '' event)).withDensity
          (fun output => definition73RadialFlux (incoming.1.1 - incoming.2.1)
            (incoming.1.2 - incoming.2.2) output.2))) := by
      rw [map_emptyOutputEquiv_symm_radialFlux incoming event]
    _ = Measure.map e (volume.restrict (original '' (e.symm '' event))) := by
      rw [map_literalResidual_radialFlux_volume kind epsilon incoming
        originalEventMeasurable originalStrict]
    _ = volume.restrict (e '' (original '' (e.symm '' event))) := finalRestriction
    _ = _ := by
      rw [Set.image_image, Set.image_image]
      change volume.restrict ((e ∘ original ∘ e.symm) '' event) = _
      rw [conjugate]

end

end Boltzmann.Molecule.EmptyMaskLocalResidualTransport
