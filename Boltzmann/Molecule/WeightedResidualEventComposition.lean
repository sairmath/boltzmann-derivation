module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Compose exact event transports without losing radial factors

The local substitutions in the proofs of Proposition 7.5 and Proposition
8.14 are composed on successive actual image events. This elementary
measure identity retains the second density pulled back through the first
map, including zero and infinite values. No division or independence is
used. Causal invariance is what later identifies the pulled-back earlier
radial factors with their original values; it is NOT assumed here.

The two displayed local transport laws remain explicit inputs to this
composition lemma, not unproved actual source laws or a paper endpoint.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.WeightedResidualEventComposition

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Multiplying by a target weight before transport means exactly pulling
it back through the same map, without injectivity or finiteness assumptions. -/
theorem map_withDensity_mul_pullback (μ : Measure X) (f : X → Y)
    (density : X → ℝ≥0∞) (weight : Y → ℝ≥0∞)
    (hf : Measurable f) (hdensity : Measurable density) (hweight : Measurable weight) :
    Measure.map f (μ.withDensity (fun x => density x * weight (f x))) =
      (Measure.map f (μ.withDensity density)).withDensity weight := by
  apply Measure.ext_of_lintegral
  intro Q hQ
  have sourceWeight : Measurable (fun x => density x * weight (f x)) :=
    hdensity.mul (hweight.comp hf)
  have testSource : Measurable (fun x => Q (f x)) := hQ.comp hf
  have targetTest : Measurable (fun y => weight y * Q y) := hweight.mul hQ
  have pulledTest : Measurable (fun x => weight (f x) * Q (f x)) := targetTest.comp hf
  rw [lintegral_map hQ hf,
    lintegral_withDensity_eq_lintegral_mul μ sourceWeight testSource,
    lintegral_withDensity_eq_lintegral_mul _ hweight hQ]
  simp only [Pi.mul_apply]
  rw [lintegral_map targetTest hf,
    lintegral_withDensity_eq_lintegral_mul μ hdensity pulledTest]
  apply lintegral_congr
  intro x
  exact mul_assoc _ _ _

/-- A native measure-preserving coordinate chart transports an arbitrary
event and its whole weight, with the same inverse chart in the density. -/
theorem map_equiv_restrict_withDensity (μ : Measure X) (ν : Measure Y)
    (e : X ≃ᵐ Y) (preserving : MeasurePreserving e μ ν)
    (event : Set X) (weight : X → ℝ≥0∞) (hweight : Measurable weight) :
    Measure.map e ((μ.restrict event).withDensity weight) =
      (ν.restrict (e '' event)).withDensity (fun y => weight (e.symm y)) := by
  have base : Measure.map e (μ.restrict event) = ν.restrict (e '' event) := by
    have law := e.restrict_map μ (e '' event)
    rw [e.injective.preimage_image, preserving.map_eq] at law
    exact law.symm
  apply Measure.ext_of_lintegral
  intro Q hQ
  have sourceTest : Measurable (fun x => Q (e x)) := hQ.comp e.measurable
  have targetWeight : Measurable (fun y => weight (e.symm y)) :=
    hweight.comp e.symm.measurable
  have targetTest : Measurable (fun y => weight (e.symm y) * Q y) := targetWeight.mul hQ
  rw [lintegral_map hQ e.measurable,
    lintegral_withDensity_eq_lintegral_mul (μ.restrict event) hweight sourceTest,
    lintegral_withDensity_eq_lintegral_mul (ν.restrict (e '' event)) targetWeight hQ,
    ← base]
  simp only [Pi.mul_apply]
  rw [lintegral_map targetTest e.measurable]
  apply lintegral_congr
  intro x
  simp only [MeasurableEquiv.symm_apply_apply]

/-- Two exact local image-event laws compose with the second Jacobian
evaluated at the transformed point. The image and all density factors are
literal, with no rectangular enlargement or independent-prefix premise. -/
theorem map_comp_restrict_density (μ : Measure X) (ν : Measure Y) (ρ : Measure Z)
    (f : X → Y) (g : Y → Z) (event : Set X)
    (firstDensity : X → ℝ≥0∞) (secondDensity : Y → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g)
    (hfirst : Measurable firstDensity) (hsecond : Measurable secondDensity)
    (firstLaw : Measure.map f ((μ.restrict event).withDensity firstDensity) =
      ν.restrict (f '' event))
    (secondLaw : Measure.map g ((ν.restrict (f '' event)).withDensity secondDensity) =
      ρ.restrict (g '' (f '' event))) :
    Measure.map (g ∘ f)
        ((μ.restrict event).withDensity (fun x => firstDensity x * secondDensity (f x))) =
      ρ.restrict ((g ∘ f) '' event) := by
  rw [← Measure.map_map hg hf,
    map_withDensity_mul_pullback (μ.restrict event) f firstDensity secondDensity
      hf hfirst hsecond,
    firstLaw, secondLaw, Set.image_image]
  rfl

end

end Boltzmann.Molecule.WeightedResidualEventComposition
