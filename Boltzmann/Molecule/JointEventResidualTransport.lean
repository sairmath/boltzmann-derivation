module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Exact joint-event transport from the actual fiber laws

The finite coordinate substitutions in Proposition 7.5 and Proposition 8.14
retain all other coordinates as parameters. Their strict residual images
depend on those parameters and on the genuine joint event. This Tonelli
lemma assembles the proved local laws without replacing their images by a
constant fiber measure or a rectangular event.

The proof follows the existing private Tonelli argument in
`NativeTerminalPositionJointExactDensity`. It needs neither injectivity nor
finiteness of the weight. Image measurability is explicit in the assembly
theorem; the companion theorem derives it from measurable injectivity on
the event in the standard Borel setting. The outer measure is arbitrary.
No actual global complementary-history law is asserted here.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.JointEventResidualTransport

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Keeping the parameter itself makes the image section the exact local
image. Thus arbitrary weighted section laws assemble on the SAME joint
event, including empty sections and infinite nonnegative weights. -/
theorem map_joint_restrict_withDensity_of_section
    {P V X : Type*} [MeasurableSpace P] [MeasurableSpace V] [MeasurableSpace X]
    (mu : Measure P) (nu : Measure V) (rho : Measure X) [SFinite nu] [SFinite rho]
    (phi : P → V → X) (event : Set (P × V)) (weight : P × V → ℝ≥0∞)
    (hPhi : Measurable (fun q : P × V => phi q.1 q.2))
    (hEvent : MeasurableSet event) (hWeight : Measurable weight)
    (hImage : MeasurableSet ((fun q : P × V => (q.1, phi q.1 q.2)) '' event))
    (sectionLaw : ∀ p : P,
      Measure.map (phi p)
          ((nu.restrict {v : V | (p, v) ∈ event}).withDensity (fun v => weight (p, v))) =
        rho.restrict (phi p '' {v : V | (p, v) ∈ event})) :
    Measure.map (fun q : P × V => (q.1, phi q.1 q.2))
        (((mu.prod nu).restrict event).withDensity weight) =
      (mu.prod rho).restrict ((fun q : P × V => (q.1, phi q.1 q.2)) '' event) := by
  let psi := fun q : P × V => (q.1, phi q.1 q.2)
  let image := psi '' event
  have measurablePsi : Measurable psi := measurable_fst.prodMk hPhi
  have sourceSlice (p : P) : Measurable (fun v : V => (p, v)) :=
    measurable_const.prodMk measurable_id
  have targetSlice (p : P) : Measurable (fun x : X => (p, x)) :=
    measurable_const.prodMk measurable_id
  have measurableSection (p : P) : Measurable (phi p) := hPhi.comp (sourceSlice p)
  have imageSection (p : P) :
      {x : X | (p, x) ∈ image} = phi p '' {v : V | (p, v) ∈ event} := by
    ext x
    constructor
    · rintro ⟨⟨p', v⟩, member, equal⟩
      have same : p' = p := congrArg Prod.fst equal
      subst p'
      exact ⟨v, member, congrArg Prod.snd equal⟩
    · rintro ⟨v, member, rfl⟩
      exact ⟨(p, v), member, rfl⟩
  apply Measure.ext_of_lintegral
  intro test hTest
  have sectionPairing (p : P) :
      (∫⁻ v in {v : V | (p, v) ∈ event},
          weight (p, v) * test (p, phi p v) ∂nu) =
        ∫⁻ x in {x : X | (p, x) ∈ image}, test (p, x) ∂rho := by
    have hW : Measurable (fun v : V => weight (p, v)) := hWeight.comp (sourceSlice p)
    have hT : Measurable (fun x : X => test (p, x)) := hTest.comp (targetSlice p)
    have hTphi : Measurable (fun v : V => test (p, phi p v)) :=
      hT.comp (measurableSection p)
    have identity := congrArg (fun law : Measure X => ∫⁻ x, test (p, x) ∂law)
      (sectionLaw p)
    rw [lintegral_map hT (measurableSection p),
      lintegral_withDensity_eq_lintegral_mul
        (nu.restrict {v : V | (p, v) ∈ event}) hW hTphi] at identity
    rw [imageSection p]
    exact identity
  have hTestPsi : Measurable (fun q : P × V => test (psi q)) :=
    hTest.comp measurablePsi
  have sourceMeasurable := (hWeight.mul hTestPsi).indicator hEvent
  have targetMeasurable := hTest.indicator hImage
  calc
    (∫⁻ q, test q ∂Measure.map psi (((mu.prod nu).restrict event).withDensity weight)) =
        ∫⁻ q in event, weight q * test (psi q) ∂mu.prod nu :=
      (lintegral_map hTest measurablePsi).trans
        (lintegral_withDensity_eq_lintegral_mul
          ((mu.prod nu).restrict event) hWeight hTestPsi)
    _ = ∫⁻ q, event.indicator (fun z => weight z * test (psi z)) q ∂mu.prod nu :=
      (lintegral_indicator hEvent _).symm
    _ = ∫⁻ p, ∫⁻ v,
        event.indicator (fun z => weight z * test (psi z)) (p, v) ∂nu ∂mu :=
      lintegral_prod _ sourceMeasurable.aemeasurable
    _ = ∫⁻ p, ∫⁻ x, image.indicator test (p, x) ∂rho ∂mu := by
      apply lintegral_congr
      intro p
      change (∫⁻ v, ({v : V | (p, v) ∈ event}).indicator
        (fun v => weight (p, v) * test (p, phi p v)) v ∂nu) =
          ∫⁻ x, ({x : X | (p, x) ∈ image}).indicator (fun x => test (p, x)) x ∂rho
      have sourceSet : MeasurableSet {v : V | (p, v) ∈ event} :=
        hEvent.preimage (sourceSlice p)
      have targetSet : MeasurableSet {x : X | (p, x) ∈ image} :=
        hImage.preimage (targetSlice p)
      rw [lintegral_indicator sourceSet, lintegral_indicator targetSet]
      exact sectionPairing p
    _ = ∫⁻ q, image.indicator test q ∂mu.prod rho :=
      (lintegral_prod _ targetMeasurable.aemeasurable).symm
    _ = ∫⁻ q in image, test q ∂mu.prod rho := lintegral_indicator hImage _

/-- In the actual finite Euclidean block setting, measurable strict
injectivity supplies the image-measurability premise of the assembly. -/
theorem measurableSet_joint_image_of_injOn
    {P V X : Type*} [MeasurableSpace P] [MeasurableSpace V] [MeasurableSpace X]
    [StandardBorelSpace (P × V)] [MeasurableSpace.CountablySeparated (P × X)]
    (phi : P → V → X) {event : Set (P × V)}
    (hPhi : Measurable (fun q : P × V => phi q.1 q.2))
    (hEvent : MeasurableSet event)
    (injective : Set.InjOn (fun q : P × V => (q.1, phi q.1 q.2)) event) :
    MeasurableSet ((fun q : P × V => (q.1, phi q.1 q.2)) '' event) := by
  exact hEvent.image_of_measurable_injOn (measurable_fst.prodMk hPhi) injective

end

end Boltzmann.Molecule.JointEventResidualTransport
