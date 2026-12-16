module

public import Boltzmann.Molecule.ActualCollisionContactSelector
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Actual collision preserves volume between its exact contact domains

Locked source: arXiv:2408.07818v3, equation (1.14), Remark 3.24(1),
Proposition 4.5(4), equation (7.3), and Appendix A. The map here is the
existing actual strict-contact selector followed by the original C serial
output. Its contact time and normal both depend on the phase pair.

The genuine regular-contact kernel is exactly the selected graph on the
strict incoming domain and zero off it. Its proved outgoing-volume bound
therefore gives domination of the actual collision pushforward. Composing
with velocity reversal gives a map that preserves the domain and is an
involution there. Restricting the domination to that domain and applying
the same map again proves equality of measures, without subtracting
infinite volumes or assuming a Jacobian formula for a frozen normal.

The final collision target measure is explicitly volume restricted to
the velocity-reversal preimage of the strict incoming domain. No equality
between that target domain and the original domain is assumed. This is
one actual contact branch, not a selected-flow decomposition, an infinite
collision statement, an associated-operator L1 law, or a Penrose identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Exact graph evaluation of the genuine regular C kernel: on its literal
strict incoming domain the output is the actual selected collision, while
the existing no-contact kernel is zero. The test need not be measurable. -/
theorem lintegral_definition73RegularContactKernel_eq_actualCollisionIndicator
    {d : ℕ} (epsilon : ℝ) (z : PhasePoint d × PhasePoint d)
    (G : PhasePoint d × PhasePoint d → ℝ≥0∞) :
    (∫⁻ output, G output.2 ∂definition73RegularContactKernel d .C (epsilon, z)) =
      (definition73StrictIncomingContactDomain epsilon).indicator
        (fun input => G (definition73ActualCollisionMap epsilon input)) z := by
  by_cases member : z ∈ definition73StrictIncomingContactDomain epsilon
  · obtain ⟨incoming, contact⟩ := definition73ActualCollisionContactTime_spec epsilon member
    rw [definition73RegularContactKernel_eq_dirac .C z incoming contact,
      lintegral_dirac, Set.indicator_of_mem member]
    rfl
  · rw [definition73RegularContactKernel_eq_zero .C epsilon z member,
      lintegral_zero_measure, Set.indicator_of_notMem member]

/-- The actual state-dependent collision sends original volume restricted
to genuine strict contacts to a measure dominated by original pair volume.
This is derived from the existing genuine radial-contact kernel bound. -/
theorem map_definition73ActualCollisionMap_restrict_le_volume
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    (volume.restrict (definition73StrictIncomingContactDomain (d := d) epsilon)).map
        (definition73ActualCollisionMap epsilon) ≤
      (volume : Measure (PhasePoint d × PhasePoint d)) := by
  let domain := definition73StrictIncomingContactDomain (d := d) epsilon
  let collision := definition73ActualCollisionMap (d := d) epsilon
  have domainMeasurable : MeasurableSet domain :=
    measurableSet_definition73StrictIncomingContactDomain epsilon
  have collisionMeasurable : Measurable collision :=
    measurable_definition73ActualCollisionMap epsilon
  apply Measure.le_iff.mpr
  intro s hs
  let G : PhasePoint d × PhasePoint d → ℝ≥0∞ := s.indicator 1
  have measurableG : Measurable G := measurable_const.indicator hs
  calc
    (volume.restrict domain).map collision s =
        ∫⁻ input, G (collision input) ∂volume.restrict domain := by
      rw [Measure.map_apply collisionMeasurable hs]
      change (volume.restrict domain) (collision ⁻¹' s) =
        ∫⁻ input, (collision ⁻¹' s).indicator 1 input ∂volume.restrict domain
      exact (lintegral_indicator_one (hs.preimage collisionMeasurable)).symm
    _ = ∫⁻ input, domain.indicator (fun z => G (collision z)) input :=
      (lintegral_indicator domainMeasurable _).symm
    _ = ∫⁻ input, ∫⁻ output, G output.2
        ∂definition73RegularContactKernel d .C (epsilon, input) := by
      apply lintegral_congr
      intro input
      exact (lintegral_definition73RegularContactKernel_eq_actualCollisionIndicator
        epsilon input G).symm
    _ ≤ ∫⁻ output, G output :=
      lintegral_definition73CollisionRegularContactKernel_outgoing_le hd he measurableG
    _ = volume s := lintegral_indicator_one hs

/-- Collision followed by reversal preserves the original volume ON the
actual strict-contact domain. The reverse inequality is obtained by the
proved same-domain involution, not by a finite-mass cancellation. -/
theorem measurePreserving_definition73TimeReversedActualCollisionMap_restrict
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    MeasurePreserving (definition73TimeReversedActualCollisionMap (d := d) epsilon)
      (volume.restrict (definition73StrictIncomingContactDomain epsilon))
      (volume.restrict (definition73StrictIncomingContactDomain epsilon)) := by
  let domain := definition73StrictIncomingContactDomain (d := d) epsilon
  let collision := definition73ActualCollisionMap (d := d) epsilon
  let reverse := definition73PhasePairTimeReversal (d := d)
  let transform := definition73TimeReversedActualCollisionMap (d := d) epsilon
  let μ : Measure (PhasePoint d × PhasePoint d) := volume.restrict domain
  have domainMeasurable : MeasurableSet domain :=
    measurableSet_definition73StrictIncomingContactDomain epsilon
  have collisionMeasurable : Measurable collision :=
    measurable_definition73ActualCollisionMap epsilon
  have reversePreserving : MeasurePreserving reverse :=
    measurePreserving_definition73PhasePairTimeReversal
  have transformMeasurable : Measurable transform :=
    measurable_definition73TimeReversedActualCollisionMap epsilon
  have dominated : μ.map transform ≤ volume := by
    have mapped := Measure.map_mono
      (map_definition73ActualCollisionMap_restrict_le_volume hd he)
      reversePreserving.measurable
    rw [Measure.map_map reversePreserving.measurable collisionMeasurable,
      reversePreserving.map_eq] at mapped
    exact mapped
  have inDomain : ∀ᵐ output ∂μ.map transform, output ∈ domain := by
    apply (ae_map_iff transformMeasurable.aemeasurable domainMeasurable).mpr
    filter_upwards [ae_restrict_mem domainMeasurable] with input member
    exact (definition73TimeReversedActualCollisionMap_spec he member).1
  have restrictedBound : μ.map transform ≤ μ := by
    calc
      μ.map transform = (μ.map transform).restrict domain :=
        (Measure.restrict_eq_self_of_ae_mem inDomain).symm
      _ ≤ volume.restrict domain := Measure.restrict_mono_measure dominated domain
  have twice : (μ.map transform).map transform = μ := by
    rw [Measure.map_map transformMeasurable transformMeasurable]
    calc
      μ.map (transform ∘ transform) = μ.map id := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem domainMeasurable] with input member
        exact (definition73TimeReversedActualCollisionMap_spec he member).2.2
      _ = μ := Measure.map_id
  refine ⟨transformMeasurable, le_antisymm restrictedBound ?_⟩
  have reverseBound := Measure.map_mono restrictedBound transformMeasurable
  rw [twice] at reverseBound
  exact reverseBound

/-- The genuine collision map preserves volume from the literal strict
incoming domain to its velocity-reversal preimage. Time and normal remain
state dependent; no domain-reversal invariance is assumed or needed. -/
theorem measurePreserving_definition73ActualCollisionMap_restrict
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    MeasurePreserving (definition73ActualCollisionMap (d := d) epsilon)
      (volume.restrict (definition73StrictIncomingContactDomain epsilon))
      (volume.restrict (definition73PhasePairTimeReversal ⁻¹'
        definition73StrictIncomingContactDomain epsilon)) := by
  let domain := definition73StrictIncomingContactDomain (d := d) epsilon
  let reverse := definition73PhasePairTimeReversal (d := d)
  have reversePreserving : MeasurePreserving reverse :=
    measurePreserving_definition73PhasePairTimeReversal
  have targetMeasurable : MeasurableSet (reverse ⁻¹' domain) :=
    (measurableSet_definition73StrictIncomingContactDomain epsilon).preimage
      reversePreserving.measurable
  have doublePreimage : reverse ⁻¹' (reverse ⁻¹' domain) = domain := by
    ext input
    change definition73PhasePairTimeReversal
      (definition73PhasePairTimeReversal input) ∈ domain ↔ input ∈ domain
    rw [definition73PhasePairTimeReversal_involutive]
  have restrictedReverse : MeasurePreserving reverse
      (volume.restrict domain) (volume.restrict (reverse ⁻¹' domain)) := by
    have restricted := reversePreserving.restrict_preimage targetMeasurable
    rw [doublePreimage] at restricted
    exact restricted
  have composed := restrictedReverse.comp
    (measurePreserving_definition73TimeReversedActualCollisionMap_restrict hd he)
  apply composed.congr (measurable_definition73ActualCollisionMap epsilon)
  exact Filter.Eventually.of_forall fun input =>
    definition73PhasePairTimeReversal_involutive (definition73ActualCollisionMap epsilon input)

end

end Boltzmann.Molecule
