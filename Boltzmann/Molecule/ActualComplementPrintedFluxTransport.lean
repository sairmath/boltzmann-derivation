module

public import Boltzmann.Molecule.ActualComplementResidualTransport
public import Boltzmann.Molecule.Definition73UnrestrictedResidualIntegralTransport
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Unrestricted printed-flux transport on the actual complementary carrier

Locked paper: Definition 7.3 and Proposition 7.5, printed pp.64--67,
and Proposition 8.14 / Remark 8.15, printed pp.72--74.


The actual reduced residual transports its own radial Jacobian on the
decoded strict stratum. Its proved strict measurable embedding upgrades
that measure identity to a total Bochner identity and an integrability
equivalence for arbitrary real tests. This uses the strict subtype measure,
not an unjustified pullback of an ambient almost-everywhere assertion.

The original full inverse after consumed-zero insertion recovers the SAME
decoded output. The positive finite radial Jacobian cancels only its own
inverse. The printed flux is not equated with that Jacobian away from
contact. Positive epsilon gives the pointwise printed-flux zero law outside
the strict stratum; the existing inverse test vanishes outside its image.

No measurability, support or integrability hypothesis is imposed on either
real test. The integrability conclusion is an equivalence, not an assertion
that arbitrary tests are integrable. All original bottom phases, untouched
and empty coordinates, signed clocks and natural dimensions remain. This
is not a radial approximation limit or a physical/global Delta assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComplementPrintedFluxTransport

open Classical MeasureTheory Set
open ActualConsumedResidualSlice ActualComplementHistoryCoordinates
open ActualComplementResidualImage ActualComplementResidualEmbedding
open ActualComplementResidualTransport
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)

private theorem radial_integral_and_integrable (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (test : ComplementResidual hpath presentations selection d → ℝ) :
    let stratum := strictStratum schedule hpath presentations selection bottom
    let residual := reducedResidual schedule hpath presentations selection epsilon bottom
    let jacobian := fun z => definition73FixedBottomRadialJacobianProduct hpath presentations bottom
      (decodedOutputs schedule hpath presentations selection bottom z)
    (∫ r in residual '' stratum, test r ∂volume) =
        (∫ z in stratum, (jacobian z).toReal * test (residual z) ∂volume) ∧
      (IntegrableOn test (residual '' stratum) volume ↔
        IntegrableOn (fun z => (jacobian z).toReal * test (residual z)) stratum volume) := by
  let Z := ComplementResidual hpath presentations selection d
  let stratum : Set Z := strictStratum schedule hpath presentations selection bottom
  let residual : Z → Z := reducedResidual schedule hpath presentations selection epsilon bottom
  let jacobian : Z → ℝ≥0∞ := fun z =>
    definition73FixedBottomRadialJacobianProduct hpath presentations bottom
      (decodedOutputs schedule hpath presentations selection bottom z)
  let mu : Measure Z := volume
  let subtypeMeasure : Measure stratum :=
    Measure.comap (Subtype.val : stratum → Z) (mu.withDensity jacobian)
  let forward : stratum → Z := stratum.domRestrict residual
  have measurableStratum : MeasurableSet stratum :=
    measurableSet_strictStratum schedule hpath presentations selection bottom
  have measurableResidual : Measurable residual :=
    (measurable_reducedResidual_joint schedule hpath presentations selection epsilon).comp
      (g := fun input : Definition73BottomEndPhaseConfiguration d M × Z =>
        reducedResidual schedule hpath presentations selection epsilon input.1 input.2)
      (f := fun z : Z => (bottom, z)) (measurable_const.prodMk measurable_id)
  have measurableDecoded : Measurable
      (decodedOutputs schedule hpath presentations selection bottom) :=
    (measurable_decodedOutputs schedule hpath presentations selection d).comp
      (g := fun input : Definition73BottomEndPhaseConfiguration d M × Z =>
        decodedOutputs schedule hpath presentations selection input.1 input.2)
      (f := fun z : Z => (bottom, z)) (measurable_const.prodMk measurable_id)
  have measurableJacobian : Measurable jacobian :=
    (measurable_definition73FixedBottomRadialJacobianProduct hpath presentations).comp
      (g := fun input : Definition73BottomEndPhaseConfiguration d M ×
          (M.Atom → Definition73LocalPhaseTimeOutput d) =>
        definition73FixedBottomRadialJacobianProduct hpath presentations input.1 input.2)
      (f := fun z : Z => (bottom, decodedOutputs schedule hpath presentations selection bottom z))
      (measurable_const.prodMk measurableDecoded)
  have finiteJacobian : ∀ᵐ z ∂mu.restrict stratum, jacobian z < ⊤ := by
    filter_upwards [ae_restrict_mem measurableStratum] with z strict
    exact lt_top_iff_ne_top.mpr
      (definition73FixedBottomRadialJacobianProduct_pos_ne_top hpath presentations bottom
        (decodedOutputs schedule hpath presentations selection bottom z) strict).2
  have embedded : MeasurableEmbedding forward :=
    measurableEmbedding_reducedResidual schedule hpath presentations selection epsilon bottom
  have mapped : Measure.map forward subtypeMeasure = mu.restrict (residual '' stratum) := by
    change Measure.map (residual ∘ (Subtype.val : stratum → Z)) subtypeMeasure = _
    rw [← Measure.map_map measurableResidual measurable_subtype_coe]
    change Measure.map residual (Measure.map (Subtype.val : stratum → Z)
      (Measure.comap (Subtype.val : stratum → Z) (mu.withDensity jacobian))) = _
    rw [map_comap_subtype_coe measurableStratum, restrict_withDensity measurableStratum]
    exact map_reducedResidual_radialJacobian_event schedule hpath presentations selection
      epsilon bottom stratum measurableStratum (subset_refl stratum)
  have subtypeMapped : Measure.map (Subtype.val : stratum → Z) subtypeMeasure =
      (mu.withDensity jacobian).restrict stratum :=
    map_comap_subtype_coe measurableStratum (mu.withDensity jacobian)
  change (∫ r in residual '' stratum, test r ∂mu) =
      (∫ z in stratum, (jacobian z).toReal * test (residual z) ∂mu) ∧
    (IntegrableOn test (residual '' stratum) mu ↔
      IntegrableOn (fun z => (jacobian z).toReal * test (residual z)) stratum mu)
  constructor
  · calc
      _ = ∫ z : stratum, test (forward z) ∂subtypeMeasure := by
        rw [← mapped]
        exact embedded.integral_map test
      _ = ∫ z in stratum, test (residual z) ∂mu.withDensity jacobian :=
        integral_subtype_comap measurableStratum (fun z : Z => test (residual z))
      _ = ∫ z, test (residual z) ∂(mu.restrict stratum).withDensity jacobian := by
        rw [restrict_withDensity measurableStratum]
      _ = _ := by
        simpa only [smul_eq_mul] using
          (integral_withDensity_eq_integral_toReal_smul measurableJacobian finiteJacobian
            (fun z : Z => test (residual z)))
  · have subtypeIntegrable : Integrable (test ∘ forward) subtypeMeasure ↔
        Integrable (fun z : Z => test (residual z))
          ((mu.withDensity jacobian).restrict stratum) := by
      have law := (MeasurableEmbedding.subtype_coe measurableStratum).integrable_map_iff
        (μ := subtypeMeasure) (g := fun z : Z => test (residual z))
      rw [subtypeMapped] at law
      exact law.symm
    change Integrable test (mu.restrict (residual '' stratum)) ↔ _
    rw [← mapped, embedded.integrable_map_iff, subtypeIntegrable,
      restrict_withDensity measurableStratum]
    simpa only [IntegrableOn, smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' measurableJacobian finiteJacobian
        (g := fun z : Z => test (residual z)))

/-- The actual complementary printed-flux integral equals the native
zero-inserted inverse-test integral, and their integrability is equivalent.
Both real tests are arbitrary; only the original positive epsilon is used.
The Jacobian positivity and the off-stratum zero laws are proved producers,
not additional hypotheses. -/
theorem integral_and_integrable_complement_printedFlux
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (q : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (kernel : ComplementResidual hpath presentations selection d → ℝ) :
    (∫ z : ComplementResidual hpath presentations selection d,
      kernel (reducedResidual schedule hpath presentations selection epsilon bottom z) *
        (definition73FixedBottomPrintedFluxProduct hpath presentations epsilon bottom
          (decodedOutputs schedule hpath presentations selection bottom z)).toReal *
        q (decodedOutputs schedule hpath presentations selection bottom z) ∂volume) =
      (∫ r : ComplementResidual hpath presentations selection d, kernel r *
        definition73FixedBottomLiteralResidualCompactTest schedule hpath presentations epsilon bottom q
          (insertConsumedZero hpath presentations selection r) ∂volume) ∧
    (Integrable (fun z : ComplementResidual hpath presentations selection d =>
      kernel (reducedResidual schedule hpath presentations selection epsilon bottom z) *
        (definition73FixedBottomPrintedFluxProduct hpath presentations epsilon bottom
          (decodedOutputs schedule hpath presentations selection bottom z)).toReal *
        q (decodedOutputs schedule hpath presentations selection bottom z)) volume ↔
      Integrable (fun r : ComplementResidual hpath presentations selection d => kernel r *
        definition73FixedBottomLiteralResidualCompactTest schedule hpath presentations epsilon bottom q
          (insertConsumedZero hpath presentations selection r)) volume) := by
  let Z := ComplementResidual hpath presentations selection d
  let stratum : Set Z := strictStratum schedule hpath presentations selection bottom
  let residual : Z → Z := reducedResidual schedule hpath presentations selection epsilon bottom
  let decoded := decodedOutputs schedule hpath presentations selection bottom
  let jacobian : Z → ℝ≥0∞ := fun z =>
    definition73FixedBottomRadialJacobianProduct hpath presentations bottom (decoded z)
  let flux : Z → ℝ≥0∞ := fun z =>
    definition73FixedBottomPrintedFluxProduct hpath presentations epsilon bottom (decoded z)
  let density : Z → ℝ := fun z => ((jacobian z)⁻¹ * flux z).toReal
  let inverseTest : Z → ℝ := fun r =>
    definition73FixedBottomLiteralResidualCompactTest schedule hpath presentations epsilon bottom q
      (insertConsumedZero hpath presentations selection r)
  let original : Z → ℝ := fun z => kernel (residual z) * (flux z).toReal * q (decoded z)
  let target : Z → ℝ := fun r => kernel r * inverseTest r
  have measurableStratum : MeasurableSet stratum :=
    measurableSet_strictStratum schedule hpath presentations selection bottom
  have inverseTest_on (z : Z) (strict : z ∈ stratum) :
      inverseTest (residual z) = density z * q (decoded z) := by
    have member : insertConsumedZero hpath presentations selection (residual z) ∈
        definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom ''
          definition73FixedBottomPrintedStrictStratum hpath presentations bottom :=
      ⟨decoded z, strict,
        fullResidual_eq_insertReduced schedule hpath presentations selection epsilon bottom z⟩
    have inverse := fullInverse_insert_reduced schedule hpath presentations selection
      epsilon bottom z strict
    change (if insertConsumedZero hpath presentations selection (residual z) ∈
        definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom ''
          definition73FixedBottomPrintedStrictStratum hpath presentations bottom then
      let output := (definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
        schedule hpath presentations epsilon bottom).symm
          (insertConsumedZero hpath presentations selection (residual z))
      ((definition73FixedBottomRadialJacobianProduct hpath presentations bottom output)⁻¹ *
        definition73FixedBottomPrintedFluxProduct hpath presentations epsilon bottom output).toReal *
        q output else 0) = density z * q (decoded z)
    rw [ite_eq_left member, inverse]
  have cancelDensity (z : Z) (strict : z ∈ stratum) :
      (jacobian z).toReal * density z = (flux z).toReal := by
    have positiveFinite := definition73FixedBottomRadialJacobianProduct_pos_ne_top
      hpath presentations bottom (decoded z) strict
    have nonzero : (jacobian z).toReal ≠ 0 :=
      (ENNReal.toReal_pos positiveFinite.1.ne' positiveFinite.2).ne'
    change (jacobian z).toReal * ((jacobian z)⁻¹ * flux z).toReal = (flux z).toReal
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc,
      mul_inv_cancel₀ nonzero, one_mul]
  have sourceOn (z : Z) (strict : z ∈ stratum) :
      original z = (jacobian z).toReal * target (residual z) := by
    change kernel (residual z) * (flux z).toReal * q (decoded z) =
      (jacobian z).toReal * (kernel (residual z) * inverseTest (residual z))
    rw [inverseTest_on z strict]
    calc
      _ = kernel (residual z) * ((jacobian z).toReal * density z) * q (decoded z) := by
        rw [cancelDensity z strict]
      _ = _ := by ring
  have zeroSource (z : Z) (outside : z ∉ stratum) : original z = 0 := by
    have zero : flux z = 0 :=
      definition73FixedBottomPrintedFluxProduct_eq_zero_of_not_strict
        hpath presentations hepsilon bottom (decoded z) outside
    change kernel (residual z) * (flux z).toReal * q (decoded z) = 0
    simp only [zero, ENNReal.toReal_zero, mul_zero, zero_mul]
  have zeroTarget (r : Z) (outside : r ∉ residual '' stratum) : target r = 0 := by
    have notFullImage : insertConsumedZero hpath presentations selection r ∉
        definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom ''
          definition73FixedBottomPrintedStrictStratum hpath presentations bottom := by
      intro member
      apply outside
      rw [image_strictStratum schedule hpath presentations selection epsilon bottom]
      exact member
    have zero : inverseTest r = 0 := by
      change (if insertConsumedZero hpath presentations selection r ∈
          definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom ''
            definition73FixedBottomPrintedStrictStratum hpath presentations bottom then
        let output := (definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
          schedule hpath presentations epsilon bottom).symm
            (insertConsumedZero hpath presentations selection r)
        ((definition73FixedBottomRadialJacobianProduct hpath presentations bottom output)⁻¹ *
          definition73FixedBottomPrintedFluxProduct hpath presentations epsilon bottom output).toReal *
          q output else 0) = 0
      exact ite_eq_right notFullImage
    exact mul_eq_zero_of_right (kernel r) zero
  have transport := radial_integral_and_integrable schedule hpath presentations selection
    epsilon bottom target
  change (∫ z, original z ∂volume) = (∫ r, target r ∂volume) ∧
    (Integrable original volume ↔ Integrable target volume)
  constructor
  · calc
      _ = ∫ z in stratum, original z ∂volume :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero zeroSource).symm
      _ = ∫ z in stratum, (jacobian z).toReal * target (residual z) ∂volume :=
        setIntegral_congr_fun measurableStratum sourceOn
      _ = ∫ r in residual '' stratum, target r ∂volume := transport.1.symm
      _ = ∫ r, target r ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero zeroTarget
  · have sourceSet : Integrable original volume ↔ IntegrableOn original stratum volume :=
      ⟨fun integrable => integrable.integrableOn,
        fun integrable => integrable.integrable_of_forall_notMem_eq_zero zeroSource⟩
    have targetSet : IntegrableOn target (residual '' stratum) volume ↔
        Integrable target volume :=
      ⟨fun integrable => integrable.integrable_of_forall_notMem_eq_zero zeroTarget,
        fun integrable => integrable.integrableOn⟩
    have sourceWeighted : IntegrableOn original stratum volume ↔
        IntegrableOn (fun z => (jacobian z).toReal * target (residual z)) stratum volume := by
      apply integrable_congr
      filter_upwards [ae_restrict_mem measurableStratum] with z strict
      exact sourceOn z strict
    exact sourceSet.trans (sourceWeighted.trans (transport.2.symm.trans targetSet))

end

end Boltzmann.Molecule.ActualComplementPrintedFluxTransport
