module

public import Boltzmann.Molecule.ActualTerminalResidualTransport
public import Boltzmann.Molecule.Definition73UnrestrictedResidualIntegralTransport
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Printed-flux transport for the actual complete-tree complement

Direct original strict-image substitution for Proposition 8.18. The exact
treeConsumedMask, all original bottom parameters and full signed clocks
are retained. The radial Jacobian cancels only its own inverse; it is not
identified with printed flux off contact. Integrability is an equivalence
for the SAME test, not an added or asserted universal integrability fact.

This supplies the actual joint-profile consumer. It does not assert a
separately fixed classical conditional kernel or complete P8.18 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalPrintedFluxTransport

open Classical MeasureTheory Set
open ActualTerminalScheduleCoordinates ActualTerminalResidualImage ActualTerminalResidualTransport
open ActualProfileCutTree
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
variable (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)

private theorem radial_integral_and_integrable (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (test : TreeResidual tree presentations d → ℝ) :
    let stratum := strictStratum tree schedule presentations bottom
    let residual := reducedResidual tree schedule presentations epsilon bottom
    let jacobian := fun z => definition73FixedBottomRadialJacobianProduct wf.linePathWellFormed presentations bottom
      (decodedOutputs tree schedule presentations bottom z)
    (∫ r in residual '' stratum, test r ∂volume) =
        (∫ z in stratum, (jacobian z).toReal * test (residual z) ∂volume) ∧
      (IntegrableOn test (residual '' stratum) volume ↔
        IntegrableOn (fun z => (jacobian z).toReal * test (residual z)) stratum volume) := by
  let Z := TreeResidual tree presentations d
  let stratum : Set Z := strictStratum tree schedule presentations bottom
  let residual : Z → Z := reducedResidual tree schedule presentations epsilon bottom
  let jacobian : Z → ℝ≥0∞ := fun z =>
    definition73FixedBottomRadialJacobianProduct wf.linePathWellFormed presentations bottom
      (decodedOutputs tree schedule presentations bottom z)
  let mu : Measure Z := volume
  let subtypeMeasure : Measure stratum :=
    Measure.comap (Subtype.val : stratum → Z) (mu.withDensity jacobian)
  let forward : stratum → Z := stratum.domRestrict residual
  have measurableStratum : MeasurableSet stratum :=
    measurableSet_strictStratum tree schedule presentations bottom
  have measurableResidual : Measurable residual :=
    (measurable_reducedResidual_joint tree schedule presentations epsilon).comp
      (g := fun input : Definition73BottomEndPhaseConfiguration d data.incidence × Z =>
        reducedResidual tree schedule presentations epsilon input.1 input.2)
      (f := fun z : Z => (bottom, z)) (measurable_const.prodMk measurable_id)
  have measurableDecoded : Measurable
      (decodedOutputs tree schedule presentations bottom) :=
    (measurable_decodedOutputs (d := d) tree schedule presentations).comp
      (g := fun input : Definition73BottomEndPhaseConfiguration d data.incidence × Z =>
        decodedOutputs tree schedule presentations input.1 input.2)
      (f := fun z : Z => (bottom, z)) (measurable_const.prodMk measurable_id)
  have measurableJacobian : Measurable jacobian :=
    (measurable_definition73FixedBottomRadialJacobianProduct wf.linePathWellFormed presentations).comp
      (g := fun input : Definition73BottomEndPhaseConfiguration d data.incidence ×
          (data.incidence.Atom → Definition73LocalPhaseTimeOutput d) =>
        definition73FixedBottomRadialJacobianProduct wf.linePathWellFormed presentations input.1 input.2)
      (f := fun z : Z => (bottom, decodedOutputs tree schedule presentations bottom z))
      (measurable_const.prodMk measurableDecoded)
  have finiteJacobian : ∀ᵐ z ∂mu.restrict stratum, jacobian z < ⊤ := by
    filter_upwards [ae_restrict_mem measurableStratum] with z strict
    exact lt_top_iff_ne_top.mpr
      (definition73FixedBottomRadialJacobianProduct_pos_ne_top wf.linePathWellFormed presentations bottom
        (decodedOutputs tree schedule presentations bottom z) strict).2
  have embedded : MeasurableEmbedding forward := by
    letI : StandardBorelSpace stratum := measurableStratum.standardBorel
    exact (measurableResidual.comp measurable_subtype_coe).measurableEmbedding
      (Set.injOn_iff_injective.mp
        (injOn_reducedResidual tree schedule presentations epsilon bottom))
  have mapped : Measure.map forward subtypeMeasure = mu.restrict (residual '' stratum) := by
    change Measure.map (residual ∘ (Subtype.val : stratum → Z)) subtypeMeasure = _
    rw [← Measure.map_map measurableResidual measurable_subtype_coe]
    change Measure.map residual (Measure.map (Subtype.val : stratum → Z)
      (Measure.comap (Subtype.val : stratum → Z) (mu.withDensity jacobian))) = _
    rw [map_comap_subtype_coe measurableStratum, restrict_withDensity measurableStratum]
    exact map_reducedResidual_radialJacobian_event tree schedule presentations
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
theorem integral_and_integrable_tree_printedFlux
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (q : (data.incidence.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (kernel : TreeResidual tree presentations d → ℝ) :
    (∫ z : TreeResidual tree presentations d,
      kernel (reducedResidual tree schedule presentations epsilon bottom z) *
        (definition73FixedBottomPrintedFluxProduct wf.linePathWellFormed presentations epsilon bottom
          (decodedOutputs tree schedule presentations bottom z)).toReal *
        q (decodedOutputs tree schedule presentations bottom z) ∂volume) =
      (∫ r : TreeResidual tree presentations d, kernel r *
        definition73FixedBottomLiteralResidualCompactTest schedule wf.linePathWellFormed presentations epsilon bottom q
          (insertConsumedZero tree presentations r) ∂volume) ∧
    (Integrable (fun z : TreeResidual tree presentations d =>
      kernel (reducedResidual tree schedule presentations epsilon bottom z) *
        (definition73FixedBottomPrintedFluxProduct wf.linePathWellFormed presentations epsilon bottom
          (decodedOutputs tree schedule presentations bottom z)).toReal *
        q (decodedOutputs tree schedule presentations bottom z)) volume ↔
      Integrable (fun r : TreeResidual tree presentations d => kernel r *
        definition73FixedBottomLiteralResidualCompactTest schedule wf.linePathWellFormed presentations epsilon bottom q
          (insertConsumedZero tree presentations r)) volume) := by
  let Z := TreeResidual tree presentations d
  let stratum : Set Z := strictStratum tree schedule presentations bottom
  let residual : Z → Z := reducedResidual tree schedule presentations epsilon bottom
  let decoded := decodedOutputs tree schedule presentations bottom
  let jacobian : Z → ℝ≥0∞ := fun z =>
    definition73FixedBottomRadialJacobianProduct wf.linePathWellFormed presentations bottom (decoded z)
  let flux : Z → ℝ≥0∞ := fun z =>
    definition73FixedBottomPrintedFluxProduct wf.linePathWellFormed presentations epsilon bottom (decoded z)
  let density : Z → ℝ := fun z => ((jacobian z)⁻¹ * flux z).toReal
  let inverseTest : Z → ℝ := fun r =>
    definition73FixedBottomLiteralResidualCompactTest schedule wf.linePathWellFormed presentations epsilon bottom q
      (insertConsumedZero tree presentations r)
  let original : Z → ℝ := fun z => kernel (residual z) * (flux z).toReal * q (decoded z)
  let target : Z → ℝ := fun r => kernel r * inverseTest r
  have measurableStratum : MeasurableSet stratum :=
    measurableSet_strictStratum tree schedule presentations bottom
  have inverseTest_on (z : Z) (strict : z ∈ stratum) :
      inverseTest (residual z) = density z * q (decoded z) := by
    have member : insertConsumedZero tree presentations (residual z) ∈
        definition73FixedBottomLiteralPrintedResidual wf.linePathWellFormed presentations epsilon bottom ''
          definition73FixedBottomPrintedStrictStratum wf.linePathWellFormed presentations bottom :=
      ⟨decoded z, strict,
        fullResidual_eq_insertReduced tree schedule presentations epsilon bottom z⟩
    have inverse := fullInverse_insert_reduced tree schedule presentations
      epsilon bottom z strict
    change (if insertConsumedZero tree presentations (residual z) ∈
        definition73FixedBottomLiteralPrintedResidual wf.linePathWellFormed presentations epsilon bottom ''
          definition73FixedBottomPrintedStrictStratum wf.linePathWellFormed presentations bottom then
      let output := (definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
        schedule wf.linePathWellFormed presentations epsilon bottom).symm
          (insertConsumedZero tree presentations (residual z))
      ((definition73FixedBottomRadialJacobianProduct wf.linePathWellFormed presentations bottom output)⁻¹ *
        definition73FixedBottomPrintedFluxProduct wf.linePathWellFormed presentations epsilon bottom output).toReal *
        q output else 0) = density z * q (decoded z)
    rw [ite_eq_left member, inverse]
  have cancelDensity (z : Z) (strict : z ∈ stratum) :
      (jacobian z).toReal * density z = (flux z).toReal := by
    have positiveFinite := definition73FixedBottomRadialJacobianProduct_pos_ne_top
      wf.linePathWellFormed presentations bottom (decoded z) strict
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
        wf.linePathWellFormed presentations hepsilon bottom (decoded z) outside
    change kernel (residual z) * (flux z).toReal * q (decoded z) = 0
    simp only [zero, ENNReal.toReal_zero, mul_zero, zero_mul]
  have zeroTarget (r : Z) (outside : r ∉ residual '' stratum) : target r = 0 := by
    have notFullImage : insertConsumedZero tree presentations r ∉
        definition73FixedBottomLiteralPrintedResidual wf.linePathWellFormed presentations epsilon bottom ''
          definition73FixedBottomPrintedStrictStratum wf.linePathWellFormed presentations bottom := by
      intro member
      apply outside
      rw [image_strictStratum tree schedule presentations epsilon bottom]
      exact member
    have zero : inverseTest r = 0 := by
      change (if insertConsumedZero tree presentations r ∈
          definition73FixedBottomLiteralPrintedResidual wf.linePathWellFormed presentations epsilon bottom ''
            definition73FixedBottomPrintedStrictStratum wf.linePathWellFormed presentations bottom then
        let output := (definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
          schedule wf.linePathWellFormed presentations epsilon bottom).symm
            (insertConsumedZero tree presentations r)
        ((definition73FixedBottomRadialJacobianProduct wf.linePathWellFormed presentations bottom output)⁻¹ *
          definition73FixedBottomPrintedFluxProduct wf.linePathWellFormed presentations epsilon bottom output).toReal *
          q output else 0) = 0
      exact ite_eq_right notFullImage
    exact mul_eq_zero_of_right (kernel r) zero
  have transport := radial_integral_and_integrable tree schedule presentations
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

end Boltzmann.Molecule.ActualTerminalPrintedFluxTransport
