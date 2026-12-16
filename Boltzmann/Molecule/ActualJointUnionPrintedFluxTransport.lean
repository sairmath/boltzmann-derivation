module

public import Boltzmann.Molecule.ActualJointUnionResidualTransport
public import Boltzmann.Molecule.Definition73UnrestrictedResidualIntegralTransport
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Joint original-union printed-flux transport and exact integrability


The masks are the union of two ORIGINAL consumed masks, not the consumed
mask of their atom union. Every remaining original coordinate is retained.

Locked paper: Definition 7.3 and Proposition 7.5, printed pp.64--67,
and Proposition 8.14 / Remark 8.15, printed pp.72--74.


The actual bottom-preserving reduced residual is a measurable embedding
on its JOINT strict subtype. Its proved native joint radial measure law
therefore gives both total Bochner transport and an integrability
equivalence for arbitrary real joint tests. Neither statement is inferred
from a family of iterated integral identities or from an ambient AE trace.

The SAME decoded full output is recovered by the existing full inverse
after consumed-zero insertion. The actual positive finite radial Jacobian
cancels its own inverse, not the off-contact printed flux. Positive epsilon
gives the original printed-flux zero law outside the decoded strict locus.
The existing inverse test is zero outside the exact bottom-preserving image.

No joint test measurability, support, L1 or source hypothesis is supplied.
All original bottom phases, untouched/empty coordinates, signed clocks and
natural dimensions remain. Integrability is asserted only as an equivalence.
This is not a profile limit, physical indicator or global Delta identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualJointUnionPrintedFluxTransport

open Classical MeasureTheory Set
open UnionScheduleCoordinates UnionComplementVectorCoordinates
open ActualUnionResidualImage ActualJointUnionResidualTransport
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (first second : Finset M.Atom)

local notation "nativeVolume" =>
  Measure.prod (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
    (volume : Measure (UnionResidual hpath presentations first second d))

private theorem measurableSet_strictStratum_joint :
    MeasurableSet {input : Definition73BottomEndPhaseConfiguration d M ×
        UnionResidual hpath presentations first second d |
      input.2 ∈ strictStratum schedule hpath presentations first second input.1} := by
  exact (measurableSet_definition73PrintedHistoryStrictStratum hpath presentations).preimage
    (f := fun input : Definition73BottomEndPhaseConfiguration d M ×
      UnionResidual hpath presentations first second d =>
        (input.1, decodedOutputs schedule hpath presentations first second input.1 input.2))
    (measurable_fst.prodMk (measurable_decodedOutputs schedule hpath presentations first second))

private theorem measurableEmbedding_reducedResidual_joint (epsilon : ℝ) :
    MeasurableEmbedding
      (({input : Definition73BottomEndPhaseConfiguration d M ×
          UnionResidual hpath presentations first second d |
        input.2 ∈ strictStratum schedule hpath presentations first second input.1}).domRestrict
        (fun input => (input.1,
          reducedResidual schedule hpath presentations first second epsilon input.1 input.2))) := by
  letI : StandardBorelSpace (PhasePoint d) := by infer_instance
  letI : StandardBorelSpace (Definition73BottomEndPhaseConfiguration d M) := by
    change StandardBorelSpace (M.BottomEnd → PhasePoint d)
    infer_instance
  letI : StandardBorelSpace (UnionResidual hpath presentations first second d) := by
    change StandardBorelSpace
      ((ComplementVectorCoordinate hpath presentations first second → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  letI : StandardBorelSpace {input : Definition73BottomEndPhaseConfiguration d M ×
      UnionResidual hpath presentations first second d |
        input.2 ∈ strictStratum schedule hpath presentations first second input.1} :=
    (measurableSet_strictStratum_joint schedule hpath presentations first second).standardBorel
  apply ((measurable_fst.prodMk
    (measurable_reducedResidual_joint schedule hpath presentations first second epsilon)).comp
      measurable_subtype_coe).measurableEmbedding
  rintro ⟨⟨bottom, left⟩, hleft⟩ ⟨⟨otherBottom, right⟩, hright⟩ equal
  have sameBottom : bottom = otherBottom := congrArg Prod.fst equal
  subst otherBottom
  have sameCoordinate := (injOn_reducedResidual
    schedule hpath presentations first second epsilon bottom) hleft hright (congrArg Prod.snd equal)
  exact Subtype.ext (Prod.ext rfl sameCoordinate)

private theorem joint_radial_integral_and_integrable (epsilon : ℝ)
    (test : (Definition73BottomEndPhaseConfiguration d M ×
      UnionResidual hpath presentations first second d) → ℝ) :
    let stratum := {input : Definition73BottomEndPhaseConfiguration d M ×
      UnionResidual hpath presentations first second d |
        input.2 ∈ strictStratum schedule hpath presentations first second input.1}
    let residual := fun input : Definition73BottomEndPhaseConfiguration d M ×
      UnionResidual hpath presentations first second d => (input.1,
        reducedResidual schedule hpath presentations first second epsilon input.1 input.2)
    let jacobian := fun input : Definition73BottomEndPhaseConfiguration d M ×
      UnionResidual hpath presentations first second d =>
        definition73FixedBottomRadialJacobianProduct hpath presentations input.1
          (decodedOutputs schedule hpath presentations first second input.1 input.2)
    (∫ r in residual '' stratum, test r ∂nativeVolume) =
        (∫ z in stratum, (jacobian z).toReal * test (residual z) ∂nativeVolume) ∧
      (IntegrableOn test (residual '' stratum) nativeVolume ↔
        IntegrableOn (fun z => (jacobian z).toReal * test (residual z)) stratum nativeVolume) := by
  let X := Definition73BottomEndPhaseConfiguration d M ×
    UnionResidual hpath presentations first second d
  let stratum : Set X := {input |
    input.2 ∈ strictStratum schedule hpath presentations first second input.1}
  let residual : X → X := fun input => (input.1,
    reducedResidual schedule hpath presentations first second epsilon input.1 input.2)
  let jacobian : X → ℝ≥0∞ := fun input =>
    definition73FixedBottomRadialJacobianProduct hpath presentations input.1
      (decodedOutputs schedule hpath presentations first second input.1 input.2)
  let mu : Measure X := nativeVolume
  let subtypeMeasure : Measure stratum :=
    Measure.comap (Subtype.val : stratum → X) (mu.withDensity jacobian)
  let forward : stratum → X := stratum.domRestrict residual
  have measurableStratum : MeasurableSet stratum :=
    measurableSet_strictStratum_joint schedule hpath presentations first second
  have measurableResidual : Measurable residual :=
    measurable_fst.prodMk
      (measurable_reducedResidual_joint schedule hpath presentations first second epsilon)
  have measurableHistory : Measurable (fun input : X =>
      (input.1, decodedOutputs schedule hpath presentations first second input.1 input.2)) :=
    measurable_fst.prodMk (measurable_decodedOutputs schedule hpath presentations first second)
  have measurableJacobian : Measurable jacobian :=
    (measurable_definition73FixedBottomRadialJacobianProduct hpath presentations).comp
      (g := fun history : Definition73BottomEndPhaseConfiguration d M ×
          (M.Atom → Definition73LocalPhaseTimeOutput d) =>
        definition73FixedBottomRadialJacobianProduct hpath presentations history.1 history.2)
      (f := fun input : X =>
        (input.1, decodedOutputs schedule hpath presentations first second input.1 input.2))
      measurableHistory
  have finiteJacobian : ∀ᵐ input ∂mu.restrict stratum, jacobian input < ⊤ := by
    filter_upwards [ae_restrict_mem measurableStratum] with input strict
    exact lt_top_iff_ne_top.mpr
      (definition73FixedBottomRadialJacobianProduct_pos_ne_top hpath presentations input.1
        (decodedOutputs schedule hpath presentations first second input.1 input.2) strict).2
  have embedded : MeasurableEmbedding forward :=
    measurableEmbedding_reducedResidual_joint schedule hpath presentations first second epsilon
  have mapped : Measure.map forward subtypeMeasure = mu.restrict (residual '' stratum) := by
    change Measure.map (residual ∘ (Subtype.val : stratum → X)) subtypeMeasure = _
    rw [← Measure.map_map measurableResidual measurable_subtype_coe]
    change Measure.map residual (Measure.map (Subtype.val : stratum → X)
      (Measure.comap (Subtype.val : stratum → X) (mu.withDensity jacobian))) = _
    rw [map_comap_subtype_coe measurableStratum, restrict_withDensity measurableStratum]
    exact map_joint_reducedResidual_radialJacobian_event schedule hpath presentations first second
      epsilon stratum measurableStratum (fun _ strict => strict)
  have subtypeMapped : Measure.map (Subtype.val : stratum → X) subtypeMeasure =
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
        integral_subtype_comap measurableStratum (fun z : X => test (residual z))
      _ = ∫ z, test (residual z) ∂(mu.restrict stratum).withDensity jacobian := by
        rw [restrict_withDensity measurableStratum]
      _ = _ := by
        simpa only [smul_eq_mul] using
          (integral_withDensity_eq_integral_toReal_smul measurableJacobian finiteJacobian
            (fun z : X => test (residual z)))
  · have subtypeIntegrable : Integrable (test ∘ forward) subtypeMeasure ↔
        Integrable (fun z : X => test (residual z))
          ((mu.withDensity jacobian).restrict stratum) := by
      have law := (MeasurableEmbedding.subtype_coe measurableStratum).integrable_map_iff
        (μ := subtypeMeasure) (g := fun z : X => test (residual z))
      rw [subtypeMapped] at law
      exact law.symm
    change Integrable test (mu.restrict (residual '' stratum)) ↔ _
    rw [← mapped, embedded.integrable_map_iff, subtypeIntegrable,
      restrict_withDensity measurableStratum]
    simpa only [IntegrableOn, smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' measurableJacobian finiteJacobian
        (g := fun z : X => test (residual z)))

/-- The SAME arbitrary joint real test and kernel have equal native joint
printed-flux and zero-inserted inverse-test integrals, with exactly equivalent
joint integrability. All original bottom variables remain integrated. -/
theorem integral_and_integrable_joint_union_printedFlux
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : (Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) → ℝ)
    (kernel : (Definition73BottomEndPhaseConfiguration d M ×
      UnionResidual hpath presentations first second d) → ℝ) :
    (∫ input : Definition73BottomEndPhaseConfiguration d M ×
        UnionResidual hpath presentations first second d,
      kernel (input.1, reducedResidual schedule hpath presentations first second epsilon input.1 input.2) *
        (definition73FixedBottomPrintedFluxProduct hpath presentations epsilon input.1
          (decodedOutputs schedule hpath presentations first second input.1 input.2)).toReal *
        Q (input.1, decodedOutputs schedule hpath presentations first second input.1 input.2) ∂nativeVolume) =
      (∫ input : Definition73BottomEndPhaseConfiguration d M ×
          UnionResidual hpath presentations first second d,
        kernel input * definition73FixedBottomLiteralResidualCompactTest
          schedule hpath presentations epsilon input.1 (fun outputs => Q (input.1, outputs))
            (insertConsumedZero hpath presentations first second input.2) ∂nativeVolume) ∧
    (Integrable (fun input : Definition73BottomEndPhaseConfiguration d M ×
        UnionResidual hpath presentations first second d =>
      kernel (input.1, reducedResidual schedule hpath presentations first second epsilon input.1 input.2) *
        (definition73FixedBottomPrintedFluxProduct hpath presentations epsilon input.1
          (decodedOutputs schedule hpath presentations first second input.1 input.2)).toReal *
        Q (input.1, decodedOutputs schedule hpath presentations first second input.1 input.2)) nativeVolume ↔
      Integrable (fun input : Definition73BottomEndPhaseConfiguration d M ×
          UnionResidual hpath presentations first second d =>
        kernel input * definition73FixedBottomLiteralResidualCompactTest
          schedule hpath presentations epsilon input.1 (fun outputs => Q (input.1, outputs))
            (insertConsumedZero hpath presentations first second input.2)) nativeVolume) := by
  let X := Definition73BottomEndPhaseConfiguration d M ×
    UnionResidual hpath presentations first second d
  let stratum : Set X := {input |
    input.2 ∈ strictStratum schedule hpath presentations first second input.1}
  let residual : X → X := fun input => (input.1,
    reducedResidual schedule hpath presentations first second epsilon input.1 input.2)
  let decoded := fun input : X =>
    decodedOutputs schedule hpath presentations first second input.1 input.2
  let jacobian : X → ℝ≥0∞ := fun input =>
    definition73FixedBottomRadialJacobianProduct hpath presentations input.1 (decoded input)
  let flux : X → ℝ≥0∞ := fun input =>
    definition73FixedBottomPrintedFluxProduct hpath presentations epsilon input.1 (decoded input)
  let density : X → ℝ := fun input => ((jacobian input)⁻¹ * flux input).toReal
  let inverseTest : X → ℝ := fun input =>
    definition73FixedBottomLiteralResidualCompactTest schedule hpath presentations epsilon input.1
      (fun outputs => Q (input.1, outputs)) (insertConsumedZero hpath presentations first second input.2)
  let original : X → ℝ := fun input =>
    kernel (residual input) * (flux input).toReal * Q (input.1, decoded input)
  let target : X → ℝ := fun input => kernel input * inverseTest input
  have measurableStratum : MeasurableSet stratum :=
    measurableSet_strictStratum_joint schedule hpath presentations first second
  have inverseTest_on (input : X) (strict : input ∈ stratum) :
      inverseTest (residual input) = density input * Q (input.1, decoded input) := by
    have member : insertConsumedZero hpath presentations first second (residual input).2 ∈
        definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon input.1 ''
          definition73FixedBottomPrintedStrictStratum hpath presentations input.1 :=
      ⟨decoded input, strict,
        fullResidual_eq_insertReduced schedule hpath presentations first second epsilon input.1 input.2⟩
    have inverse := fullInverse_insert_reduced schedule hpath presentations first second
      epsilon input.1 input.2 strict
    change (if insertConsumedZero hpath presentations first second (residual input).2 ∈
        definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon input.1 ''
          definition73FixedBottomPrintedStrictStratum hpath presentations input.1 then
      let output := (definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
        schedule hpath presentations epsilon input.1).symm
          (insertConsumedZero hpath presentations first second (residual input).2)
      ((definition73FixedBottomRadialJacobianProduct hpath presentations input.1 output)⁻¹ *
        definition73FixedBottomPrintedFluxProduct hpath presentations epsilon input.1 output).toReal *
        Q (input.1, output) else 0) = density input * Q (input.1, decoded input)
    rw [ite_eq_left member, inverse]
  have cancelDensity (input : X) (strict : input ∈ stratum) :
      (jacobian input).toReal * density input = (flux input).toReal := by
    have positiveFinite := definition73FixedBottomRadialJacobianProduct_pos_ne_top
      hpath presentations input.1 (decoded input) strict
    have nonzero : (jacobian input).toReal ≠ 0 :=
      (ENNReal.toReal_pos positiveFinite.1.ne' positiveFinite.2).ne'
    change (jacobian input).toReal * ((jacobian input)⁻¹ * flux input).toReal = (flux input).toReal
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc,
      mul_inv_cancel₀ nonzero, one_mul]
  have sourceOn (input : X) (strict : input ∈ stratum) :
      original input = (jacobian input).toReal * target (residual input) := by
    change kernel (residual input) * (flux input).toReal * Q (input.1, decoded input) =
      (jacobian input).toReal * (kernel (residual input) * inverseTest (residual input))
    rw [inverseTest_on input strict]
    calc
      _ = kernel (residual input) * ((jacobian input).toReal * density input) *
          Q (input.1, decoded input) := by rw [cancelDensity input strict]
      _ = _ := by ring
  have zeroSource (input : X) (outside : input ∉ stratum) : original input = 0 := by
    have zero : flux input = 0 :=
      definition73FixedBottomPrintedFluxProduct_eq_zero_of_not_strict
        hpath presentations hepsilon input.1 (decoded input) outside
    change kernel (residual input) * (flux input).toReal * Q (input.1, decoded input) = 0
    simp only [zero, ENNReal.toReal_zero, mul_zero, zero_mul]
  have zeroTarget (input : X) (outside : input ∉ residual '' stratum) : target input = 0 := by
    have notFullImage : insertConsumedZero hpath presentations first second input.2 ∉
        definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon input.1 ''
          definition73FixedBottomPrintedStrictStratum hpath presentations input.1 := by
      intro member
      have fiberMember : input.2 ∈
          reducedResidual schedule hpath presentations first second epsilon input.1 ''
            strictStratum schedule hpath presentations first second input.1 := by
        rw [image_strictStratum schedule hpath presentations first second epsilon input.1]
        exact member
      obtain ⟨coordinates, strict, same⟩ := fiberMember
      exact outside ⟨(input.1, coordinates), strict, Prod.ext rfl same⟩
    have zero : inverseTest input = 0 := by
      change (if insertConsumedZero hpath presentations first second input.2 ∈
          definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon input.1 ''
            definition73FixedBottomPrintedStrictStratum hpath presentations input.1 then
        let output := (definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
          schedule hpath presentations epsilon input.1).symm
            (insertConsumedZero hpath presentations first second input.2)
        ((definition73FixedBottomRadialJacobianProduct hpath presentations input.1 output)⁻¹ *
          definition73FixedBottomPrintedFluxProduct hpath presentations epsilon input.1 output).toReal *
          Q (input.1, output) else 0) = 0
      exact ite_eq_right notFullImage
    exact mul_eq_zero_of_right (kernel input) zero
  have transport := joint_radial_integral_and_integrable schedule hpath presentations first second
    epsilon target
  change (∫ input, original input ∂nativeVolume) = (∫ input, target input ∂nativeVolume) ∧
    (Integrable original nativeVolume ↔ Integrable target nativeVolume)
  constructor
  · calc
      _ = ∫ input in stratum, original input ∂nativeVolume :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero zeroSource).symm
      _ = ∫ input in stratum, (jacobian input).toReal * target (residual input) ∂nativeVolume :=
        setIntegral_congr_fun measurableStratum sourceOn
      _ = ∫ input in residual '' stratum, target input ∂nativeVolume := transport.1.symm
      _ = ∫ input, target input ∂nativeVolume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero zeroTarget
  · have sourceSet : Integrable original nativeVolume ↔ IntegrableOn original stratum nativeVolume :=
      ⟨fun integrable => integrable.integrableOn,
        fun integrable => integrable.integrable_of_forall_notMem_eq_zero zeroSource⟩
    have targetSet : IntegrableOn target (residual '' stratum) nativeVolume ↔
        Integrable target nativeVolume :=
      ⟨fun integrable => integrable.integrable_of_forall_notMem_eq_zero zeroTarget,
        fun integrable => integrable.integrableOn⟩
    have sourceWeighted : IntegrableOn original stratum nativeVolume ↔
        IntegrableOn (fun input => (jacobian input).toReal * target (residual input)) stratum nativeVolume := by
      apply integrable_congr
      filter_upwards [ae_restrict_mem measurableStratum] with input strict
      exact sourceOn input strict
    exact sourceSet.trans (sourceWeighted.trans (transport.2.symm.trans targetSet))

end

end Boltzmann.Molecule.ActualJointUnionPrintedFluxTransport
