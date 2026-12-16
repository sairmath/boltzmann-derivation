module

public import Boltzmann.Molecule.ActualUnionResidualImage
public import Boltzmann.Molecule.Definition73ResidualDiracInverseValue
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Independent actual union residual-Dirac measure

Locked source: Definition 7.3 / Proposition 7.5, printed pp.64--67;
Proposition 8.14 and Remark 8.15, printed pp.72--74.

On the ORIGINAL union-complement carrier, pull the zero Dirac back through
the actual reduced residual on its strict subtype, with the original radial
Jacobian inverse times the printed flux. This definition is not the image
of a supplied source measure and does not select a contact solution.

Its image under the actual causal output decoder is the independently
defined original fixed-bottom residual-Dirac measure. Both zero and nonzero
fibers are proved: exact strict images identify existence, while the genuine
individual contact equations cancel the positive finite Jacobian. No
normalization, source, alignment, integrability or physical-acceptance
hypothesis is supplied. Every real diameter, dimension, original bottom,
unconsumed vector and signed scalar remains, including empty carriers.

A SAME joint nonnegative measurable test consequently transports by an
actual measure identity, not by extending weak convergence to indicators.
This is not the independent FF/FX/X native mixed-fixed operator join, an
arbitrary original-fixed-parameter law, or an unrestricted Delta theory.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualUnionResidualDiracMeasure

open Classical MeasureTheory Set
open UnionScheduleCoordinates ActualUnionResidualImage
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (first second : Finset M.Atom)

local notation "U" => UnionResidual hpath presentations first second d
local notation "S" => strictStratum schedule hpath presentations first second
local notation "R" => reducedResidual schedule hpath presentations first second
local notation "D" => decodedOutputs schedule hpath presentations first second

private theorem measurable_decode
    (bottom : Definition73BottomEndPhaseConfiguration d M) : Measurable (D bottom) := by
  exact (measurable_decodedOutputs (d := d) schedule hpath presentations first second).comp
    (g := fun input : Definition73BottomEndPhaseConfiguration d M × U =>
      decodedOutputs schedule hpath presentations first second input.1 input.2)
    (f := fun coordinates : U => (bottom, coordinates))
    (measurable_const.prodMk measurable_id)

/-- The actual strict reduced residual is a measurable embedding, with no
extra image, inverse or injectivity premise. -/
theorem measurableEmbedding_strictReducedResidual (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    MeasurableEmbedding ((S bottom).domRestrict (R epsilon bottom)) := by
  have measurableResidual : Measurable (R epsilon bottom) :=
    (measurable_reducedResidual_joint schedule hpath presentations first second epsilon).comp
      (g := fun input : Definition73BottomEndPhaseConfiguration d M × U =>
        reducedResidual schedule hpath presentations first second epsilon input.1 input.2)
      (f := fun coordinates : U => (bottom, coordinates))
      (measurable_const.prodMk measurable_id)
  have measurableStratum : MeasurableSet (S bottom) :=
    measurableSet_strictStratum schedule hpath presentations first second bottom
  refine ⟨Set.injOn_iff_injective.mp
    (injOn_reducedResidual schedule hpath presentations first second epsilon bottom),
    measurableResidual.comp measurable_subtype_coe, ?_⟩
  intro event measurableEvent
  have measurableOriginal : MeasurableSet ((Subtype.val : S bottom → U) '' event) :=
    (MeasurableEmbedding.subtype_coe measurableStratum).measurableSet_image.mpr measurableEvent
  have inclusion : (Subtype.val : S bottom → U) '' event ⊆ S bottom := by
    rintro coordinate ⟨point, _, rfl⟩
    exact point.property
  have image := measurableSet_reducedResidual_image schedule hpath presentations first second
    epsilon bottom ((Subtype.val : S bottom → U) '' event) measurableOriginal inclusion
  simpa only [Set.image_image, Set.domRestrict_def, Function.comp_def] using image

/-- Independent strict residual-Dirac pullback on the exact union carrier.
The original printed flux is retained, not replaced by a unit density. -/
def reducedDiracMeasure (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) : Measure U :=
  Measure.map (Subtype.val : S bottom → U)
    (((Measure.dirac (0 : U)).comap ((S bottom).domRestrict (R epsilon bottom))).withDensity
      (fun coordinate =>
        (definition73FixedBottomRadialJacobianProduct hpath presentations bottom
          (D bottom coordinate.val))⁻¹ *
        definition73FixedBottomPrintedFluxProduct hpath presentations epsilon bottom
          (D bottom coordinate.val)))

private theorem literalResidual_zero (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) (coordinate : U)
    (zero : R epsilon bottom coordinate = 0) :
    definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom
      (D bottom coordinate) = 0 := by
  rw [fullResidual_eq_insertReduced schedule hpath presentations first second epsilon bottom,
    zero, insertConsumedZero_zero]

private theorem density_eq_one (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) (coordinate : U)
    (strict : coordinate ∈ S bottom) (zero : R epsilon bottom coordinate = 0) :
    (definition73FixedBottomRadialJacobianProduct hpath presentations bottom
      (D bottom coordinate))⁻¹ *
      definition73FixedBottomPrintedFluxProduct hpath presentations epsilon bottom
        (D bottom coordinate) = 1 := by
  have literalZero := literalResidual_zero schedule hpath presentations first second
    epsilon bottom coordinate zero
  have contact (atom : M.Atom) :
      let incoming := (presentations atom).incomingPhasePair
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (bottom, D bottom coordinate)).1
      ‖incoming.1.1 - incoming.2.1 + (D bottom coordinate atom).2 •
        (incoming.1.2 - incoming.2.2)‖ = epsilon := by
    apply sub_eq_zero.mp
    exact congrArg (fun residual : M.Atom → Definition73LocalPhaseTimeOutput d =>
      (residual atom).2) literalZero
  have flux := definition73FixedBottomRadialJacobianProduct_eq_printedFluxProduct_of_contact
    hpath presentations epsilon bottom (D bottom coordinate) contact
  have positiveFinite := definition73FixedBottomRadialJacobianProduct_pos_ne_top
    hpath presentations bottom (D bottom coordinate) strict
  rw [← flux, ENNReal.inv_mul_cancel positiveFinite.1.ne' positiveFinite.2]

/-- At an actual strict reduced zero, the independently defined measure
is unit Dirac. This is a derived local case, not a global existence premise. -/
theorem reducedDiracMeasure_eq_dirac_of_residual (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) (coordinate : U)
    (strict : coordinate ∈ S bottom) (zero : R epsilon bottom coordinate = 0) :
    reducedDiracMeasure schedule hpath presentations first second epsilon bottom =
      Measure.dirac coordinate := by
  letI : MeasurableSingletonClass (PhasePoint d) := by infer_instance
  letI : MeasurableSingletonClass U := by infer_instance
  have embedded := measurableEmbedding_strictReducedResidual
    schedule hpath presentations first second epsilon bottom
  have mapped :
      (Measure.dirac (⟨coordinate, strict⟩ : S bottom)).map
        ((S bottom).domRestrict (R epsilon bottom)) = Measure.dirac (0 : U) := by
    rw [Measure.map_dirac' embedded.measurable]
    exact congrArg Measure.dirac zero
  have pulled : (Measure.dirac (0 : U)).comap ((S bottom).domRestrict (R epsilon bottom)) =
      Measure.dirac (⟨coordinate, strict⟩ : S bottom) := by
    rw [← mapped, embedded.comap_map]
  rw [reducedDiracMeasure, pulled, dirac_withDensity,
    Measure.map_smul _ measurable_subtype_coe.aemeasurable,
    Measure.map_dirac' measurable_subtype_coe]
  change ((definition73FixedBottomRadialJacobianProduct hpath presentations bottom
    (D bottom coordinate))⁻¹ * definition73FixedBottomPrintedFluxProduct
      hpath presentations epsilon bottom (D bottom coordinate)) •
        Measure.dirac coordinate = Measure.dirac coordinate
  rw [density_eq_one schedule hpath presentations first second epsilon bottom coordinate strict zero,
    one_smul]

/-- With no strict reduced zero, the independent comap and measure are
zero. Empty strata and targets reached only outside the strict set remain. -/
theorem reducedDiracMeasure_eq_zero_of_not_mem_image (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (absent : (0 : U) ∉ R epsilon bottom '' S bottom) :
    reducedDiracMeasure schedule hpath presentations first second epsilon bottom = 0 := by
  have embedded := measurableEmbedding_strictReducedResidual
    schedule hpath presentations first second epsilon bottom
  have notRange : (0 : U) ∉ Set.range ((S bottom).domRestrict (R epsilon bottom)) := by
    rintro ⟨coordinate, zero⟩
    exact absent ⟨coordinate.val, coordinate.property, zero⟩
  have pulled : (Measure.dirac (0 : U)).comap ((S bottom).domRestrict (R epsilon bottom)) = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [embedded.comap_apply, Set.image_univ]
    exact (dirac_eq_zero_iff_notMem embedded.measurableSet_range).mpr notRange
  simp only [reducedDiracMeasure, pulled, withDensity_zero_left, Measure.map_zero]

/-- The actual decoder sends the independent reduced residual-Dirac
measure to the existing ORIGINAL fixed-bottom residual-Dirac measure.
No solution, source equality or normalization hypothesis is supplied. -/
theorem map_reducedDiracMeasure_decodedOutputs (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    (reducedDiracMeasure schedule hpath presentations first second epsilon bottom).map
      (D bottom) = definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom := by
  by_cases existsZero : (0 : U) ∈ R epsilon bottom '' S bottom
  · obtain ⟨coordinate, strict, zero⟩ := existsZero
    have literalZero := literalResidual_zero schedule hpath presentations first second
      epsilon bottom coordinate zero
    have fullZero : (0 : M.Atom → Definition73LocalPhaseTimeOutput d) ∈
        definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom ''
          definition73FixedBottomPrintedStrictStratum hpath presentations bottom :=
      ⟨D bottom coordinate, strict, literalZero⟩
    have inverse := fullInverse_insert_reduced schedule hpath presentations first second
      epsilon bottom coordinate strict
    rw [zero, insertConsumedZero_zero] at inverse
    rw [reducedDiracMeasure_eq_dirac_of_residual schedule hpath presentations first second
      epsilon bottom coordinate strict zero,
      Measure.map_dirac' (measurable_decode schedule hpath presentations first second bottom),
      definition73FixedBottomResidualDiracMeasure_eq_if_literal_zero_mem_image
        schedule hpath presentations epsilon bottom, ite_eq_left fullZero, inverse]
  · have fullAbsent : (0 : M.Atom → Definition73LocalPhaseTimeOutput d) ∉
        definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom ''
          definition73FixedBottomPrintedStrictStratum hpath presentations bottom := by
      intro fullZero
      apply existsZero
      rw [image_strictStratum schedule hpath presentations first second epsilon bottom]
      change insertConsumedZero hpath presentations first second (0 : U) ∈
        definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom ''
          definition73FixedBottomPrintedStrictStratum hpath presentations bottom
      simpa only [insertConsumedZero_zero] using fullZero
    rw [reducedDiracMeasure_eq_zero_of_not_mem_image schedule hpath presentations first second
      epsilon bottom existsZero, Measure.map_zero,
      definition73FixedBottomResidualDiracMeasure_eq_if_literal_zero_mem_image
        schedule hpath presentations epsilon bottom, ite_eq_right fullAbsent]

/-- SAME joint nonnegative measurable test, at every original bottom.
Indicators are allowed directly; no continuity, compactness or L1 premise
is required, and infinite lower integrals are not truncated. -/
theorem lintegral_reducedDiracMeasure_jointTest (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    {Q : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ coordinate : U, Q (bottom, D bottom coordinate)
      ∂reducedDiracMeasure schedule hpath presentations first second epsilon bottom) =
      ∫⁻ outputs, Q (bottom, outputs)
        ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom := by
  have sectionMeasurable : Measurable (fun outputs => Q (bottom, outputs)) :=
    hQ.comp (measurable_const.prodMk measurable_id)
  rw [← map_reducedDiracMeasure_decodedOutputs schedule hpath presentations first second
    epsilon bottom]
  exact (MeasureTheory.lintegral_map sectionMeasurable
    (measurable_decode schedule hpath presentations first second bottom)).symm

end

end Boltzmann.Molecule.ActualUnionResidualDiracMeasure
