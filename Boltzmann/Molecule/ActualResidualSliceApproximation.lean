module

public import Boltzmann.Molecule.ActualConsumedResidualSlice
public import Boltzmann.Molecule.Definition73AlmostEverywhereCompactResidualApproximation
public import Boltzmann.Molecule.Definition73LiteralResidualCompactBottomBound
public import Boltzmann.Molecule.Definition73JointCompactTestMeasurability

/-!
# Approximation on the actual complementary residual slice

Locked paper: Definition 7.3, Remark 7.4 and Proposition 7.5, printed
pp. 64--67; Proposition 8.14 and Remark 8.15, printed pp. 72--74.
Only the actual consumed O-vector coordinates are inserted as zero; every
other original vector residual and every scalar radial residual remain.
The test is the EXISTING weighted inverse test of the SAME compact
continuous original bottom/output Q, with its printed flux counted once.

Slice integrability is proved directly: its support lies in the compact
projection of the forward image of the original test support, and the
existing pointwise all-residual bound controls it. Ambient L1 is never
restricted to a lower-dimensional slice. The actual bottom-AE continuity
at zero composes with zero insertion, and the standard normalized-profile
approximation theorem gives the existing residual-Dirac value.

A single original-bottom-integrable bound controls every positive scale,
and weighted slice integrability holds at every bottom. No caller-supplied
inverse continuity, majorant, L1, or limit is used. The conclusion is a
bottom-AE inverse-test slice limit, NOT a hybrid vector/history measure
identity, a bottom-integral interchange, or an unrestricted Delta claim.
Positive dimension/epsilon and compact continuous Q are explicit. Empty
atom and complementary vector carriers remain included.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualResidualSliceApproximation

open Classical MeasureTheory Set Filter Bornology
open ActualConsumedResidualSlice
open scoped Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)

local notation "R" => M.Atom → Definition73LocalPhaseTimeOutput d
local notation "C" => ComplementResidual hpath presentations selection d

instance complementResidual_isAddHaar :
    Measure.IsAddHaarMeasure (volume : Measure C) := by
  let V := {coordinate : M.Atom × Bool //
    coordinate ∉ ActualMaskedBranchRemainder.actualConsumedMask hpath presentations selection}
  letI : Fintype V := Fintype.ofFinite V
  letI : Measure.IsAddHaarMeasure (volume : Measure (PhasePoint d)) := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : Measure.IsAddHaarMeasure (volume : Measure (V → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.isAddHaarMeasure _
  letI : Measure.IsAddHaarMeasure (volume : Measure (M.Atom → ℝ)) := by
    rw [volume_pi]
    exact Measure.pi.isAddHaarMeasure _
  letI : SigmaFinite (volume : Measure (V → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (M.Atom → ℝ)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  change Measure.IsAddHaarMeasure
    ((volume : Measure (V → PhasePoint d)).prod (volume : Measure (M.Atom → ℝ)))
  exact Measure.prod.instIsAddHaarMeasure _ _

private theorem continuous_projectResidual :
    Continuous (projectResidual (d := d) hpath presentations selection) := by
  apply Continuous.prodMk
  · apply continuous_pi
    rintro ⟨⟨atom, branch⟩, _⟩
    cases branch
    · change Continuous (fun residual : R => (residual atom).1.1)
      exact (continuous_apply atom).fst.fst
    · change Continuous (fun residual : R => (residual atom).1.2)
      exact (continuous_apply atom).fst.snd
  · apply continuous_pi
    intro atom
    exact (continuous_apply atom).snd

/-- Direct integrability in the complementary volume, not a restriction
of an ambient AE or L1 assertion. The bound is supplied internally by the
proved compact-bottom bound in the public theorem below. -/
private theorem integrable_inverse_slice
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (q : R → ℝ) (hq : Continuous q) (hcompact : HasCompactSupport q)
    (bound : ℝ)
    (bounded : ∀ residual : R,
      ‖definition73FixedBottomLiteralResidualCompactTest
        schedule hpath presentations epsilon bottom q residual‖ ≤ bound) :
    Integrable (fun complement : C =>
      definition73FixedBottomLiteralResidualCompactTest
        schedule hpath presentations epsilon bottom q
        (insertConsumedZero hpath presentations selection complement))
      (volume : Measure C) := by
  letI : BorelSpace (Definition73LocalPhaseTimeOutput d) := by
    change BorelSpace (((Position d × Velocity d) × (Position d × Velocity d)) × ℝ)
    infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  letI : IsFiniteMeasureOnCompacts (volume : Measure (PhasePoint d)) := by infer_instance
  letI : IsFiniteMeasureOnCompacts (volume : Measure C) := by infer_instance
  let coordinates := definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
    schedule hpath presentations epsilon bottom
  let density := fun outputs : R =>
    ((definition73FixedBottomRadialJacobianProduct hpath presentations bottom outputs)⁻¹ *
      definition73FixedBottomPrintedFluxProduct
        hpath presentations epsilon bottom outputs).toReal
  let test := definition73FixedBottomLiteralResidualCompactTest
    schedule hpath presentations epsilon bottom q
  let slice := fun complement : C =>
    test (insertConsumedZero hpath presentations selection complement)
  have composed : ContinuousOn (fun residual : R =>
      density (coordinates.symm residual) * q (coordinates.symm residual))
      coordinates.target :=
    ((continuousOn_definition73FixedBottomFluxRatio_toReal
      hpath presentations hepsilon bottom).mul hq.continuousOn).comp
        coordinates.continuousOn_invFun coordinates.mapsTo_symm
  have testMeasurable : Measurable test := by
    change Measurable (fun residual : R =>
      if residual ∈ coordinates.target then
        density (coordinates.symm residual) * q (coordinates.symm residual) else 0)
    exact composed.measurable_piecewise continuous_const.continuousOn
      coordinates.open_target.measurableSet
  have sliceMeasurable : Measurable slice :=
    testMeasurable.comp
      (continuous_insertConsumedZero (d := d) hpath presentations selection).measurable
  let compactSet : Set C := (fun outputs : R =>
    projectResidual hpath presentations selection
      (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom outputs)) ''
        tsupport q
  have compactImage : IsCompact compactSet :=
    hcompact.isCompact.image
      ((continuous_projectResidual hpath presentations selection).comp
        (continuous_definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon bottom))
  have supportImage : Function.support slice ⊆ compactSet := by
    intro complement nonzero
    change (if insertConsumedZero hpath presentations selection complement ∈ coordinates.target then
      density (coordinates.symm (insertConsumedZero hpath presentations selection complement)) *
        q (coordinates.symm (insertConsumedZero hpath presentations selection complement))
      else 0) ≠ 0 at nonzero
    by_cases member : insertConsumedZero hpath presentations selection complement ∈ coordinates.target
    · rw [ite_eq_left member] at nonzero
      refine ⟨coordinates.symm (insertConsumedZero hpath presentations selection complement),
        subset_tsupport q (mul_ne_zero_iff.mp nonzero).2, ?_⟩
      change projectResidual hpath presentations selection
        (coordinates (coordinates.symm
          (insertConsumedZero hpath presentations selection complement))) = complement
      rw [coordinates.right_inv member, projectResidual_insertConsumedZero]
    · exact False.elim (nonzero (by rw [ite_eq_right member]))
  have onCompact : IntegrableOn slice compactSet (volume : Measure C) :=
    IntegrableOn.of_bound compactImage.measure_lt_top sliceMeasurable.aestronglyMeasurable
      bound (Filter.Eventually.of_forall fun complement =>
        bounded (insertConsumedZero hpath presentations selection complement))
  exact (integrableOn_iff_integrable_of_support_subset supportImage).mp onCompact

/-- The normalized complementary profiles converge on the genuine
bottom-AE set, with every-bottom positive-scale L1 and one derived
original-bottom-integrable bound. The target is the SAME Q integrated
against the existing actual fixed-bottom residual-Dirac measure. -/
theorem exists_bound_and_ae_tendsto_complementResidual
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : (Definition73BottomEndPhaseConfiguration d M × R) → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (profile : C → ℝ) (hprofile : ∀ residual, 0 ≤ profile residual)
    (hprofileCompact : HasCompactSupport profile)
    (hprofileOne : ∫ residual : C, profile residual ∂volume = 1) :
    let sliceTest := fun (bottom : Definition73BottomEndPhaseConfiguration d M) (complement : C) =>
      definition73FixedBottomLiteralResidualCompactTest
        schedule hpath presentations epsilon bottom (fun outputs => Q (bottom, outputs))
        (insertConsumedZero hpath presentations selection complement)
    let kernel := fun (scale : ℝ) (complement : C) =>
      scale ^ Module.finrank ℝ C * profile (scale • complement)
    ∃ bound : ℝ, 0 ≤ bound ∧
      Integrable ((Prod.fst '' tsupport Q).indicator (fun _ => bound))
        (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) ∧
      (∀ (bottom : Definition73BottomEndPhaseConfiguration d M) (scale : ℝ), 0 < scale →
        Integrable (fun complement : C => kernel scale complement * sliceTest bottom complement)
          (volume : Measure C) ∧
        ‖∫ complement : C, kernel scale complement * sliceTest bottom complement ∂volume‖ ≤
          (Prod.fst '' tsupport Q).indicator (fun _ => bound) bottom) ∧
      ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d M ∂volume,
        Tendsto (fun scale : ℝ =>
          ∫ complement : C, kernel scale complement * sliceTest bottom complement ∂volume)
          atTop (𝓝 (∫ outputs : R, Q (bottom, outputs)
            ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom)) := by
  intro sliceTest kernel
  letI : BorelSpace (Definition73LocalPhaseTimeOutput d) := by
    change BorelSpace (((Position d × Velocity d) × (Position d × Velocity d)) × ℝ)
    infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  letI : Measure.IsAddHaarMeasure (volume : Measure C) := by infer_instance
  obtain ⟨bound, nonnegative, testBound, integrableBound⟩ :=
    exists_integrable_compactBottomBound_definition73LiteralResidualCompactTest
      schedule hpath presentations hepsilon Q hQ hcompact
  have sliceIntegrable (bottom : Definition73BottomEndPhaseConfiguration d M) :
      Integrable (sliceTest bottom) (volume : Measure C) := by
    have sectionTest := continuous_hasCompactSupport_definition73JointCompactTest_section
      Q hQ hcompact bottom
    exact integrable_inverse_slice schedule hpath presentations selection hepsilon bottom
      (fun outputs => Q (bottom, outputs)) sectionTest.1 sectionTest.2
      ((Prod.fst '' tsupport Q).indicator (fun _ => bound) bottom) (testBound bottom)
  have sliceBound (bottom : Definition73BottomEndPhaseConfiguration d M) (complement : C) :
      ‖sliceTest bottom complement‖ ≤
        (Prod.fst '' tsupport Q).indicator (fun _ => bound) bottom :=
    testBound bottom (insertConsumedZero hpath presentations selection complement)
  refine ⟨bound, nonnegative, integrableBound, ?_, ?_⟩
  · intro bottom scale hscale
    have kernelNonnegative : ∀ complement : C, 0 ≤ kernel scale complement := fun complement =>
      mul_nonneg (pow_nonneg hscale.le _) (hprofile _)
    have kernelIntegrable : Integrable (kernel scale) (volume : Measure C) :=
      ((integrable_of_integral_eq_one hprofileOne).comp_smul hscale.ne').const_mul _
    have kernelOne : (∫ complement : C, kernel scale complement ∂volume) = 1 := by
      change (∫ complement : C,
        scale ^ Module.finrank ℝ C * profile (scale • complement) ∂volume) = 1
      rw [integral_const_mul,
        Measure.integral_comp_smul_of_nonneg (volume : Measure C) profile scale (hR := hscale.le),
        hprofileOne, smul_eq_mul, mul_one, mul_inv_cancel₀ (pow_ne_zero _ hscale.ne')]
    refine ⟨kernelIntegrable.mul_bdd (sliceIntegrable bottom).aestronglyMeasurable
      (Filter.Eventually.of_forall (sliceBound bottom)), ?_⟩
    have integralBound :
        ‖∫ complement : C, kernel scale complement * sliceTest bottom complement ∂volume‖ ≤
          ∫ complement : C, kernel scale complement *
            (Prod.fst '' tsupport Q).indicator (fun _ => bound) bottom ∂volume := by
      apply norm_integral_le_of_norm_le
        (kernelIntegrable.mul_const ((Prod.fst '' tsupport Q).indicator (fun _ => bound) bottom))
      exact Filter.Eventually.of_forall fun complement : C => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (kernelNonnegative complement)]
        exact mul_le_mul_of_nonneg_left (sliceBound bottom complement)
          (kernelNonnegative complement)
    simpa only [integral_mul_const, kernelOne, one_mul] using integralBound
  · filter_upwards [ae_continuousAt_definition73LiteralResidualCompactTest_zero
      schedule hpath presentations hd hepsilon] with bottom continuousAtZero
    have sectionTest := continuous_hasCompactSupport_definition73JointCompactTest_section
      Q hQ hcompact bottom
    have testContinuous : ContinuousAt
        (definition73FixedBottomLiteralResidualCompactTest
          schedule hpath presentations epsilon bottom (fun outputs => Q (bottom, outputs)))
        (insertConsumedZero hpath presentations selection (0 : C)) := by
      rw [insertConsumedZero_zero]
      exact continuousAtZero (fun outputs => Q (bottom, outputs)) sectionTest.1 sectionTest.2
    have sliceContinuous : ContinuousAt (sliceTest bottom) 0 :=
      testContinuous.comp
        (continuous_insertConsumedZero (d := d) hpath presentations selection).continuousAt
    have compactDecay : HasCompactSupport
        (fun complement : C => ‖complement‖ ^ Module.finrank ℝ C * profile complement) :=
      hprofileCompact.mul_left
    have decay : Tendsto
        (fun complement : C => ‖complement‖ ^ Module.finrank ℝ C * profile complement)
        (cobounded C) (𝓝 0) := by
      simpa only [Metric.cobounded_eq_cocompact] using compactDecay.is_zero_at_infty
    have approximate : Tendsto (fun scale : ℝ =>
        ∫ complement : C, kernel scale complement * sliceTest bottom complement ∂volume)
        atTop (𝓝 (sliceTest bottom 0)) := by
      simpa only [smul_eq_mul] using
        (tendsto_integral_comp_smul_smul_of_integrable hprofile hprofileOne decay
          (sliceIntegrable bottom) sliceContinuous)
    have value : sliceTest bottom 0 = ∫ outputs : R, Q (bottom, outputs)
        ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom := by
      change definition73FixedBottomLiteralResidualCompactTest
        schedule hpath presentations epsilon bottom (fun outputs => Q (bottom, outputs))
          (insertConsumedZero hpath presentations selection (0 : C)) = _
      rw [insertConsumedZero_zero]
      exact definition73FixedBottomLiteralResidualCompactTest_zero_eq_integral
        schedule hpath presentations epsilon bottom (fun outputs => Q (bottom, outputs))
    rwa [value] at approximate

end

end Boltzmann.Molecule.ActualResidualSliceApproximation
