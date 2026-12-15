module

public import Boltzmann.Molecule.ActualTerminalResidualImage
public import Boltzmann.Molecule.Definition73AlmostEverywhereCompactResidualApproximation
public import Boltzmann.Molecule.Definition73LiteralResidualCompactBottomBound
public import Boltzmann.Molecule.Definition73JointCompactTestMeasurability
public import Boltzmann.Molecule.ActualResidualSliceJointMeasurability
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Common normalized profiles on the actual complete-tree residual slice

Locked paper: Definition 7.3, Remark 7.4 and Proposition 7.5, printed
pp. 64--67; Proposition 8.14, Remark 8.15 and Proposition 8.18, pp. 72--74.
Remove exactly the proved treeConsumedMask, keeping every complementary
ORIGINAL ordered vector coordinate and EVERY original signed scalar.
Empty atom and complement carriers are retained.

The SAME compact continuous original bottom/output Q is evaluated using
the existing full literal residual inverse and its original inverse
Jacobian times printed flux. Slice L1 is proved in its own native volume
by compact projection and the original compact-bottom bound; no ambient
AE or L1 assertion is restricted to the singular zero slice.

One genuine original-bottom-AE continuity set composes with exact zero
insertion. The compact nonnegative unit-mass native profile uses REAL
dilation raised to the finrank of TreeResidual, without rounding. Every
positive scale has L1 at EVERY bottom, a derived integrable majorant,
joint L1 and exact Fubini. Dominated convergence gives the original
fixed-bottom residual-Dirac pairing integrated over ALL original bottoms.

This is the direct tree-mask adaptation of UnionResidualSliceLimit.
No inverse, continuity, L1, majorant, source, alignment or limit premise is
added. Positive dimension and epsilon remain explicit. The result is the
analytic slice limit, not yet its printed-flux/source transport, a rough
indicator limit, unrestricted Delta, or full P8.18 domination.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalResidualSliceLimit

open Classical MeasureTheory Set Filter Bornology
open ActualProfileCutTree ActualTerminalResidualImage ActualTerminalScheduleCoordinates
open scoped Topology

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}

section Slice

variable (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)

local notation "R" => data.incidence.Atom → Definition73LocalPhaseTimeOutput d
local notation "C" => TreeResidual tree presentations d

instance treeResidual_isAddHaar :
    Measure.IsAddHaarMeasure (volume : Measure C) := by
  let V := RemainingCoordinate tree presentations
  letI : Fintype V := Fintype.ofFinite V
  letI : Measure.IsAddHaarMeasure (volume : Measure (PhasePoint d)) := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : Measure.IsAddHaarMeasure (volume : Measure (V → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.isAddHaarMeasure _
  letI : Measure.IsAddHaarMeasure (volume : Measure (data.incidence.Atom → ℝ)) := by
    rw [volume_pi]
    exact Measure.pi.isAddHaarMeasure _
  letI : SigmaFinite (volume : Measure (V → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (data.incidence.Atom → ℝ)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  change Measure.IsAddHaarMeasure
    ((volume : Measure (V → PhasePoint d)).prod (volume : Measure (data.incidence.Atom → ℝ)))
  exact Measure.prod.instIsAddHaarMeasure _ _

/-- Direct integrability in the complementary volume, not a restriction
of an ambient AE or L1 assertion. The bound is supplied internally by the
proved compact-bottom bound in the public theorem below. -/
private theorem integrable_inverse_slice
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (q : R → ℝ) (hq : Continuous q) (hcompact : HasCompactSupport q)
    (bound : ℝ)
    (bounded : ∀ residual : R,
      ‖definition73FixedBottomLiteralResidualCompactTest
        schedule wf.linePathWellFormed presentations epsilon bottom q residual‖ ≤ bound) :
    Integrable (fun complement : C =>
      definition73FixedBottomLiteralResidualCompactTest
        schedule wf.linePathWellFormed presentations epsilon bottom q
        (insertConsumedZero tree presentations complement))
      (volume : Measure C) := by
  letI : BorelSpace (Definition73LocalPhaseTimeOutput d) := by
    change BorelSpace (((Position d × Velocity d) × (Position d × Velocity d)) × ℝ)
    infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  letI : IsFiniteMeasureOnCompacts (volume : Measure (PhasePoint d)) := by infer_instance
  letI : IsFiniteMeasureOnCompacts (volume : Measure C) := by infer_instance
  let coordinates := definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
    schedule wf.linePathWellFormed presentations epsilon bottom
  let density := fun outputs : R =>
    ((definition73FixedBottomRadialJacobianProduct wf.linePathWellFormed presentations bottom outputs)⁻¹ *
      definition73FixedBottomPrintedFluxProduct
        wf.linePathWellFormed presentations epsilon bottom outputs).toReal
  let test := definition73FixedBottomLiteralResidualCompactTest
    schedule wf.linePathWellFormed presentations epsilon bottom q
  let slice := fun complement : C =>
    test (insertConsumedZero tree presentations complement)
  have composed : ContinuousOn (fun residual : R =>
      density (coordinates.symm residual) * q (coordinates.symm residual))
      coordinates.target :=
    ((continuousOn_definition73FixedBottomFluxRatio_toReal
      wf.linePathWellFormed presentations hepsilon bottom).mul hq.continuousOn).comp
        coordinates.continuousOn_invFun coordinates.mapsTo_symm
  have testMeasurable : Measurable test := by
    change Measurable (fun residual : R =>
      if residual ∈ coordinates.target then
        density (coordinates.symm residual) * q (coordinates.symm residual) else 0)
    exact composed.measurable_piecewise continuous_const.continuousOn
      coordinates.open_target.measurableSet
  have sliceMeasurable : Measurable slice :=
    testMeasurable.comp
      (continuous_insertConsumedZero (d := d) tree presentations).measurable
  let compactSet : Set C := (fun outputs : R =>
    projectResidual tree presentations
      (definition73FixedBottomLiteralPrintedResidual wf.linePathWellFormed presentations epsilon bottom outputs)) ''
        tsupport q
  have compactImage : IsCompact compactSet :=
    hcompact.isCompact.image
      ((continuous_projectResidual tree presentations).comp
        (continuous_definition73FixedBottomLiteralPrintedResidual
          wf.linePathWellFormed presentations epsilon bottom))
  have supportImage : Function.support slice ⊆ compactSet := by
    intro complement nonzero
    change (if insertConsumedZero tree presentations complement ∈ coordinates.target then
      density (coordinates.symm (insertConsumedZero tree presentations complement)) *
        q (coordinates.symm (insertConsumedZero tree presentations complement))
      else 0) ≠ 0 at nonzero
    by_cases member : insertConsumedZero tree presentations complement ∈ coordinates.target
    · rw [ite_eq_left member] at nonzero
      refine ⟨coordinates.symm (insertConsumedZero tree presentations complement),
        subset_tsupport q (mul_ne_zero_iff.mp nonzero).2, ?_⟩
      change projectResidual tree presentations
        (coordinates (coordinates.symm
          (insertConsumedZero tree presentations complement))) = complement
      rw [coordinates.right_inv member, projectResidual_insertConsumedZero]
    · exact False.elim (nonzero (by rw [ite_eq_right member]))
  have onCompact : IntegrableOn slice compactSet (volume : Measure C) :=
    IntegrableOn.of_bound compactImage.measure_lt_top sliceMeasurable.aestronglyMeasurable
      bound (Filter.Eventually.of_forall fun complement =>
        bounded (insertConsumedZero tree presentations complement))
  exact (integrableOn_iff_integrable_of_support_subset supportImage).mp onCompact

/-- The normalized complementary profiles converge on the genuine
bottom-AE set, with every-bottom positive-scale L1 and one derived
original-bottom-integrable bound. The target is the SAME Q integrated
against the existing actual fixed-bottom residual-Dirac measure. -/
theorem exists_bound_and_ae_tendsto_treeResidual
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : (Definition73BottomEndPhaseConfiguration d data.incidence × R) → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (profile : C → ℝ) (hprofile : ∀ residual, 0 ≤ profile residual)
    (hprofileCompact : HasCompactSupport profile)
    (hprofileOne : ∫ residual : C, profile residual ∂volume = 1) :
    let sliceTest := fun (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) (complement : C) =>
      definition73FixedBottomLiteralResidualCompactTest
        schedule wf.linePathWellFormed presentations epsilon bottom (fun outputs => Q (bottom, outputs))
        (insertConsumedZero tree presentations complement)
    let kernel := fun (scale : ℝ) (complement : C) =>
      scale ^ Module.finrank ℝ C * profile (scale • complement)
    ∃ bound : ℝ, 0 ≤ bound ∧
      Integrable ((Prod.fst '' tsupport Q).indicator (fun _ => bound))
        (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) ∧
      (∀ (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) (scale : ℝ), 0 < scale →
        Integrable (fun complement : C => kernel scale complement * sliceTest bottom complement)
          (volume : Measure C) ∧
        ‖∫ complement : C, kernel scale complement * sliceTest bottom complement ∂volume‖ ≤
          (Prod.fst '' tsupport Q).indicator (fun _ => bound) bottom) ∧
      ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d data.incidence ∂volume,
        Tendsto (fun scale : ℝ =>
          ∫ complement : C, kernel scale complement * sliceTest bottom complement ∂volume)
          atTop (𝓝 (∫ outputs : R, Q (bottom, outputs)
            ∂definition73FixedBottomResidualDiracMeasure wf.linePathWellFormed presentations epsilon bottom)) := by
  intro sliceTest kernel
  letI : BorelSpace (Definition73LocalPhaseTimeOutput d) := by
    change BorelSpace (((Position d × Velocity d) × (Position d × Velocity d)) × ℝ)
    infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  letI : Measure.IsAddHaarMeasure (volume : Measure C) := by infer_instance
  obtain ⟨bound, nonnegative, testBound, integrableBound⟩ :=
    exists_integrable_compactBottomBound_definition73LiteralResidualCompactTest
      schedule wf.linePathWellFormed presentations hepsilon Q hQ hcompact
  have sliceIntegrable (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
      Integrable (sliceTest bottom) (volume : Measure C) := by
    have sectionTest := continuous_hasCompactSupport_definition73JointCompactTest_section
      Q hQ hcompact bottom
    exact integrable_inverse_slice tree schedule presentations hepsilon bottom
      (fun outputs => Q (bottom, outputs)) sectionTest.1 sectionTest.2
      ((Prod.fst '' tsupport Q).indicator (fun _ => bound) bottom) (testBound bottom)
  have sliceBound (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) (complement : C) :
      ‖sliceTest bottom complement‖ ≤
        (Prod.fst '' tsupport Q).indicator (fun _ => bound) bottom :=
    testBound bottom (insertConsumedZero tree presentations complement)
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
      schedule wf.linePathWellFormed presentations hd hepsilon] with bottom continuousAtZero
    have sectionTest := continuous_hasCompactSupport_definition73JointCompactTest_section
      Q hQ hcompact bottom
    have testContinuous : ContinuousAt
        (definition73FixedBottomLiteralResidualCompactTest
          schedule wf.linePathWellFormed presentations epsilon bottom (fun outputs => Q (bottom, outputs)))
        (insertConsumedZero tree presentations (0 : C)) := by
      rw [insertConsumedZero_zero]
      exact continuousAtZero (fun outputs => Q (bottom, outputs)) sectionTest.1 sectionTest.2
    have sliceContinuous : ContinuousAt (sliceTest bottom) 0 :=
      testContinuous.comp
        (continuous_insertConsumedZero (d := d) tree presentations).continuousAt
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
        ∂definition73FixedBottomResidualDiracMeasure wf.linePathWellFormed presentations epsilon bottom := by
      change definition73FixedBottomLiteralResidualCompactTest
        schedule wf.linePathWellFormed presentations epsilon bottom (fun outputs => Q (bottom, outputs))
          (insertConsumedZero tree presentations (0 : C)) = _
      rw [insertConsumedZero_zero]
      exact definition73FixedBottomLiteralResidualCompactTest_zero_eq_integral
        schedule wf.linePathWellFormed presentations epsilon bottom (fun outputs => Q (bottom, outputs))
    rwa [value] at approximate

end Slice

local notation "B" => Definition73BottomEndPhaseConfiguration d data.incidence
local notation "R" => data.incidence.Atom → Definition73LocalPhaseTimeOutput d

/-- Positive-scale joint L1 and exact Fubini precede the bottom-integrated
limit. Both the iterated and joint native complementary-volume integrals
converge to the SAME original fixed-bottom residual-Dirac pairing. -/
theorem integrable_and_tendsto_joint_treeResidual
    (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : B × R → ℝ) (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (profile : TreeResidual tree presentations d → ℝ)
    (hprofile : ∀ residual, 0 ≤ profile residual)
    (hprofileCompact : HasCompactSupport profile)
    (hprofileOne : ∫ residual : TreeResidual tree presentations d,
      profile residual ∂volume = 1) :
    let C := TreeResidual tree presentations d
    let sliceTest := fun (bottom : B) (complement : C) =>
      definition73FixedBottomLiteralResidualCompactTest
        schedule wf.linePathWellFormed presentations epsilon bottom (fun outputs => Q (bottom, outputs))
        (insertConsumedZero tree presentations complement)
    let kernel := fun (scale : ℝ) (complement : C) =>
      scale ^ Module.finrank ℝ C * profile (scale • complement)
    let integrand := fun (scale : ℝ) (input : B × C) =>
      kernel scale input.2 * sliceTest input.1 input.2
    (∀ scale : ℝ, 0 < scale →
      Integrable (integrand scale) ((volume : Measure B).prod (volume : Measure C)) ∧
      (∀ bottom : B, Integrable (fun complement : C => integrand scale (bottom, complement))
        (volume : Measure C)) ∧
      Integrable (fun bottom : B => ∫ complement : C,
        integrand scale (bottom, complement) ∂volume) (volume : Measure B) ∧
      (∫ input : B × C, integrand scale input
        ∂((volume : Measure B).prod (volume : Measure C))) =
          ∫ bottom : B, ∫ complement : C, integrand scale (bottom, complement) ∂volume) ∧
    Tendsto (fun scale : ℝ =>
      ∫ bottom : B, ∫ complement : C, integrand scale (bottom, complement) ∂volume)
      atTop (𝓝 (∫ bottom : B, ∫ outputs : R, Q (bottom, outputs)
        ∂definition73FixedBottomResidualDiracMeasure wf.linePathWellFormed presentations epsilon bottom)) ∧
    Tendsto (fun scale : ℝ => ∫ input : B × C, integrand scale input
      ∂((volume : Measure B).prod (volume : Measure C)))
      atTop (𝓝 (∫ bottom : B, ∫ outputs : R, Q (bottom, outputs)
        ∂definition73FixedBottomResidualDiracMeasure wf.linePathWellFormed presentations epsilon bottom)) := by
  intro C sliceTest kernel integrand
  letI : BorelSpace (Definition73LocalPhaseTimeOutput d) := by
    change BorelSpace (((Position d × Velocity d) × (Position d × Velocity d)) × ℝ)
    infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  letI : SigmaFinite (volume : Measure B) := by infer_instance
  letI : SigmaFinite (volume : Measure C) := by infer_instance
  letI : Measure.IsAddHaarMeasure (volume : Measure C) := by infer_instance
  have sliceMeasurable : Measurable (fun input : B × C => sliceTest input.1 input.2) :=
    (ActualResidualSliceJointMeasurability.measurable_inverseTest_joint
      schedule wf.linePathWellFormed presentations epsilon Q hQ.measurable).comp
      (f := fun input : B × C =>
        (input.1, insertConsumedZero tree presentations input.2))
      (measurable_fst.prodMk
        ((continuous_insertConsumedZero (d := d) tree presentations).measurable.comp
          measurable_snd))
  have profileIntegrable : Integrable profile (volume : Measure C) :=
    integrable_of_integral_eq_one hprofileOne
  have kernelIntegrable (scale : ℝ) (positive : 0 < scale) :
      Integrable (kernel scale) (volume : Measure C) :=
    (profileIntegrable.comp_smul positive.ne').const_mul _
  have kernelNonnegative (scale : ℝ) (positive : 0 < scale) (complement : C) :
      0 ≤ kernel scale complement :=
    mul_nonneg (pow_nonneg positive.le _) (hprofile _)
  have jointMeasurable (scale : ℝ) (positive : 0 < scale) :
      AEStronglyMeasurable (integrand scale)
        ((volume : Measure B).prod (volume : Measure C)) := by
    let representative := profileIntegrable.aestronglyMeasurable.mk profile
    have representativeMeasurable : Measurable representative :=
      profileIntegrable.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have scaledAgreement :
        (fun complement : C => profile (scale • complement)) =ᵐ[volume]
          (fun complement => representative (scale • complement)) :=
      (Measure.quasiMeasurePreserving_smul (volume : Measure C) positive.ne').ae_eq_comp
        profileIntegrable.aestronglyMeasurable.ae_eq_mk
    have liftedAgreement :
        (fun input : B × C => profile (scale • input.2))
          =ᵐ[(volume : Measure B).prod (volume : Measure C)]
        (fun input => representative (scale • input.2)) :=
      (Measure.quasiMeasurePreserving_snd
        (μ := (volume : Measure B)) (ν := (volume : Measure C))).ae_eq_comp scaledAgreement
    let representativeIntegrand := fun input : B × C =>
      (scale ^ Module.finrank ℝ C * representative (scale • input.2)) *
        sliceTest input.1 input.2
    have scaledProjection : Measurable (fun input : B × C => scale • input.2) :=
      (Measure.quasiMeasurePreserving_smul (volume : Measure C) positive.ne').measurable.comp
        measurable_snd
    have scaledRepresentative : Measurable
        (fun input : B × C => representative (scale • input.2)) :=
      representativeMeasurable.comp scaledProjection
    have representativeJoint : Measurable representativeIntegrand :=
      ((measurable_const : Measurable
        (fun _ : B × C => scale ^ Module.finrank ℝ C)).mul scaledRepresentative).mul
          sliceMeasurable
    apply representativeJoint.stronglyMeasurable.aestronglyMeasurable.congr
    filter_upwards [liftedAgreement] with input agreement
    change (scale ^ Module.finrank ℝ C * representative (scale • input.2)) *
        sliceTest input.1 input.2 =
      (scale ^ Module.finrank ℝ C * profile (scale • input.2)) * sliceTest input.1 input.2
    rw [agreement]
  obtain ⟨pointwiseBound, _pointwiseNonnegative, pointwiseControl, pointwiseIntegrable⟩ :=
    exists_integrable_compactBottomBound_definition73LiteralResidualCompactTest
      schedule wf.linePathWellFormed presentations hepsilon Q hQ hcompact
  have jointIntegrable (scale : ℝ) (positive : 0 < scale) :
      Integrable (integrand scale) ((volume : Measure B).prod (volume : Measure C)) := by
    have majorantIntegrable : Integrable (fun input : B × C =>
        (Prod.fst '' tsupport Q).indicator (fun _ => pointwiseBound) input.1 *
          kernel scale input.2) ((volume : Measure B).prod (volume : Measure C)) :=
      pointwiseIntegrable.mul_prod (kernelIntegrable scale positive)
    refine Integrable.mono' (f := integrand scale) majorantIntegrable
      (jointMeasurable scale positive) ?_
    apply Filter.Eventually.of_forall
    intro input
    change ‖kernel scale input.2 * sliceTest input.1 input.2‖ ≤
      (Prod.fst '' tsupport Q).indicator (fun _ => pointwiseBound) input.1 * kernel scale input.2
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (kernelNonnegative scale positive input.2)]
    have bound : ‖sliceTest input.1 input.2‖ ≤
        (Prod.fst '' tsupport Q).indicator (fun _ => pointwiseBound) input.1 :=
      pointwiseControl input.1 (insertConsumedZero tree presentations input.2)
    exact (mul_le_mul_of_nonneg_left bound
      (kernelNonnegative scale positive input.2)).trans_eq (mul_comm _ _)
  obtain ⟨bound, _nonnegative, integrableBound, fiberFacts, convergence⟩ :=
    exists_bound_and_ae_tendsto_treeResidual
      tree schedule presentations hd hepsilon Q hQ hcompact
        profile hprofile hprofileCompact hprofileOne
  have iteratedConverges : Tendsto (fun scale : ℝ =>
      ∫ bottom : B, ∫ complement : C, integrand scale (bottom, complement) ∂volume)
      atTop (𝓝 (∫ bottom : B, ∫ outputs : R, Q (bottom, outputs)
        ∂definition73FixedBottomResidualDiracMeasure wf.linePathWellFormed presentations epsilon bottom)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      ((Prod.fst '' tsupport Q).indicator (fun _ => bound))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positive
      exact (jointIntegrable scale positive).integral_prod_left.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positive
      exact Filter.Eventually.of_forall fun bottom : B => (fiberFacts bottom scale positive).2
    · exact integrableBound
    · exact convergence
  refine ⟨?_, iteratedConverges, ?_⟩
  · intro scale positive
    exact ⟨jointIntegrable scale positive,
      fun bottom => (fiberFacts bottom scale positive).1,
      (jointIntegrable scale positive).integral_prod_left,
      integral_prod (integrand scale) (jointIntegrable scale positive)⟩
  · have eventuallyFubini :
        (fun scale : ℝ => ∫ input : B × C, integrand scale input
          ∂((volume : Measure B).prod (volume : Measure C))) =ᶠ[atTop]
        (fun scale : ℝ => ∫ bottom : B, ∫ complement : C,
          integrand scale (bottom, complement) ∂volume) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positive
      exact integral_prod (integrand scale) (jointIntegrable scale positive)
    exact (tendsto_congr' eventuallyFubini).mpr iteratedConverges

end

end Boltzmann.Molecule.ActualTerminalResidualSliceLimit
