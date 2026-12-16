module

public import Boltzmann.Main.Section14ActualFullSourceSignedClassResidualJointReadback
public import Boltzmann.Main.Section14ActualMixedAbsoluteJointBound

/-!
# The positive-atom subleading slice's absolute whole-Q bound

The original full/no-link class selector keeps genuine atoms and excludes
the frozen leading qualification of the actual fixed-root paper boundary.
Each native permutation keeps its own original actual source and mask.
The published slot and class signed readbacks, together with paper-row L1,
recover the native class integral as its original finite orbit average.
No native-slot L1 or constancy is assumed or re-proved here.

The published absolute bound pays every slot with the same original root
test and complete Q on the original strict time domain. Only this common
nonnegative majorant is averaged: its true permutation cardinality cancels
the printed q! once. The original epsilon factor remains outside once.
The resulting finite class sum supplies whole-Q domination with constant
one, before any Gaussian, flux, subleading rate or Bol budget is paid.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualFullSourceSubleadingWholeQBudget

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Section5ActualAE.Topological
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open Section14ActualPaperRowIntegrability Section14ActualLeadingFullSourceBridge
open Section14ActualFullSourceSignedClassResidualJointReadback
open Section14ActualFullSourceSignedResidualJointReadback
open Section14ActualFullSourceLeadingResidualJointMajorant Section14ActualMixedAbsoluteJointBound
open scoped BigOperators ENNReal

noncomputable section

private theorem restore_average {I : Type*} [Fintype I]
    (nativeClass paperAverage : ℝ) (native paper joint : I → ℝ) (scale denominator : ℝ)
    (classRead : nativeClass - paperAverage = (scale / denominator) * ∑ index, joint index)
    (paperRead : paperAverage = (∑ index, paper index) / denominator)
    (slotRead : ∀ index, native index - paper index = scale * joint index) :
    nativeClass = (∑ index, native index) / denominator := by
  have summed : (∑ index, native index) - (∑ index, paper index) = scale * ∑ index, joint index := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [slotRead]
    rw [← Finset.mul_sum]
  calc
    nativeClass = (nativeClass - paperAverage) + paperAverage := by ring
    _ = (scale / denominator) * (∑ index, joint index) + (∑ index, paper index) / denominator :=
      by rw [classRead, paperRead]
    _ = (scale * (∑ index, joint index) + (∑ index, paper index)) / denominator := by ring
    _ = (∑ index, native index) / denominator := by rw [← summed]; ring

private theorem average_abs_le {I : Type*} [Fintype I]
    (native : I → ℝ) (mass : I → ℝ≥0∞) (denominator : ℝ)
    (positive : 0 < denominator) (slotBound : ∀ index, ENNReal.ofReal |native index| ≤ mass index) :
    ENNReal.ofReal |(∑ index, native index) / denominator| ≤
      (∑ index, mass index) / ENNReal.ofReal denominator := by
  rw [abs_div, abs_of_pos positive, ENNReal.ofReal_div_of_pos positive]
  apply ENNReal.div_le_div_right
  exact (show ENNReal.ofReal |∑ index, native index| ≤ ∑ index, ENNReal.ofReal |native index| from by
    simpa only [Real.enorm_eq_ofReal_abs] using (enorm_sum_le Finset.univ native)).trans
    (Finset.sum_le_sum (fun index _ => slotBound index))

private def originalWholeQMass {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (s : Set (PhasePoint d)) : ℝ≥0∞ :=
  ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data epsilon) *
    ∫⁻ state, ENNReal.ofReal (actualMixedOrbitAbsoluteRootInput M tau g s state)
      ∂(schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).restrict
        {state | state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau}

private theorem slot_abs_le_wholeQ {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (permutation : NonrootLinePermutation
      (definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M).1)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    ENNReal.ofReal |∫ phase in s, actualSingleOrbitTensorRow M two supported permutation
      hd positive tau g phase ∂volume| ≤ originalWholeQMass M epsilon tau schedule presentations g s := by
  have bounded := actualMixedOrbit_rootSet_abs_le_input M two supported permutation hd positive tau
    schedule presentations g gMeasurable gIntegrable s hs
  have nonnegative : 0 ≤ᵐ[(schedule.definition73ScheduledRegularJointMeasure (d := d)
      presentations epsilon).restrict
        {state | state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau}]
      actualMixedOrbitAbsoluteRootInput M tau g s :=
    ae_of_all _ fun state => by
      unfold actualMixedOrbitAbsoluteRootInput
      split_ifs <;> first | exact abs_nonneg _ | exact le_rfl
  exact (ENNReal.ofReal_le_ofReal bounded.2).trans_eq (by
    rw [ENNReal.ofReal_mul (associatedIntegralEpsilonFactor_pos positive).le,
      ofReal_integral_eq_lintegral_ofReal bounded.1 nonnegative]
    rfl)

private theorem nativeClass_average_integral {parameters : Definition57Parameters} {ell d : ℕ}
    (cls : Definition511T parameters ell) (two : 2 ≤ parameters.Lambda)
    (supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (schedule : (Quotient.out cls).1.data.incidence.Definition73AtomLinearization)
    (presentations : (Quotient.out cls).1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    (∫ phase in s, actualSingleClassOrbitScalar cls two hd positive tau g phase ∂volume) =
      (∑ permutation : NonrootLinePermutation
          (definition57ExactFRemark513NormalizedRepresentative parameters ell 1 (Quotient.out cls)).1,
        ∫ phase in s, actualSingleOrbitTensorRow (Quotient.out cls) two supported permutation
          hd positive tau g phase ∂volume) /
        ((definition537Definition511FParticleCount cls - 1).factorial : ℝ) := by
  let M := Quotient.out cls
  let P := definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M
  let denominator : ℝ := ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)
  let native : NonrootLinePermutation P.1 → ℝ := fun permutation =>
    ∫ phase in s, actualSingleOrbitTensorRow M two supported permutation hd positive tau g phase ∂volume
  let paper : NonrootLinePermutation P.1 → PhasePoint d → ℝ := fun permutation =>
    actualFNativePaperRow (actualFNativePaperGeometry parameters ell)
      (definition57ExactFRelabelByNonrootPermutation parameters ell 1 P permutation) epsilon tau g
  let joint : NonrootLinePermutation P.1 → ℝ := fun permutation =>
    ∫ state, actualFullSourceLeadingResidualRootJointTest M two supported permutation hd positive tau g s state
      ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  have paperL1 : ∀ permutation, Integrable (paper permutation) volume := fun permutation =>
    actualFNativePaperRow_integrable (actualFNativePaperGeometry parameters ell)
      (definition57ExactFRelabelByNonrootPermutation parameters ell 1 P permutation)
      (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau g gMeasurable gIntegrable
  have paperIntegral : (∫ phase in s, (∑ permutation, paper permutation phase) / denominator ∂volume) =
      (∑ permutation, ∫ phase in s, paper permutation phase ∂volume) / denominator := by
    rw [integral_div]
    exact congrArg (fun value : ℝ => value / denominator)
      (integral_finsetSum Finset.univ (fun permutation _ => (paperL1 permutation).restrict))
  have classRead := (actualFNativePaperClass_residualJoint_readback cls two supported hasAtom hd positive tau
    f0 finite schedule presentations g gMeasurable gIntegrable s hs).1
  exact restore_average _ _ native (fun permutation => ∫ phase in s, paper permutation phase ∂volume)
    joint (associatedIntegralEpsilonFactor d M.1.data epsilon) denominator classRead paperIntegral
    (fun permutation => (actualFNativePaperSlot_residualJoint_readback M two supported hasAtom
      permutation hd positive tau schedule presentations g gMeasurable gIntegrable s hs).2.1)

private theorem nativeClass_abs_le_wholeQ {parameters : Definition57Parameters} {ell d : ℕ}
    (cls : Definition511T parameters ell) (two : 2 ≤ parameters.Lambda)
    (supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (schedule : (Quotient.out cls).1.data.incidence.Definition73AtomLinearization)
    (presentations : (Quotient.out cls).1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    ENNReal.ofReal |∫ phase in s, actualSingleClassOrbitScalar cls two hd positive tau g phase ∂volume| ≤
      originalWholeQMass (Quotient.out cls) epsilon tau schedule presentations g s := by
  let M := Quotient.out cls
  let P := definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M
  let denominator : ℝ := ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)
  let mass := originalWholeQMass M epsilon tau schedule presentations g s
  have denominatorPositive : 0 < denominator := by
    change (0 : ℝ) < ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)
    exact_mod_cast Nat.factorial_pos (definition537Definition511FParticleCount cls - 1)
  have sameClass : definition511FClass parameters ell 1 M = cls := Quotient.out_eq cls
  have count : definition537Definition511FParticleCount cls = M.1.data.incidence.particleLineNumber := by
    rw [← sameClass, definition537Definition511FParticleCount_mk]
  have nonrootCount : P.1.data.layers.nonrootLineNumber = definition537Definition511FParticleCount cls - 1 := by
    change M.1.data.layers.nonrootLineNumber = _
    rw [count]
    exact nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc M.1 1
      (definition57ExactF_rootLabelSet_eq_Icc parameters ell 1 M)
  have card : Fintype.card (NonrootLinePermutation P.1) =
      (definition537Definition511FParticleCount cls - 1).factorial := by
    rw [NonrootLinePermutation.card, nonrootCount]
  rw [nativeClass_average_integral cls two supported hasAtom hd positive tau f0 finite schedule presentations
    g gMeasurable gIntegrable s hs]
  exact (average_abs_le
    (fun permutation : NonrootLinePermutation P.1 =>
      ∫ phase in s, actualSingleOrbitTensorRow M two supported permutation hd positive tau g phase ∂volume)
    (fun _ => mass) denominator denominatorPositive
    (fun permutation => slot_abs_le_wholeQ M two supported permutation hd positive tau schedule presentations
      g gMeasurable gIntegrable s hs)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, card, ENNReal.ofReal_natCast, nsmul_eq_mul, mul_comm]
        exact ENNReal.mul_div_cancel_right
          (by exact_mod_cast Nat.factorial_ne_zero (definition537Definition511FParticleCount cls - 1))
          (ENNReal.natCast_ne_top _))

private def selectedRow {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters)
    (cls : Definition511T parameters ell) (row : PhasePoint d → ℝ) : PhasePoint d → ℝ :=
  fun phase =>
    if support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
      if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
        if Section14ActualLeadingRepresentative earlier (Quotient.out cls).1.data.incidence.atomCount
            (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom) then 0 else row phase
      else 0
    else 0

private theorem selectedRow_integrable {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters)
    (cls : Definition511T parameters ell) (row : PhasePoint d → ℝ)
    (rowL1 : Integrable row volume) : Integrable (selectedRow earlier cls row) volume := by
  unfold selectedRow
  split_ifs <;> first | exact rowL1 | exact integrable_zero _ _ _

private def selectedMass {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (s : Set (PhasePoint d)) (cls : Definition511T parameters ell) : ℝ≥0∞ :=
  if support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
    if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
      if Section14ActualLeadingRepresentative earlier (Quotient.out cls).1.data.incidence.atomCount
          (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom) then 0 else
        originalWholeQMass (Quotient.out cls) epsilon tau
          (Quotient.out cls).1.wellFormed.parentAcyclic.definition73AtomLinearization
          (Quotient.out cls).1.wellFormed.definition73AtomBranchPresentationFamily g s
    else 0
  else 0

private theorem selectedClass_abs_le {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters) (cls : Definition511T parameters ell)
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    ENNReal.ofReal |∫ phase in s, selectedRow earlier cls
      (actualSingleClassOrbitScalar cls two hd positive tau g) phase ∂volume| ≤
      selectedMass earlier epsilon tau g s cls := by
  by_cases support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0
  · by_cases hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom
    · by_cases leading : Section14ActualLeadingRepresentative earlier
          (Quotient.out cls).1.data.incidence.atomCount
          (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom)
      · simp only [selectedRow, selectedMass, dite_eq_left support, dite_eq_left hasAtom, ite_eq_left leading,
          integral_zero, abs_zero, ENNReal.ofReal_zero, le_refl]
      · simp only [selectedRow, selectedMass, dite_eq_left support, dite_eq_left hasAtom, ite_eq_right leading]
        exact nativeClass_abs_le_wholeQ cls two support hasAtom hd positive tau f0 finite
          (Quotient.out cls).1.wellFormed.parentAcyclic.definition73AtomLinearization
          (Quotient.out cls).1.wellFormed.definition73AtomBranchPresentationFamily
          g gMeasurable gIntegrable s hs
    · simp only [selectedRow, selectedMass, dite_eq_left support, dite_eq_right hasAtom,
        integral_zero, abs_zero, ENNReal.ofReal_zero, le_refl]
  · simp only [selectedRow, selectedMass, dite_eq_right support,
      integral_zero, abs_zero, ENNReal.ofReal_zero, le_refl]

private theorem finite_slice_abs_le {X I : Type*} [MeasurableSpace X] [Fintype I]
    (mu : Measure X) (family : I → X → ℝ) (mass : I → ℝ≥0∞)
    (allL1 : ∀ index, Integrable (family index) mu) (s : Set X)
    (bounded : ∀ index, ENNReal.ofReal |∫ point in s, family index point ∂mu| ≤ mass index) :
    ENNReal.ofReal |∫ point in s, ∑ index, family index point ∂mu| ≤ ∑ index, mass index := by
  rw [integral_finsetSum Finset.univ (fun index _ => (allL1 index).restrict)]
  exact (show ENNReal.ofReal |∑ index, ∫ point in s, family index point ∂mu| ≤
      ∑ index, ENNReal.ofReal |∫ point in s, family index point ∂mu| from by
    simpa only [Real.enorm_eq_ofReal_abs] using
      (enorm_sum_le Finset.univ (fun index => ∫ point in s, family index point ∂mu))).trans
    (Finset.sum_le_sum (fun index _ => bounded index))

/-- The genuine positive-atom subleading native slice is dominated by its
same original whole-Q class sum with constant one. This is an absolute
input bound, not a Gaussian, flux, subleading-rate or Bol estimate. -/
theorem actualNative_positiveAtomSubleadingSlice_setIntegral_abs_le_wholeQClassSum
    {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters)
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    let selector := fun (cls : Definition511T parameters ell) (row : PhasePoint d → ℝ) =>
      fun phase =>
        if support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
          if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
            if Section14ActualLeadingRepresentative earlier (Quotient.out cls).1.data.incidence.atomCount
                (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom) then 0 else row phase
          else 0
        else 0
    let nativeSlice := fun phase => ∑' cls : Definition511T parameters ell,
      selector cls (actualSingleClassOrbitScalar cls two hd positive tau g) phase
    let wholeQClassSum := ∑' cls : Definition511T parameters ell,
      if support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
        if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
          if Section14ActualLeadingRepresentative earlier (Quotient.out cls).1.data.incidence.atomCount
              (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom) then 0 else
            let M := Quotient.out cls
            ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data epsilon) *
              ∫⁻ state, ENNReal.ofReal (actualMixedOrbitAbsoluteRootInput M tau g s state)
                ∂(M.1.wellFormed.parentAcyclic.definition73AtomLinearization.definition73ScheduledRegularJointMeasure
                  (d := d) M.1.wellFormed.definition73AtomBranchPresentationFamily epsilon).restrict
                    {state | state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau}
        else 0
      else 0
    ENNReal.ofReal |∫ phase in s, nativeSlice phase ∂volume| ≤ wholeQClassSum := by
  change ENNReal.ofReal
      |∫ phase in s, ∑' cls : Definition511T parameters ell,
        selectedRow earlier cls (actualSingleClassOrbitScalar cls two hd positive tau g) phase ∂volume| ≤
      ∑' cls : Definition511T parameters ell, selectedMass earlier epsilon tau g s cls
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  letI : Fintype (Definition511T parameters ell) := Fintype.ofFinite _
  let family : Definition511T parameters ell → PhasePoint d → ℝ :=
    fun cls => selectedRow earlier cls (actualSingleClassOrbitScalar cls two hd positive tau g)
  let mass := selectedMass (parameters := parameters) (ell := ell) earlier epsilon tau g s
  have allL1 : ∀ cls, Integrable (family cls) volume := fun cls =>
    selectedRow_integrable earlier cls _
      (actualSingleClassOrbitScalar_integrable cls two hd positive tau f0 finite g gIntegrable)
  have bounded := finite_slice_abs_le volume family mass allL1 s
    (fun cls => selectedClass_abs_le earlier cls two hd positive tau f0 finite g gMeasurable gIntegrable s hs)
  simp_rw [tsum_fintype]
  exact bounded

end

end Boltzmann.Main.Section14ActualFullSourceSubleadingWholeQBudget
