module

public import Boltzmann.Main.Section14ActualFullSourceSignedRegularJointReadback
public import Boltzmann.Main.Section14ActualFullSourceLeadingResidualJointMajorant

/-!
# The genuine signed residual of each original full-F permutation slot

The Remark 5.13 paper normalization and its nonroot relabeling preserve
the original complete molecule data. The intrinsic unique root therefore
reads the same physical phase at ell*tau on the original whole joint law.
The signed regular readback can be subtracted from the actual masked
readback, retaining the complete permutation-dependent mask and whole Q.

The resulting residual is L1 from the two genuine readbacks. Its signed
root-set integral is bounded by the existing absolute residual joint mass,
with the original epsilon factor outside once. The leading class consumer
then uses the proved contact majorant before paying its error-class budget;
no orbit constancy, second average, or vanishing residual is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualFullSourceSignedResidualJointReadback

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open Section5ActualAE.Topological
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open Section14ActualFullSourceSignedRegularJointReadback
open Section14ActualMixedMaskedJointReadback
open Section14ActualFullSourceLeadingResidualJointMajorant
open scoped ENNReal

noncomputable section

private def paperSlot {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (permutation : NonrootLinePermutation
      (definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M).1) :
    Definition57ExactF parameters ell 1 :=
  definition57ExactFRelabelByNonrootPermutation parameters ell 1
    (definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M) permutation

private def regularJointTest {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (s : Set (PhasePoint d)) :
    Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence → ℝ :=
  let uniqueRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
  let root := M.1.section14RootLine uniqueRoot
  {state | Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
    (state.1 (M.1.wellFormed.lineEndWellFormed.topEndOf root).1) ∈ s}.indicator
    (M.1.data.section14InputQ tau g)

private theorem paperSlot_test_eq {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (permutation : NonrootLinePermutation
      (definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M).1)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (s : Set (PhasePoint d)) :
    regularJointTest (paperSlot M permutation) tau g s = regularJointTest M tau g s := by
  let slot := paperSlot M permutation
  let originalRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
  let slotRoot := (definition57RootLabelsAreInitialSegment_one_iff slot.1).mp slot.2.1.2.2.1
  have rootRead : slot.1.section14RootLine slotRoot = M.1.section14RootLine originalRoot :=
    (Classical.choose_spec originalRoot.1).2 _ (slot.1.section14RootLine_isRoot slotRoot)
  have topRead : (slot.1.wellFormed.lineEndWellFormed.topEndOf
        (slot.1.section14RootLine slotRoot)).val =
      (M.1.wellFormed.lineEndWellFormed.topEndOf (M.1.section14RootLine originalRoot)).val :=
    congrArg (fun line : M.1.data.incidence.Line =>
      (M.1.wellFormed.lineEndWellFormed.topEndOf line).val) rootRead
  funext state
  change (if Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
      (state.1 (slot.1.wellFormed.lineEndWellFormed.topEndOf
        (slot.1.section14RootLine slotRoot)).val) ∈ s
    then M.1.data.section14InputQ tau g state else 0) =
    (if Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
      (state.1 (M.1.wellFormed.lineEndWellFormed.topEndOf
        (M.1.section14RootLine originalRoot)).val) ∈ s
    then M.1.data.section14InputQ tau g state else 0)
  rw [topRead]

private theorem paperSlot_originalJoint_pairing
    {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (permutation : NonrootLinePermutation
      (definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M).1)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    Integrable (regularJointTest M tau g s)
        (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon) ∧
      (∫ phase in s, actualFNativePaperRow (actualFNativePaperGeometry parameters ell)
          (paperSlot M permutation) epsilon tau g phase ∂volume) =
        overlapAtomSign M.1.data * associatedIntegralEpsilonFactor d M.1.data epsilon *
          ∫ state, regularJointTest M tau g s state
            ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon := by
  let slot := paperSlot M permutation
  have slotSupported : slot.1.data.IsFull ∧ slot.1.data.incidence.linkCount = 0 := supported
  have slotHasAtom : Nonempty slot.1.data.incidence.Atom := hasAtom
  have pairing := actualFNativePaperRow_originalJoint_readback slot slotSupported slotHasAtom
    hd positive tau schedule presentations g gMeasurable gIntegrable s hs
  change Integrable (regularJointTest slot tau g s)
      (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon) ∧
    (∫ phase in s, actualFNativePaperRow (actualFNativePaperGeometry parameters ell)
        slot epsilon tau g phase ∂volume) =
      overlapAtomSign M.1.data * associatedIntegralEpsilonFactor d M.1.data epsilon *
        ∫ state, regularJointTest slot tau g s state
          ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon at pairing
  rw [paperSlot_test_eq M permutation tau g s] at pairing
  exact pairing

private theorem residual_test_eq
    {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (permutation : NonrootLinePermutation
      (definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M).1)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (s : Set (PhasePoint d)) :
    actualFullSourceLeadingResidualRootJointTest M two supported permutation hd positive tau g s =
      fun state => actualMixedOrbitRootJointTest M two supported permutation hd positive tau g s state -
        overlapAtomSign M.1.data * regularJointTest M tau g s state := by
  funext state
  let uniqueRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
  let root := M.1.section14RootLine uniqueRoot
  change (if Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
      (state.1 (M.1.wellFormed.lineEndWellFormed.topEndOf root).val) ∈ s
    then (actualMixedOrbitMask M two supported permutation hd positive tau state - overlapAtomSign M.1.data) *
      M.1.data.section14InputQ tau g state else 0) =
    (if Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
      (state.1 (M.1.wellFormed.lineEndWellFormed.topEndOf root).val) ∈ s
    then actualMixedOrbitMask M two supported permutation hd positive tau state *
      M.1.data.section14InputQ tau g state else 0) -
    overlapAtomSign M.1.data *
      (if Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
        (state.1 (M.1.wellFormed.lineEndWellFormed.topEndOf root).val) ∈ s
      then M.1.data.section14InputQ tau g state else 0)
  split_ifs <;> ring

private theorem signed_residual_readback {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (native regular residual : X → ℝ)
    (nativeL1 : Integrable native mu) (regularL1 : Integrable regular mu)
    (sign scale nativeValue paperValue : ℝ) (scaleNonnegative : 0 ≤ scale)
    (nativeRead : nativeValue = scale * ∫ state, native state ∂mu)
    (paperRead : paperValue = sign * scale * ∫ state, regular state ∂mu)
    (residualRead : residual = fun state => native state - sign * regular state) :
    Integrable residual mu ∧
      nativeValue - paperValue = scale * ∫ state, residual state ∂mu ∧
      ENNReal.ofReal |nativeValue - paperValue| ≤
        ENNReal.ofReal scale * ∫⁻ state, ENNReal.ofReal |residual state| ∂mu := by
  have scaledL1 : Integrable (fun state => sign * regular state) mu := regularL1.const_mul sign
  have residualL1 : Integrable residual mu := by
    rw [residualRead]
    exact nativeL1.sub scaledL1
  have integralRead : (∫ state, residual state ∂mu) =
      (∫ state, native state ∂mu) - sign * ∫ state, regular state ∂mu := by
    rw [residualRead, integral_sub nativeL1 scaledL1, integral_const_mul]
  have difference : nativeValue - paperValue = scale * ∫ state, residual state ∂mu := by
    rw [nativeRead, paperRead, integralRead]
    ring
  refine ⟨residualL1, difference, ?_⟩
  rw [difference, abs_mul, abs_of_nonneg scaleNonnegative, ENNReal.ofReal_mul scaleNonnegative]
  exact mul_le_mul_right
    (show ENNReal.ofReal |∫ state, residual state ∂mu| ≤
        ∫⁻ state, ENNReal.ofReal |residual state| ∂mu from by
      simpa only [Real.enorm_eq_ofReal_abs] using
        (enorm_integral_le_lintegral_enorm (μ := mu) residual)) _

/-- Each original nonroot-permutation slot has its genuine signed
regular-plus-residual readback. The residual's L1 and absolute joint mass
bound are produced from the original density inputs and complete joint
law, rather than supplied as target premises. -/
theorem actualFNativePaperSlot_residualJoint_readback
    {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (permutation : NonrootLinePermutation
      (definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M).1)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    let P := definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M
    let slot := definition57ExactFRelabelByNonrootPermutation parameters ell 1 P permutation
    let difference := (∫ phase in s, actualSingleOrbitTensorRow M two supported permutation
      hd positive tau g phase ∂volume) -
      ∫ phase in s, actualFNativePaperRow (actualFNativePaperGeometry parameters ell)
        slot epsilon tau g phase ∂volume
    Integrable (actualFullSourceLeadingResidualRootJointTest M two supported permutation hd positive tau g s)
        (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon) ∧
      difference = associatedIntegralEpsilonFactor d M.1.data epsilon *
        ∫ state, actualFullSourceLeadingResidualRootJointTest M two supported permutation
          hd positive tau g s state
          ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon ∧
      ENNReal.ofReal |difference| ≤
        actualFullSourceLeadingResidualJointMass M two supported permutation hd positive tau
          schedule presentations g s := by
  dsimp only
  have native := actualMixedOrbit_maskedJoint_readback M two supported permutation hd positive
    tau schedule presentations g gMeasurable gIntegrable s hs
  have regular := paperSlot_originalJoint_pairing M supported hasAtom permutation
    (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau schedule presentations
    g gMeasurable gIntegrable s hs
  exact signed_residual_readback
    (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon)
    (actualMixedOrbitRootJointTest M two supported permutation hd positive tau g s)
    (regularJointTest M tau g s)
    (actualFullSourceLeadingResidualRootJointTest M two supported permutation hd positive tau g s)
    native.1 regular.1 (overlapAtomSign M.1.data)
    (associatedIntegralEpsilonFactor d M.1.data epsilon) _ _
    (associatedIntegralEpsilonFactor_pos positive).le native.2 regular.2
    (residual_test_eq M two supported permutation hd positive tau g s)

end

end Boltzmann.Main.Section14ActualFullSourceSignedResidualJointReadback
