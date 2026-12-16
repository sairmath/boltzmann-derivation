module

public import Boltzmann.Main.Section14ActualFullSourceSignedClassResidualJointReadback

/-!
# The positive leading slice's genuine residual budget

Both slices use the same original Definition 5.11 classes. Their selector
requires original full/no-link support, a genuine original atom, and the
frozen leading qualification of the actual fixed-root paper boundary.
The full source itself is never assigned that fixed-root qualification.

Public native-class and paper-row L1 justify integration of the finite
selected sums. The proved class residual readback is then added over every
selected class and bounded by the existing leading residual class mass.
Its genuine contact/error-class bound pays the original error whole-Q sum.
All original permutation slots and their printed factorial are retained.
This is the positive leading slice only, before any rate or Bol budget.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualFullSourcePositiveLeadingResidualBudget

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Section5ActualAE.Topological
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open Section14ActualPaperRowIntegrability Section14ActualLeadingFullSourceBridge
open Section14ActualFullSourceSignedClassResidualJointReadback
open Section14ActualFullSourceLeadingResidualJointMajorant
open scoped BigOperators ENNReal

noncomputable section

private def selectedRow {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters)
    (cls : Definition511T parameters ell) (row : PhasePoint d → ℝ) : PhasePoint d → ℝ :=
  fun phase =>
    if support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
      if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
        if Section14ActualLeadingRepresentative earlier (Quotient.out cls).1.data.incidence.atomCount
            (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom) then
          row phase
        else 0
      else 0
    else 0

private theorem selectedRow_integrable {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters)
    (cls : Definition511T parameters ell) (row : PhasePoint d → ℝ)
    (rowL1 : Integrable row volume) : Integrable (selectedRow earlier cls row) volume := by
  unfold selectedRow
  split_ifs <;> first | exact rowL1 | exact integrable_zero _ _ _

private def paperClassRow {parameters : Definition57Parameters} {ell d : ℕ}
    (cls : Definition511T parameters ell) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) : PhasePoint d → ℝ :=
  let P := definition57ExactFRemark513NormalizedRepresentative parameters ell 1 (Quotient.out cls)
  fun phase => (∑ permutation : NonrootLinePermutation P.1,
    actualFNativePaperRow (actualFNativePaperGeometry parameters ell)
      (definition57ExactFRelabelByNonrootPermutation parameters ell 1 P permutation)
      epsilon tau g phase) / ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)

private theorem paperClassRow_integrable {parameters : Definition57Parameters} {ell d : ℕ}
    (cls : Definition511T parameters ell) (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    Integrable (paperClassRow cls epsilon tau g) volume := by
  unfold paperClassRow
  dsimp only
  apply Integrable.div_const
  apply integrable_finsetSum
  intro permutation _
  exact actualFNativePaperRow_integrable (actualFNativePaperGeometry parameters ell)
    (definition57ExactFRelabelByNonrootPermutation parameters ell 1
      (definition57ExactFRemark513NormalizedRepresentative parameters ell 1 (Quotient.out cls)) permutation)
    hd positive tau g gMeasurable gIntegrable

private def canonicalResidualMass {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters) (two : 2 ≤ parameters.Lambda)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (s : Set (PhasePoint d)) (cls : Definition511T parameters ell) : ℝ≥0∞ :=
  if support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
    if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
      if Section14ActualLeadingRepresentative earlier (Quotient.out cls).1.data.incidence.atomCount
          (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom) then
        actualFullSourceLeadingResidualOrbitJointMass (Quotient.out cls) two support hd positive tau
          (Quotient.out cls).1.wellFormed.parentAcyclic.definition73AtomLinearization
          (Quotient.out cls).1.wellFormed.definition73AtomBranchPresentationFamily g s
      else 0
    else 0
  else 0

private theorem selectedClass_bound {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters) (cls : Definition511T parameters ell)
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    ENNReal.ofReal |(∫ phase in s, selectedRow earlier cls
        (actualSingleClassOrbitScalar cls two hd positive tau g) phase ∂volume) -
      ∫ phase in s, selectedRow earlier cls (paperClassRow cls epsilon tau g) phase ∂volume| ≤
      canonicalResidualMass earlier two hd positive tau g s cls := by
  by_cases support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0
  · by_cases hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom
    · by_cases leading : Section14ActualLeadingRepresentative earlier
          (Quotient.out cls).1.data.incidence.atomCount
          (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom)
      · simp only [selectedRow, canonicalResidualMass, dite_eq_left support, dite_eq_left hasAtom, ite_eq_left leading]
        exact (actualFNativePaperClass_residualJoint_readback cls two support hasAtom hd positive tau
          f0 finite (Quotient.out cls).1.wellFormed.parentAcyclic.definition73AtomLinearization
          (Quotient.out cls).1.wellFormed.definition73AtomBranchPresentationFamily
          g gMeasurable gIntegrable s hs).2
      · simp only [selectedRow, canonicalResidualMass, dite_eq_left support, dite_eq_left hasAtom,
          ite_eq_right leading, integral_zero, sub_self, abs_zero, ENNReal.ofReal_zero, le_refl]
    · simp only [selectedRow, canonicalResidualMass, dite_eq_left support, dite_eq_right hasAtom,
        integral_zero, sub_self, abs_zero, ENNReal.ofReal_zero, le_refl]
  · simp only [selectedRow, canonicalResidualMass, dite_eq_right support,
      integral_zero, sub_self, abs_zero, ENNReal.ofReal_zero, le_refl]

private theorem finite_slice_bound {X I : Type*} [MeasurableSpace X] [Fintype I]
    (mu : Measure X) (native paper : I → X → ℝ) (mass : I → ℝ≥0∞)
    (nativeL1 : ∀ index, Integrable (native index) mu)
    (paperL1 : ∀ index, Integrable (paper index) mu) (s : Set X)
    (classBound : ∀ index, ENNReal.ofReal
      |(∫ point in s, native index point ∂mu) - ∫ point in s, paper index point ∂mu| ≤ mass index) :
    ENNReal.ofReal |(∫ point in s, ∑ index, native index point ∂mu) -
        ∫ point in s, ∑ index, paper index point ∂mu| ≤ ∑ index, mass index := by
  rw [integral_finsetSum Finset.univ (fun index _ => (nativeL1 index).restrict),
    integral_finsetSum Finset.univ (fun index _ => (paperL1 index).restrict),
    ← Finset.sum_sub_distrib]
  exact (show ENNReal.ofReal
      |∑ index, ((∫ point in s, native index point ∂mu) - ∫ point in s, paper index point ∂mu)| ≤
      ∑ index, ENNReal.ofReal
        |(∫ point in s, native index point ∂mu) - ∫ point in s, paper index point ∂mu| from by
    simpa only [Real.enorm_eq_ofReal_abs] using
      (enorm_sum_le Finset.univ (fun index =>
        (∫ point in s, native index point ∂mu) - ∫ point in s, paper index point ∂mu))).trans
    (Finset.sum_le_sum (fun index _ => classBound index))

/-- The same original positive-atom leading slices have their genuine
signed difference bounded by the original exact-error whole-Q class sum.
Coverage, preimage counting and every class integral are proved sources;
no rate, matching law or supplied residual budget is a premise. -/
theorem actualFNativePaper_positiveLeadingSlice_setIntegral_sub_le_errorWholeQClassSum
    {parameters : Definition57Parameters} {ell d : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    let selector := fun (cls : Definition511T parameters ell) (row : PhasePoint d → ℝ) =>
      fun phase =>
        if support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
          if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
            if Section14ActualLeadingRepresentative earlier (Quotient.out cls).1.data.incidence.atomCount
                (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom) then row phase else 0
          else 0
        else 0
    let nativeSlice := fun phase => ∑' cls : Definition511T parameters ell,
      selector cls (actualSingleClassOrbitScalar cls two hd positive tau g) phase
    let originalPaperClassRow := fun (cls : Definition511T parameters ell) =>
      let P := definition57ExactFRemark513NormalizedRepresentative parameters ell 1 (Quotient.out cls)
      fun phase => (∑ permutation : NonrootLinePermutation P.1,
        actualFNativePaperRow (actualFNativePaperGeometry parameters ell)
          (definition57ExactFRelabelByNonrootPermutation parameters ell 1 P permutation)
          epsilon tau g phase) / ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)
    let paperSlice := fun phase => ∑' cls : Definition511T parameters ell,
      selector cls (originalPaperClassRow cls) phase
    ENNReal.ofReal |(∫ phase in s, nativeSlice phase ∂volume) - ∫ phase in s, paperSlice phase ∂volume| ≤
      (4 * (earlier.exactTAtomBound + 1) : ℝ≥0∞) *
        Section14ActualContactOClassSumMajorant.errorWholeQClassSum earlier epsilon tau g s := by
  change ENNReal.ofReal
      |(∫ phase in s, ∑' cls : Definition511T parameters ell,
          selectedRow earlier cls (actualSingleClassOrbitScalar cls two hd positive tau g) phase ∂volume) -
        ∫ phase in s, ∑' cls : Definition511T parameters ell,
          selectedRow earlier cls (paperClassRow cls epsilon tau g) phase ∂volume| ≤ _
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  letI : Fintype (Definition511T parameters ell) := Fintype.ofFinite _
  let native : Definition511T parameters ell → PhasePoint d → ℝ :=
    fun cls => selectedRow earlier cls (actualSingleClassOrbitScalar cls two hd positive tau g)
  let paper : Definition511T parameters ell → PhasePoint d → ℝ :=
    fun cls => selectedRow earlier cls (paperClassRow cls epsilon tau g)
  let mass := canonicalResidualMass (parameters := parameters) (ell := ell) earlier two hd positive tau g s
  have nativeL1 : ∀ cls, Integrable (native cls) volume := fun cls =>
    selectedRow_integrable earlier cls _
      (actualSingleClassOrbitScalar_integrable cls two hd positive tau f0 finite g gIntegrable)
  have paperL1 : ∀ cls, Integrable (paper cls) volume := fun cls =>
    selectedRow_integrable earlier cls _
      (paperClassRow_integrable cls (lt_of_lt_of_le (by decide : 0 < 2) hd)
        positive tau g gMeasurable gIntegrable)
  have bounded := finite_slice_bound volume native paper mass nativeL1 paperL1 s
    (fun cls => selectedClass_bound earlier cls two hd positive tau f0 finite g gMeasurable gIntegrable s hs)
  have summedMass : (∑ cls, mass cls) =
      actualFullSourceLeadingResidualClassJointMass (parameters := parameters) (ell := ell) two earlier
        hd positive tau g s := by
    rw [← tsum_fintype (L := SummationFilter.unconditional (Definition511T parameters ell))]
    rfl
  simp_rw [tsum_fintype]
  exact bounded.trans (summedMass.le.trans
    (actualFullSourceLeadingResidualClassJointMass_le_errorWholeQClassSum
      two agreement hd positive tau g gMeasurable s hs))

end

end Boltzmann.Main.Section14ActualFullSourcePositiveLeadingResidualBudget
