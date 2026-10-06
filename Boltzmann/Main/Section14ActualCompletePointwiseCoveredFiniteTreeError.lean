module

public import Boltzmann.Main.Section14ActualCompletePointwiseCoveredLeadingResidual
public import Boltzmann.Main.Section14ActualCompletePointwiseCoveredSubleadingWholeQ
public import Boltzmann.Main.Section14ActualFullSourceLeadingRegularReadback

/-!
# The complete covered step compared with its original finite tree

The original finite class carrier splits into the positive leading and
positive subleading slices. Unsupported and atom-free class terms are
literally zero. The original paper leading slice and the same free term
are the published finite positive tree approximation. Its difference from
the covered step is therefore paid by the covered leading residual and
the same subleading own-root whole-Q sum, each exactly once.

Consumer: the pointwise Proposition 6.1 induction for the same complete
covered layer factors. The nonnegative masses may be infinite; numerical
rates remain separate producers. No whole-volume AE equality is restricted
to a fixed root, and no fiber integrability or target budget is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualCompletePointwiseCoveredFiniteTreeError

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open Section14ActualLeadingFullSourceBridge Section14ActualCompletePointwiseNativeRecursion
open Section14ActualCompletePointwiseCoveredNativeRecursion
open Section14ActualCompletePointwiseCoveredLeadingResidual
open Section14ActualCompletePointwiseCoveredSubleadingWholeQ
open Section14ActualFullSourceLeadingRegularReadback RetainedFixedTopDisintegration MixedFixedRootCompositionTopFixed
open scoped BigOperators NNReal ENNReal

noncomputable section

private abbrev originalParameters (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L) : Definition57Parameters :=
  ⟨p.Lambda current.1, p.Gamma⟩

private def paperClass {d : ℕ} (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L)
    (cls : Definition511T (originalParameters p current) current.1)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  let P := definition57ExactFRemark513NormalizedRepresentative
    (originalParameters p current) current.1 1 (Quotient.out cls)
  (∑ permutation : NonrootLinePermutation P.1,
    actualFNativePaperRow (actualFNativePaperGeometry (originalParameters p current) current.1)
      (definition57ExactFRelabelByNonrootPermutation (originalParameters p current) current.1 1 P permutation)
      p.epsilon p.tau g phase) / ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)

private def leadingRow {d : ℕ} (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L)
    (cls : Definition511T (originalParameters p current) current.1)
    (two : 2 ≤ p.Lambda current.1) (hd : 2 ≤ d) (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  if (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 ∧
      Nonempty (Quotient.out cls).1.data.incidence.Atom ∧
      (Quotient.out cls).1.data.incidence.recollisionNumber
        (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
      (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1 then
    actualCompletePointwiseCoveredNativeClass p current cls two hd g phase else 0

private def leadingPaperRow {d : ℕ} (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L)
    (cls : Definition511T (originalParameters p current) current.1)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  if (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 ∧
      Nonempty (Quotient.out cls).1.data.incidence.Atom ∧
      (Quotient.out cls).1.data.incidence.recollisionNumber
        (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
      (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1 then
    paperClass p current cls g phase else 0

private def subleadingRow {d : ℕ} (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L)
    (cls : Definition511T (originalParameters p current) current.1)
    (two : 2 ≤ p.Lambda current.1) (hd : 2 ≤ d) (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  if ((Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0) ∧
      Nonempty (Quotient.out cls).1.data.incidence.Atom ∧
      ¬ ((Quotient.out cls).1.data.incidence.recollisionNumber
          (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
        (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1) then
    actualCompletePointwiseCoveredNativeClass p current cls two hd g phase else 0

private def subleadingMass {d : ℕ} (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L) (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ≥0∞ :=
  ∑' cls : Definition511T (originalParameters p current) current.1,
    if supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
      if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
        if (Quotient.out cls).1.data.incidence.recollisionNumber
              (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
            (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1 then 0 else
          let M := Quotient.out cls
          let root := (actualFNativePaperGeometry (originalParameters p current) current.1).rooted M supported hasAtom
          ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data p.epsilon) *
            ∫⁻ state, ENNReal.ofReal |M.1.data.section14InputQ p.tau g state|
              ∂section14TopFixedKernel M.1 root.uniqueRoot root.connected hasAtom d p.epsilon
                (fun _ => Kinetic.freeTransport (-((current.1 : ℝ) * (p.tau.1 : ℝ))) phase)
      else 0
    else 0

private theorem class_split {d : ℕ} (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L)
    (cls : Definition511T (originalParameters p current) current.1)
    (two : 2 ≤ p.Lambda current.1) (hd : 2 ≤ d) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualCompletePointwiseCoveredNativeClass p current cls two hd g phase =
      leadingRow p current cls two hd g phase + subleadingRow p current cls two hd g phase := by
  by_cases supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0
  · by_cases hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom
    · by_cases raw : (Quotient.out cls).1.data.incidence.recollisionNumber
          (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
        (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1
      · simp [leadingRow, subleadingRow, supported.1, supported.2, hasAtom, raw]
      · simp [leadingRow, subleadingRow, supported.1, supported.2, hasAtom, raw]
    · have noLeading : ¬ ((Quotient.out cls).1.data.IsFull ∧
          (Quotient.out cls).1.data.incidence.linkCount = 0 ∧
          Nonempty (Quotient.out cls).1.data.incidence.Atom ∧
          (Quotient.out cls).1.data.incidence.recollisionNumber
            (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
          (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1) :=
        fun active => hasAtom active.2.2.1
      simp [leadingRow, subleadingRow, actualCompletePointwiseCoveredNativeClass,
        actualCompletePointwiseNativeClass, supported, hasAtom]
  · have noLeading : ¬ ((Quotient.out cls).1.data.IsFull ∧
        (Quotient.out cls).1.data.incidence.linkCount = 0 ∧
        Nonempty (Quotient.out cls).1.data.incidence.Atom ∧
        (Quotient.out cls).1.data.incidence.recollisionNumber
          (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
        (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1) :=
      fun active => supported ⟨active.1, active.2.1⟩
    simp [leadingRow, subleadingRow, actualCompletePointwiseCoveredNativeClass,
      actualCompletePointwiseNativeClass, supported, noLeading]

private def boundaryPaperRow {d : ℕ} (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L)
    (cls : Definition511T (originalParameters p current) current.1)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  if support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
    if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
      if Section14ActualLeadingRepresentative (p.tParameters current)
          (Quotient.out cls).1.data.incidence.atomCount
          (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom) then
        paperClass p current cls g phase else 0
    else 0
  else 0

private theorem boundaryPaperRow_eq {d : ℕ} (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L)
    (cls : Definition511T (originalParameters p current) current.1)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    boundaryPaperRow p current cls g phase = leadingPaperRow p current cls g phase := by
  have agreement : Definition57320ExactTParameterAgreement (originalParameters p current)
      current.1 (p.tParameters current) := ⟨rfl, rfl, rfl⟩
  by_cases supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0
  · by_cases hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom
    · have readback := actualLeadingFullSourceBoundary_leading_iff
        (Quotient.out cls) supported hasAtom (p.tParameters current) agreement
      change Section14ActualLeadingRepresentative (p.tParameters current)
          (Quotient.out cls).1.data.incidence.atomCount
          (actualLeadingFullSourceBoundary (Quotient.out cls) supported hasAtom) ↔
        (Quotient.out cls).1.data.incidence.recollisionNumber
          (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
        (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1 at readback
      simp only [boundaryPaperRow, dite_eq_left supported, dite_eq_left hasAtom, leadingPaperRow]
      rw [propext readback]
      simp only [supported.1, supported.2, hasAtom, true_and]
      split_ifs <;> rfl
    · simp [boundaryPaperRow, leadingPaperRow, supported.1, supported.2, hasAtom]
  · have noLeading : ¬ ((Quotient.out cls).1.data.IsFull ∧
        (Quotient.out cls).1.data.incidence.linkCount = 0 ∧
        Nonempty (Quotient.out cls).1.data.incidence.Atom ∧
        (Quotient.out cls).1.data.incidence.recollisionNumber
          (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
        (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1) :=
      fun active => supported ⟨active.1, active.2.1⟩
    simp only [boundaryPaperRow, dite_eq_right supported, leadingPaperRow, ite_eq_right noLeading]

private theorem paper_add_free_eq_finite {d : ℕ} (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L) (two : 2 ≤ p.Lambda current.1) (hd : 2 ≤ d)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (phase : PhasePoint d) :
    (∑' cls : Definition511T (originalParameters p current) current.1,
      leadingPaperRow p current cls g phase) + g (Kinetic.freeTransport (-p.tau.val) phase) =
      section14FinitePositiveTreeApproximation (section14PaperTreeOrderCount (p.Lambda current.1 : ℝ))
        p.epsilon p.tau p.tau.val g (Kinetic.freeTransport (-p.tau.val) phase) := by
  have agreement : Definition57320ExactTParameterAgreement (originalParameters p current)
      current.1 (p.tParameters current) := ⟨rfl, rfl, rfl⟩
  have cap : (p.tParameters current).clusterCap = ⌈(p.Lambda current.1 : ℝ)⌉₊ :=
    (Nat.ceil_natCast _).symm
  have large : (1 : ℝ) < (p.Lambda current.1 : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) two)
  have readback := actualFNativePaper_positiveLeadingSlice_add_free_eq_finite
    agreement (p.Lambda current.1 : ℝ) cap large
    (lt_of_lt_of_le (by decide : 0 < 2) hd) p.epsilon_positive p.tau g gMeasurable phase
  change (∑' cls : Definition511T (originalParameters p current) current.1,
    boundaryPaperRow p current cls g phase) + g (Kinetic.freeTransport (-p.tau.val) phase) = _ at readback
  have same : (∑' cls : Definition511T (originalParameters p current) current.1,
      boundaryPaperRow p current cls g phase) = ∑' cls, leadingPaperRow p current cls g phase :=
    tsum_congr (fun cls => boundaryPaperRow_eq p current cls g phase)
  rw [same] at readback
  exact readback

private theorem step_bound {d : ℕ} (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L) (two : 2 ≤ p.Lambda current.1) (hd : 2 ≤ d)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (phase : PhasePoint d) :
    ENNReal.ofReal |actualCompletePointwiseCoveredNativeStep p current two hd g phase -
      section14FinitePositiveTreeApproximation (section14PaperTreeOrderCount (p.Lambda current.1 : ℝ))
        p.epsilon p.tau p.tau.val g (Kinetic.freeTransport (-p.tau.val) phase)| ≤
      (4 * ((p.tParameters current).exactTAtomBound + 1) : ℝ≥0∞) *
        Section14ActualContactOOwnRootMajorant.errorOwnRootWholeQClassSum
          (p.tParameters current) p.epsilon p.tau g phase + subleadingMass p current g phase := by
  letI : Finite (Definition511T (originalParameters p current) current.1) := definition511F_finite
  letI : Fintype (Definition511T (originalParameters p current) current.1) := Fintype.ofFinite _
  have split : (∑' cls : Definition511T (originalParameters p current) current.1,
      actualCompletePointwiseCoveredNativeClass p current cls two hd g phase) =
      (∑' cls, leadingRow p current cls two hd g phase) +
        ∑' cls, subleadingRow p current cls two hd g phase := by
    rw [tsum_fintype, tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun cls _ => class_split p current cls two hd g phase)
  have finite := paper_add_free_eq_finite p current two hd g gMeasurable phase
  have decomposition : actualCompletePointwiseCoveredNativeStep p current two hd g phase -
      section14FinitePositiveTreeApproximation (section14PaperTreeOrderCount (p.Lambda current.1 : ℝ))
        p.epsilon p.tau p.tau.val g (Kinetic.freeTransport (-p.tau.val) phase) =
      ((∑' cls, leadingRow p current cls two hd g phase) -
        (∑' cls, leadingPaperRow p current cls g phase)) +
        (∑' cls, subleadingRow p current cls two hd g phase) := by
    rw [actualCompletePointwiseCoveredNativeStep, split, ← finite]
    ring
  have leadingBound := actualCompletePointwiseCoveredNative_positiveLeadingResidual_le_errorOwnRoot
    p current two hd g gMeasurable gIntegrable phase
  have leading : ENNReal.ofReal |(∑' cls, leadingRow p current cls two hd g phase) -
      (∑' cls, leadingPaperRow p current cls g phase)| ≤
      (4 * ((p.tParameters current).exactTAtomBound + 1) : ℝ≥0∞) *
        Section14ActualContactOOwnRootMajorant.errorOwnRootWholeQClassSum
          (p.tParameters current) p.epsilon p.tau g phase := by
    simpa only [leadingRow, leadingPaperRow, paperClass] using leadingBound
  have subleadingBound := actualCompletePointwiseCoveredNative_positiveSubleading_le_ownWholeQ
    p current two hd g gMeasurable gIntegrable phase
  have subleading : ENNReal.ofReal |∑' cls, subleadingRow p current cls two hd g phase| ≤
      subleadingMass p current g phase := by
    simpa only [subleadingRow, subleadingMass] using subleadingBound
  rw [decomposition]
  exact (show ENNReal.ofReal |((∑' cls, leadingRow p current cls two hd g phase) -
      (∑' cls, leadingPaperRow p current cls g phase)) +
      (∑' cls, subleadingRow p current cls two hd g phase)| ≤
      ENNReal.ofReal |(∑' cls, leadingRow p current cls two hd g phase) -
        (∑' cls, leadingPaperRow p current cls g phase)| +
      ENNReal.ofReal |∑' cls, subleadingRow p current cls two hd g phase| from by
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans (add_le_add leading subleading)

/-- The same complete covered native step differs from the original finite
positive tree by the genuine leading residual and original subleading
own-root whole-Q sum at every phase point. Both bounds are consumed once;
no numerical rate, finite mass, leading qualification or fiber-L1 premise
is added. -/
theorem actualCompletePointwiseCoveredNativeStep_sub_finiteTree_le_ownRoot
    {d : ℕ} (p : Proposition325Parameters) (current : PositiveCumulantLayerIndex p.L)
    (two : 2 ≤ p.Lambda current.1) (hd : 2 ≤ d)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (phase : PhasePoint d) :
    ENNReal.ofReal |actualCompletePointwiseCoveredNativeStep p current two hd g phase -
      section14FinitePositiveTreeApproximation (section14PaperTreeOrderCount (p.Lambda current.1 : ℝ))
        p.epsilon p.tau p.tau.val g (Kinetic.freeTransport (-p.tau.val) phase)| ≤
      (4 * ((p.tParameters current).exactTAtomBound + 1) : ℝ≥0∞) *
        Section14ActualContactOOwnRootMajorant.errorOwnRootWholeQClassSum
          (p.tParameters current) p.epsilon p.tau g phase +
      ∑' cls : Definition511T ⟨p.Lambda current.1, p.Gamma⟩ current.1,
        if supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
          if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
            if (Quotient.out cls).1.data.incidence.recollisionNumber
                  (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
                (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1 then 0 else
              let M := Quotient.out cls
              let root := (actualFNativePaperGeometry ⟨p.Lambda current.1, p.Gamma⟩ current.1).rooted M supported hasAtom
              ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data p.epsilon) *
                ∫⁻ state, ENNReal.ofReal |M.1.data.section14InputQ p.tau g state|
                  ∂section14TopFixedKernel M.1 root.uniqueRoot root.connected hasAtom d p.epsilon
                    (fun _ => Kinetic.freeTransport (-((current.1 : ℝ) * (p.tau.1 : ℝ))) phase)
          else 0
        else 0 := by
  exact step_bound p current two hd g gMeasurable gIntegrable phase

end
end Boltzmann.Main.Section14ActualCompletePointwiseCoveredFiniteTreeError
