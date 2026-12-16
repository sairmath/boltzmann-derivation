module

public import Boltzmann.Main.Section14ActualCompletePointwiseCoveredNativeRecursion

/-!
# The same covered native subleading slice at every physical root

The original source density is bounded by the literal whole Q at every
state. The Bochner integral norm is bounded by its nonnegative norm integral
even when the Bochner integral has its undefined zero value. Thus each
original permutation slot has the same own-root whole-Q majorant. The
actual permutation cardinal cancels the original factorial once, and the
finite original class triangle retains coefficient one.

Only the actual supported positive-atom complement of the raw rho-zero and
strict particle-cap leading branch is selected. The covered class is its
literal old class on this branch. No whole-measure AE statement is traced
onto a root fiber, and no fiber integrability or numerical rate is assumed.

Consumer: the same complete covered native step's subleading contribution
in the pointwise Proposition 6.1 induction. The numerical whole-Q rate is
a separate upstream producer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualCompletePointwiseCoveredSubleadingWholeQ

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open Section14ActualLeadingFullSourceBridge Section14ActualCompletePointwiseNativeStep
open Section14ActualCompletePointwiseNativeRecursion Section14ActualCompletePointwiseCoveredNativeRecursion
open RetainedFixedTopDisintegration MixedFixedRootCompositionTopFixed
open scoped BigOperators NNReal ENNReal

noncomputable section

private abbrev originalParameters (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L) : Definition57Parameters :=
  ⟨p.Lambda current.1, p.Gamma⟩

private def rawLeading (p : Proposition325Parameters) (current : PositiveCumulantLayerIndex p.L)
    (cls : Definition511T (originalParameters p current) current.1) : Prop :=
  (Quotient.out cls).1.data.incidence.recollisionNumber
      (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
    (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1

private def selected (p : Proposition325Parameters) (current : PositiveCumulantLayerIndex p.L)
    (cls : Definition511T (originalParameters p current) current.1) : Prop :=
  ((Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0) ∧
    Nonempty (Quotient.out cls).1.data.incidence.Atom ∧ ¬ rawLeading p current cls

private abbrev rootData {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom) :=
  (actualFNativePaperGeometry parameters ell).rooted M supported hasAtom

private def ownKernel {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom) (epsilon : ℝ) :
    Kernel (FixedTopPhase d (actualLeadingFullSourceBoundary M supported hasAtom).data.incidence)
      (Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :=
  section14TopFixedKernel M.1 (rootData M supported hasAtom).uniqueRoot
    (rootData M supported hasAtom).connected hasAtom d epsilon

private def ownChart {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom) (tau : PositiveLayerWidth)
    (phase : PhasePoint d) :
    FixedTopPhase d (actualLeadingFullSourceBoundary M supported hasAtom).data.incidence :=
  fun _ => Kinetic.freeTransport (-((ell : ℝ) * (tau.1 : ℝ))) phase

private def ownMass {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (phase : PhasePoint d) : ℝ≥0∞ :=
  ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data epsilon) *
    ∫⁻ state, ENNReal.ofReal |M.1.data.section14InputQ tau g state|
      ∂ownKernel M supported hasAtom epsilon (ownChart M supported hasAtom tau phase)

private theorem slot_abs_le_ownMass {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (permutation : NonrootLinePermutation
      (definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M).1)
    (hasAtom : Nonempty M.1.data.incidence.Atom) (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (phase : PhasePoint d) :
    ENNReal.ofReal |actualCompletePointwiseNativeRow M two supported permutation hasAtom
      hd positive tau M.1.wellFormed.parentAcyclic.definition73AtomLinearization
      M.1.wellFormed.definition73AtomBranchPresentationFamily g phase| ≤
      ownMass M supported hasAtom epsilon tau g phase := by
  let density := actualCompletePointwiseNativeDensity M two supported permutation hd positive tau
    M.1.wellFormed.parentAcyclic.definition73AtomLinearization
    M.1.wellFormed.definition73AtomBranchPresentationFamily g
  let mu : Measure (Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :=
    ownKernel M supported hasAtom epsilon (ownChart M supported hasAtom tau phase)
  have stateBound : ∀ state, |density state| ≤ |M.1.data.section14InputQ tau g state| :=
    (actualCompletePointwiseNativeDensity_spec M two supported permutation hd positive tau
      M.1.wellFormed.parentAcyclic.definition73AtomLinearization
      M.1.wellFormed.definition73AtomBranchPresentationFamily g gMeasurable gIntegrable).2.2.2.2.1
  have integralBound : ENNReal.ofReal |∫ state, density state ∂mu| ≤
      ∫⁻ state, ENNReal.ofReal |M.1.data.section14InputQ tau g state| ∂mu := by
    have normBound : ENNReal.ofReal |∫ state, density state ∂mu| ≤
        ∫⁻ state, ENNReal.ofReal |density state| ∂mu := by
      simpa only [Real.enorm_eq_ofReal_abs] using
        (enorm_integral_le_lintegral_enorm (μ := mu) density)
    exact normBound.trans (lintegral_mono fun state => ENNReal.ofReal_le_ofReal (stateBound state))
  change ENNReal.ofReal |associatedIntegralEpsilonFactor d M.1.data epsilon *
    (∫ state, density state ∂mu)| ≤
      ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data epsilon) *
        ∫⁻ state, ENNReal.ofReal |M.1.data.section14InputQ tau g state| ∂mu
  have epsilonPositive := associatedIntegralEpsilonFactor_pos (data := M.1.data) (d := d) positive
  rw [abs_mul, abs_of_pos epsilonPositive, ENNReal.ofReal_mul epsilonPositive.le]
  exact mul_le_mul_right integralBound _

private theorem average_abs_le {I : Type*} [Fintype I]
    (row : I → ℝ) (mass : ℝ≥0∞) (denominator : ℝ)
    (positive : 0 < denominator) (bounded : ∀ index, ENNReal.ofReal |row index| ≤ mass) :
    ENNReal.ofReal |(∑ index, row index) / denominator| ≤
      (∑ _ : I, mass) / ENNReal.ofReal denominator := by
  rw [abs_div, abs_of_pos positive, ENNReal.ofReal_div_of_pos positive]
  apply ENNReal.div_le_div_right
  exact (show ENNReal.ofReal |∑ index, row index| ≤ ∑ index, ENNReal.ofReal |row index| from by
    simpa only [Real.enorm_eq_ofReal_abs] using (enorm_sum_le Finset.univ row)).trans
    (Finset.sum_le_sum fun index _ => bounded index)

private theorem nativeClass_abs_le_ownMass {parameters : Definition57Parameters} {ell d : ℕ}
    (cls : Definition511T parameters ell) (two : 2 ≤ parameters.Lambda)
    (supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom) (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (phase : PhasePoint d) :
    ENNReal.ofReal |actualCompletePointwiseNativeClass cls two hd positive tau g phase| ≤
      ownMass (Quotient.out cls) supported hasAtom epsilon tau g phase := by
  let M := Quotient.out cls
  let P := definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M
  let denominator : ℝ := ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)
  let mass := ownMass M supported hasAtom epsilon tau g phase
  have denominatorPositive : 0 < denominator := by
    change 0 < ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)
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
  unfold actualCompletePointwiseNativeClass
  rw [dite_eq_left supported, dite_eq_left hasAtom]
  exact (average_abs_le
    (fun permutation : NonrootLinePermutation P.1 => actualCompletePointwiseNativeRow M two supported
      permutation hasAtom hd positive tau M.1.wellFormed.parentAcyclic.definition73AtomLinearization
      M.1.wellFormed.definition73AtomBranchPresentationFamily g phase)
    mass denominator denominatorPositive
    (fun permutation => slot_abs_le_ownMass M two supported permutation hasAtom hd positive tau
      g gMeasurable gIntegrable phase)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, card, ENNReal.ofReal_natCast, nsmul_eq_mul, mul_comm]
        exact ENNReal.mul_div_cancel_right
          (by exact_mod_cast Nat.factorial_ne_zero (definition537Definition511FParticleCount cls - 1))
          (ENNReal.natCast_ne_top _))

private def selectedMass {d : ℕ} (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L)
    (cls : Definition511T (originalParameters p current) current.1)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ≥0∞ :=
  if supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
    if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
      if rawLeading p current cls then 0 else
        ownMass (Quotient.out cls) supported hasAtom p.epsilon p.tau g phase
    else 0
  else 0

private theorem coveredClass_eq_native_of_nonleading {d : ℕ} (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L)
    (cls : Definition511T (originalParameters p current) current.1)
    (two : 2 ≤ p.Lambda current.1) (hd : 2 ≤ d)
    (supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom)
    (nonleading : ¬ rawLeading p current cls) (g : PhasePoint d → ℝ) :
    actualCompletePointwiseCoveredNativeClass p current cls two hd g =
      actualCompletePointwiseNativeClass cls two hd p.epsilon_positive p.tau g := by
  unfold actualCompletePointwiseCoveredNativeClass
  exact (dite_eq_left supported).trans ((dite_eq_left hasAtom).trans (ite_eq_right nonleading))

private theorem selectedMass_of_nonleading {d : ℕ} (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L)
    (cls : Definition511T (originalParameters p current) current.1)
    (supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom)
    (nonleading : ¬ rawLeading p current cls) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    selectedMass p current cls g phase =
      ownMass (Quotient.out cls) supported hasAtom p.epsilon p.tau g phase := by
  unfold selectedMass
  exact (dite_eq_left supported).trans ((dite_eq_left hasAtom).trans (ite_eq_right nonleading))

private theorem selectedClass_abs_le {d : ℕ} (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L)
    (cls : Definition511T (originalParameters p current) current.1)
    (two : 2 ≤ p.Lambda current.1) (hd : 2 ≤ d)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (phase : PhasePoint d) :
    ENNReal.ofReal |if selected p current cls then
      actualCompletePointwiseCoveredNativeClass p current cls two hd g phase else 0| ≤
      selectedMass p current cls g phase := by
  by_cases active : selected p current cls
  · have activeOriginal := active
    obtain ⟨supported, hasAtom, nonleading⟩ := active
    have classRead := coveredClass_eq_native_of_nonleading p current cls two hd
      supported hasAtom nonleading g
    have massRead := selectedMass_of_nonleading p current cls supported hasAtom nonleading g phase
    calc
      _ = ENNReal.ofReal |actualCompletePointwiseNativeClass cls two hd p.epsilon_positive p.tau g phase| :=
        congrArg (fun value : ℝ => ENNReal.ofReal |value|)
          ((ite_eq_left activeOriginal).trans (congrFun classRead phase))
      _ ≤ ownMass (Quotient.out cls) supported hasAtom p.epsilon p.tau g phase :=
        nativeClass_abs_le_ownMass cls two supported hasAtom hd p.epsilon_positive p.tau
          g gMeasurable gIntegrable phase
      _ = selectedMass p current cls g phase := massRead.symm
  · calc
      _ = 0 := (congrArg (fun value : ℝ => ENNReal.ofReal |value|) (ite_eq_right active)).trans
        (by simp only [abs_zero, ENNReal.ofReal_zero])
      _ ≤ selectedMass p current cls g phase := bot_le

/-- At every physical root, the same covered native positive-atom
subleading class slice is bounded by its original own-root whole-Q sum
with coefficient one. The original source, clock, kernel and q! are retained;
the nonnegative class sum is allowed to be infinite. -/
theorem actualCompletePointwiseCoveredNative_positiveSubleading_le_ownWholeQ
    {d : ℕ} (p : Proposition325Parameters) (current : PositiveCumulantLayerIndex p.L)
    (two : 2 ≤ p.Lambda current.1) (hd : 2 ≤ d)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    let parameters : Definition57Parameters := ⟨p.Lambda current.1, p.Gamma⟩
    let selected := fun cls : Definition511T parameters current.1 =>
      ((Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0) ∧
        Nonempty (Quotient.out cls).1.data.incidence.Atom ∧
          ¬ ((Quotient.out cls).1.data.incidence.recollisionNumber
              (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
            (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1)
    ∀ phase : PhasePoint d,
      ENNReal.ofReal |∑' cls : Definition511T parameters current.1,
        if selected cls then actualCompletePointwiseCoveredNativeClass p current cls two hd g phase else 0| ≤
        ∑' cls : Definition511T parameters current.1,
          if supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
            if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
              if (Quotient.out cls).1.data.incidence.recollisionNumber
                    (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
                  (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1 then 0 else
                let M := Quotient.out cls
                let root := (actualFNativePaperGeometry parameters current.1).rooted M supported hasAtom
                ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data p.epsilon) *
                  ∫⁻ state, ENNReal.ofReal |M.1.data.section14InputQ p.tau g state|
                    ∂section14TopFixedKernel M.1 root.uniqueRoot root.connected hasAtom d p.epsilon
                      (fun _ => Kinetic.freeTransport (-((current.1 : ℝ) * (p.tau.1 : ℝ))) phase)
            else 0
          else 0 := by
  intro parameters select phase
  let value := fun cls : Definition511T parameters current.1 =>
    if select cls then actualCompletePointwiseCoveredNativeClass p current cls two hd g phase else 0
  let mass := fun cls : Definition511T parameters current.1 =>
    if supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
      if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
        if (Quotient.out cls).1.data.incidence.recollisionNumber
              (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
            (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1 then 0 else
          let M := Quotient.out cls
          let root := (actualFNativePaperGeometry parameters current.1).rooted M supported hasAtom
          ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data p.epsilon) *
            ∫⁻ state, ENNReal.ofReal |M.1.data.section14InputQ p.tau g state|
              ∂section14TopFixedKernel M.1 root.uniqueRoot root.connected hasAtom d p.epsilon
                (fun _ => Kinetic.freeTransport (-((current.1 : ℝ) * (p.tau.1 : ℝ))) phase)
      else 0
    else 0
  letI : Finite (Definition511T parameters current.1) := definition511F_finite
  letI : Fintype (Definition511T parameters current.1) := Fintype.ofFinite _
  have classBound (cls : Definition511T parameters current.1) :
      ENNReal.ofReal |value cls| ≤ mass cls := by
    by_cases active : select cls
    · have activePrivate : selected p current cls := active
      have supported := activePrivate.1
      have hasAtom := activePrivate.2.1
      have nonleading := activePrivate.2.2
      have literalNonleading : ¬ ((Quotient.out cls).1.data.incidence.recollisionNumber
          (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
        (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1) := nonleading
      have bounded := selectedClass_abs_le p current cls two hd g gMeasurable gIntegrable phase
      rw [ite_eq_left activePrivate] at bounded
      dsimp only [selectedMass] at bounded
      rw [dite_eq_left supported, dite_eq_left hasAtom, ite_eq_right nonleading] at bounded
      dsimp only [ownMass, ownKernel, ownChart, rootData] at bounded
      dsimp only [value, mass]
      erw [ite_eq_left active, dite_eq_left supported, dite_eq_left hasAtom, ite_eq_right literalNonleading]
      convert bounded using 1; rfl
    · dsimp only [value]
      rw [ite_eq_right active, abs_zero, ENNReal.ofReal_zero]
      exact bot_le
  change ENNReal.ofReal |∑' cls : Definition511T parameters current.1, value cls| ≤
    ∑' cls : Definition511T parameters current.1, mass cls
  rw [tsum_fintype (L := SummationFilter.unconditional (Definition511T parameters current.1)),
    tsum_fintype (L := SummationFilter.unconditional (Definition511T parameters current.1))]
  exact (show ENNReal.ofReal |∑ cls : Definition511T parameters current.1, value cls| ≤
      ∑ cls : Definition511T parameters current.1, ENNReal.ofReal |value cls| from by
    simpa only [Real.enorm_eq_ofReal_abs] using (enorm_sum_le Finset.univ value)).trans
    (Finset.sum_le_sum fun cls _ => classBound cls)

end
end Boltzmann.Main.Section14ActualCompletePointwiseCoveredSubleadingWholeQ
