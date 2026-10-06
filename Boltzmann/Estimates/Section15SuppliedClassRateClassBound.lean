module

public import Boltzmann.Estimates.Section15SuppliedClassRateCandidateBound

/-!
# Section 15 supplied class rate: one supplied whole class at the class rate

Locked source: arXiv:2408.07818v3, printed page 178 (proof of Proposition 6.3 assuming
Proposition 15.1) and Proposition 10.1 (printed pp. 95--96).

For one supplied whole class: its PLUS vanishes (`NoTwoOvSegments` fails) or every candidate has
the Chapter 15 inputs (`wholeClass_zero_or_section15Candidates`); the whole-class PLUS is at most
the candidate sum (`wholeClassPLUS_le_candidate_sum`); each candidate is at the class rate
(`candidate_rootScaled_le`); and the candidate count
`≤ |log ε|^{2eρ(M°)} ≤ (|log ε|^{4e})^{ρ'+κ} |log ε|^{4eΓ}` (`candidate_card_le_log_removalRho`,
`ρ(M°) ≤ 2ρ' + κ + 2Γ`) enters the class rate as `4e` more logarithm per unit of `ρ' + κ` and
`4eΓ` more root logarithm.

Nonclaims: the constants are not chosen here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15SuppliedClassRateBranches

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.HardSphere.Proposition97Qualified
open Kinetic RawIncidence
open Section92InitialLinkCandidateData Section92NormalizedRegularQualification
open BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open Section6ActualPositiveLayerTruncationClassReadback
open Section15QuantitativeClassSum Section15RateAbsorption Section15ClassCoverage
open Section15QuantitativeCount Section15QuantitativeTree Section15QuantitativeTreeRemoval
open Section15ActualFullTruncationCountClassBridge
open Section15SuppliedClassRateSourceRate Section15SuppliedClassRateCore
open Section15SuppliedClassRateExports Section15SuppliedClassRateCandidates
open Section15SuppliedClassRateRemoval Section15SuppliedClassRateLOne
open Section15SuppliedClassRateFacts
open Boltzmann.Molecule.Section10
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- **The candidate count in the class-rate form**: for a source with the count clauses whose
candidates have the count clauses too, `#candidates ≤ (|log ε|^{4e})^{ρ'+κ} · |log ε|^{4eΓ}`
with `e = proposition104SizeExponent + 1`. -/
theorem candidate_card_le_classLog (p : Proposition325Parameters)
    (dimension : 1 ≤ p.scaleDimension)
    (logSmall : (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon|)
    (ell : PositiveCumulantLayerIndex p.L) {s : ℕ}
    (target : ActualPositiveTruncationWholeClass (p.fParameters ell) s)
    (candidate : Candidate (Quotient.out target).1.molecule)
    (candidateClauses : TruncationCountClauses (p.fParameters ell)
      (wholeClassCandidate target candidate)) :
    (Fintype.card (Candidate (Quotient.out target).1.molecule) : ℝ) ≤
      (|Real.log p.epsilon| ^ (4 * ((p.proposition104SizeExponent + 1 : ℕ) : ℝ))) ^
          (truncationLowerRho (Quotient.out target).1 + truncationTopKappa (Quotient.out target).1) *
        |Real.log p.epsilon| ^ (4 * ((p.proposition104SizeExponent + 1 : ℕ) : ℝ) * (p.Gamma : ℝ)) := by
  set q := |Real.log p.epsilon| with qDef
  have qOne : 1 ≤ q := by
    have := Nat.cast_nonneg (α := ℝ) p.Gamma
    linarith
  have qPositive : 0 < q := lt_of_lt_of_le one_pos qOne
  have clauses := truncationCountClauses_of_truncation (Quotient.out target).2.1
  have count := candidate_card_le_log_removalRho p dimension logSmall ell (Quotient.out target).1
    clauses (Quotient.out target).2.1.1 (Quotient.out target).2.1.2.2.2.2.2.2.1 candidate
  have rho := definition71Rho_removal_le p ell candidateClauses
  rw [truncationLowerRho_wholeClassCandidate, truncationTopKappa_wholeClassCandidate] at rho
  set e := p.proposition104SizeExponent + 1 with eDef
  set r := truncationLowerRho (Quotient.out target).1
  set k := truncationTopKappa (Quotient.out target).1
  refine count.trans ?_
  have exponent : 2 * (removal (normalizedSource (Quotient.out target).1
      (Quotient.out target).2.1.1 (Quotient.out target).2.1.2.2.2.2.2.2.1 candidate)).definition71Rho ≤
      4 * (r + k) + 4 * p.Gamma := by
    change 2 * (removal (wholeClassCandidate target candidate)).definition71Rho ≤ _
    omega
  calc
    (q ^ e) ^ (2 * (removal (normalizedSource (Quotient.out target).1
        (Quotient.out target).2.1.1 (Quotient.out target).2.1.2.2.2.2.2.2.1
          candidate)).definition71Rho) ≤ (q ^ e) ^ (4 * (r + k) + 4 * p.Gamma) :=
      pow_le_pow_right₀ (one_le_pow₀ qOne) exponent
    _ = (q ^ (4 * (e : ℝ))) ^ (r + k) * q ^ (4 * (e : ℝ) * (p.Gamma : ℝ)) := by
      have h1 : (4 * (e : ℝ)) = ((4 * e : ℕ) : ℝ) := by push_cast; ring
      have h2 : (4 * (e : ℝ) * (p.Gamma : ℝ)) = ((4 * e * p.Gamma : ℕ) : ℝ) := by push_cast; ring
      rw [h2, h1, Real.rpow_natCast, Real.rpow_natCast]
      ring

/-- **One supplied whole class at the class rate**, with the per-candidate constants of
`candidate_rootScaled_le` and the candidate count absorbed. -/
theorem rootScaled_wholeClassPLUS_le {d Gamma L : ℕ} (hd : 2 ≤ d) {beta Bq : ℝ}
    {Delta : PositiveLayerWidth} (E : EngineAt d Gamma L hd beta Bq Delta)
    {epsilonAbs : ℝ} (rhoAbsorb : RhoLargeLeafAbsorption d E.leafLog epsilonAbs)
    (particleAbsorb : ParticleLargeLeafAbsorption d E.leafLog epsilonAbs)
    {constantsD constantsG : Constants} {epsilonD epsilonG : ℝ}
    (down : DownBranchExportedProducer d Gamma L constantsD epsilonD)
    (caps : Section15Export.CapsProducerNoOBorn d Gamma L constantsG epsilonG)
    {caseBase cStar : ℝ} (caseD : constantsD.caseBase ≤ caseBase)
    (caseG : constantsG.caseBase ≤ caseBase) (starD : constantsD.cStar ≤ cStar)
    (starG : 2 * constantsG.cStar ≤ cStar)
    {epsilonSupport : ℝ}
    (support : ∀ (parameters : Proposition325Parameters),
        parameters.scaleDimension = d → parameters.L = L → 1 ≤ d →
        (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
        parameters.epsilon ≤ epsilonSupport →
        ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
          TruncationCountClauses (parameters.fParameters ell) source →
          InitialLinkSupportSmall d parameters.epsilon
            (initialLinkLabelSet source.molecule).card)
    (p : Proposition325Parameters) (compatible : p.DimensionCompatible d) (sameL : p.L = L)
    (sameGamma : p.Gamma = Gamma) (small : p.epsilon ≤ E.threshold)
    (smallAbs : p.epsilon ≤ epsilonAbs) (smallD : p.epsilon < epsilonD)
    (smallG : p.epsilon < epsilonG) (smallOne : p.epsilon ≤ lOneEpsilonZero d beta)
    (smallSupport : p.epsilon ≤ epsilonSupport)
    (logSmall : (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon|) (tauRange : p.tau.1 ≤ Delta.1)
    (DeltaOne : (Delta.1 : ℝ) ≤ 1)
    (atomSmall : absorbedRateConstant E.leafConstant * (Delta.1 : ℝ) ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (sizeExponent : E.S = ((p.proposition104SizeExponent + 1 : ℕ) : ℝ))
    (two : ∀ n, 1 ≤ n → n ≤ p.L → 2 ≤ p.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (q : TimeDependentDensity d) {A T : ℝ}
    (solution : FiniteIntervalClassicalBoltzmannSolution T f0 q)
    (maxwellian : Boltzmann.Main.maxwellianEssSupBound beta A q T)
    (grid : BlueprintNativeLayerRecursion.nativeGridTime p p.L ≤ T)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (ell : PositiveCumulantLayerIndex p.L)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell.1)
    {s : ℕ} (sLog : (s : ℝ) ≤ |Real.log p.epsilon|)
    (target : ActualPositiveTruncationWholeClass (p.fParameters ell) s)
    (supplied : WholeClassTopSupplied d p.epsilon p.Gamma target) :
    ENNReal.ofReal (p.epsilon ^ (s * (d - 1))) *
        actualPositiveTruncationWholeClassPLUS p.epsilon p.epsilon_positive p.tau
          (actualMeasurableLayerApproximation p hd two f0 finite) .near target ≤
      ENNReal.ofReal (classRate p d (caseBase * absorbedRateConstant E.leafConstant)
        (Delta.1 : ℝ)
        (absorbedLogPower E.leafLog 2 + cStar + 4 * ((p.proposition104SizeExponent + 1 : ℕ) : ℝ))
        (absorbedRootLogPower E.leafLog 2 (2 + 2 * (Gamma : ℝ)) + cStar +
          2 * (Gamma : ℝ) * constantsG.cStar + 2 +
          4 * ((p.proposition104SizeExponent + 1 : ℕ) : ℝ) * (p.Gamma : ℝ))
        (absorbedGain (upsilon d) d constantsG.cThirteen) (wholeClassProfile target)) := by
  have dimension : 1 ≤ p.scaleDimension := by
    change p.scaleDimension = d at compatible
    omega
  set R := classRate p d (caseBase * absorbedRateConstant E.leafConstant) (Delta.1 : ℝ)
    (absorbedLogPower E.leafLog 2 + cStar)
    (absorbedRootLogPower E.leafLog 2 (2 + 2 * (Gamma : ℝ)) + cStar +
      2 * (Gamma : ℝ) * constantsG.cStar + 2)
    (absorbedGain (upsilon d) d constantsG.cThirteen) (wholeClassProfile target) with RDef
  have leafNonnegative : 0 ≤ absorbedRateConstant E.leafConstant :=
    zero_le_one.trans (one_le_absorbedRateConstant _)
  have RNonnegative : 0 ≤ R :=
    classRate_nonneg p d _ _ _ _ (mul_nonneg ((zero_le_one.trans
      constantsD.caseBase_one).trans caseD) leafNonnegative) Delta.1.2
  set e : ℝ := ((p.proposition104SizeExponent + 1 : ℕ) : ℝ) with eDef
  set N := (|Real.log p.epsilon| ^ (4 * e)) ^
      (truncationLowerRho (Quotient.out target).1 + truncationTopKappa (Quotient.out target).1) *
    |Real.log p.epsilon| ^ (4 * e * (p.Gamma : ℝ)) with NDef
  have final : N * R = classRate p d (caseBase * absorbedRateConstant E.leafConstant)
      (Delta.1 : ℝ) (absorbedLogPower E.leafLog 2 + cStar + 4 * e)
      (absorbedRootLogPower E.leafLog 2 (2 + 2 * (Gamma : ℝ)) + cStar +
        2 * (Gamma : ℝ) * constantsG.cStar + 2 + 4 * e * (p.Gamma : ℝ))
      (absorbedGain (upsilon d) d constantsG.cThirteen) (wholeClassProfile target) := by
    rw [NDef, RDef, mul_comm ((|Real.log p.epsilon| ^ (4 * e)) ^ _) _, mul_assoc]
    rw [show truncationLowerRho (Quotient.out target).1 + truncationTopKappa (Quotient.out target).1 =
      (wholeClassProfile target).2.1 + (wholeClassProfile target).2.2 from rfl]
    rw [classRate_log_mul, classRate_rootLog_mul]
  rw [← final]
  rcases wholeClass_zero_or_section15Candidates compatible hd two f0 finite ell sLog target
    supplied with zero | inputs
  · rw [zero, mul_zero]
    exact zero_le
  have supportSmall := support p compatible sameL (by omega) logSmall smallSupport ell
    (Quotient.out target).1 (truncationCountClauses_of_truncation (Quotient.out target).2.1)
  have decomposition := wholeClassPLUS_le_candidate_sum (parameters := p) hd two f0 finite
    target supportSmall
  have perCandidate (candidate : Candidate (Quotient.out target).1.molecule) :=
    candidate_rootScaled_le hd E rhoAbsorb particleAbsorb down caps caseD caseG starD starG p
      compatible sameL sameGamma small smallAbs smallD smallG smallOne logSmall tauRange DeltaOne
      atomSmall sizeExponent two f0 finite q solution maxwellian grid solutionBound ell before sLog
      target candidate (inputs candidate)
  have count : (Fintype.card (Candidate (Quotient.out target).1.molecule) : ℝ) ≤ N := by
    by_cases empty : IsEmpty (Candidate (Quotient.out target).1.molecule)
    · rw [Fintype.card_eq_zero, Nat.cast_zero, NDef]
      positivity
    · obtain ⟨candidate⟩ := not_isEmpty_iff.mp empty
      exact candidate_card_le_classLog p dimension logSmall ell target candidate
        (inputs candidate).1.1
  calc
    ENNReal.ofReal (p.epsilon ^ (s * (d - 1))) *
        actualPositiveTruncationWholeClassPLUS p.epsilon p.epsilon_positive p.tau
          (actualMeasurableLayerApproximation p hd two f0 finite) .near target
        ≤ ENNReal.ofReal (p.epsilon ^ (s * (d - 1))) *
          ∑ candidate : Candidate (Quotient.out target).1.molecule, _ :=
      mul_le_mul' le_rfl decomposition
    _ = ∑ candidate : Candidate (Quotient.out target).1.molecule,
          ENNReal.ofReal (p.epsilon ^ (s * (d - 1))) * _ := Finset.mul_sum _ _ _
    _ ≤ ∑ _candidate : Candidate (Quotient.out target).1.molecule, ENNReal.ofReal R :=
      Finset.sum_le_sum fun candidate _ => perCandidate candidate
    _ = ENNReal.ofReal ((Fintype.card (Candidate (Quotient.out target).1.molecule) : ℝ) * R) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (N * R) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right count RNonnegative)

end

end Boltzmann.Estimates.Section15SuppliedClassRateBranches
