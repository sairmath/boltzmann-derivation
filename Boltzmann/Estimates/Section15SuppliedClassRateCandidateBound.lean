module

public import Boltzmann.Estimates.Section15SuppliedClassRateBranchesCarrier
public import Boltzmann.Estimates.Section15SuppliedClassRateRemovalIdentity
public import Boltzmann.Estimates.Section15SuppliedClassRateLOne

/-!
# Section 15 supplied class rate: one Proposition 10.1 candidate at the class rate

Locked source: arXiv:2408.07818v3, printed page 178 (proof of Proposition 6.3 assuming
Proposition 15.1: fix one class `M`, remove the isolated empty top roots, then run the
Chapter 15 operation sequence of the selected alternative through "the same proof of
Proposition 6.2" (Section 9.2)), Proposition 10.1 (the candidates of the initial links), and
(3.19)/(6.1) for `‖f^A((ℓ−1)τ)‖_{L¹}`.

For one candidate `N` of the quotient-out representative `M` of a whole class (with the
Chapter 15 inputs), the root-scaled normalized whole integral of its regular input is bounded
by the page-178 class rate with the common constants:

1. the removal identity (`rootScaled_removal_identity`) factors it as
   `‖f^A((ℓ−1)τ)‖_{L¹}^{|J|} · ε^{(d−1)s°} I(N°)`;
2. `‖f^A((ℓ−1)τ)‖_{L¹}^{|J|} ≤ |log ε|^2` (`layerLOneNorm_topStartTime_pow_le_log_sq`,
   `|J| ≤ s ≤ |log ε|`);
3. `ε^{(d−1)s°} I(N°)` is bounded by the branch of (3.7) and the page-178 selection:
   `down_branch_bound`, `carrierLarge_branch_bound`, `carrierParticle_branch_bound`;
4. the class-rate monotonicity puts the three branch constants under common ones.

Nonclaims: the class sum over candidates and the final constants are not chosen here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15SuppliedClassRateBranches

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.HardSphere.Proposition97Qualified
open Kinetic RawIncidence
open Section92InitialLinkCandidateData
open BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open Section6ActualPositiveLayerTruncationClassReadback
open Section15QuantitativeClassSum Section15RateAbsorption Section15ClassCoverage
open Section15QuantitativeCount Section15QuantitativeTree Section15QuantitativeTreeRemoval
open Section15ActualFullTruncationCountClassBridge
open Section15SuppliedClassRateSourceRate Section15SuppliedClassRateCore
open Section15SuppliedClassRateExports Section15SuppliedClassRateCandidates
open Section15SuppliedClassRateRemoval Section15SuppliedClassRateLOne
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- The branch rate under the common constants: monotonicity in the case base, the count
constant and the extra root logarithm. -/
theorem branchRate_le_common (p : Proposition325Parameters) (d : ℕ)
    {leafConstant Delta logBase rootBase gain caseBase caseBase' cStar cStar' extra extra' : ℝ}
    (profile : ℕ × ℕ × ℕ) (logOne : 1 ≤ |Real.log p.epsilon|)
    (caseNonnegative : 0 ≤ caseBase) (leafNonnegative : 0 ≤ absorbedRateConstant leafConstant)
    (DeltaNonnegative : 0 ≤ Delta)
    (caseLe : caseBase ≤ caseBase') (starLe : cStar ≤ cStar') (extraLe : extra ≤ extra') :
    classRate p d (caseBase * absorbedRateConstant leafConstant) Delta (logBase + cStar)
        (rootBase + cStar + extra) gain profile ≤
      classRate p d (caseBase' * absorbedRateConstant leafConstant) Delta (logBase + cStar')
        (rootBase + cStar' + extra') gain profile :=
  classRate_mono p d profile logOne (mul_nonneg caseNonnegative leafNonnegative) DeltaNonnegative
    (mul_le_mul_of_nonneg_right caseLe leafNonnegative) (by linarith) (by linarith) le_rfl

/-- **One candidate at the class rate.** -/
theorem candidate_rootScaled_le {d Gamma L : ℕ} (hd : 2 ≤ d) {beta Bq : ℝ}
    {Delta : PositiveLayerWidth} (E : EngineAt d Gamma L hd beta Bq Delta)
    {epsilonAbs : ℝ} (rhoAbsorb : RhoLargeLeafAbsorption d E.leafLog epsilonAbs)
    (particleAbsorb : ParticleLargeLeafAbsorption d E.leafLog epsilonAbs)
    {constantsD constantsG : Constants} {epsilonD epsilonG : ℝ}
    (down : DownBranchExportedProducer d Gamma L constantsD epsilonD)
    (caps : Section15Export.CapsProducerNoOBorn d Gamma L constantsG epsilonG)
    {caseBase cStar : ℝ} (caseD : constantsD.caseBase ≤ caseBase)
    (caseG : constantsG.caseBase ≤ caseBase) (starD : constantsD.cStar ≤ cStar)
    (starG : 2 * constantsG.cStar ≤ cStar)
    (p : Proposition325Parameters) (compatible : p.DimensionCompatible d) (sameL : p.L = L)
    (sameGamma : p.Gamma = Gamma) (small : p.epsilon ≤ E.threshold)
    (smallAbs : p.epsilon ≤ epsilonAbs) (smallD : p.epsilon < epsilonD)
    (smallG : p.epsilon < epsilonG) (smallOne : p.epsilon ≤ lOneEpsilonZero d beta)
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
    (candidate : Candidate (Quotient.out target).1.molecule)
    (inputs : Section15ClassInputs p d ell (wholeClassCandidate target candidate)) :
    ENNReal.ofReal (p.epsilon ^ (s * (d - 1))) *
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (Quotient.out target).1.molecule.data.incidence p.epsilon) *
          ∫⁻ raw, ENNReal.ofReal
            ((wholeClassCandidateInput (parameters := p) hd two f0 finite target
              candidate).originalPlusQ
              ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
                (Quotient.out target).2.2.1).symm raw))
            ∂ActualNativeFreeSpine.actualSource (Quotient.out target).1.molecule.data
              (Quotient.out target).1.molecule.wellFormed d p.epsilon) ≤
      ENNReal.ofReal (classRate p d (caseBase * absorbedRateConstant E.leafConstant)
        (Delta.1 : ℝ) (absorbedLogPower E.leafLog 2 + cStar)
        (absorbedRootLogPower E.leafLog 2 (2 + 2 * (Gamma : ℝ)) + cStar +
          2 * (Gamma : ℝ) * constantsG.cStar + 2)
        (absorbedGain (upsilon d) d constantsG.cThirteen) (wholeClassProfile target)) := by
  set source := wholeClassCandidate target candidate with sourceDef
  set input := wholeClassCandidateInput (parameters := p) hd two f0 finite target candidate
    with inputDef
  have logOne : 1 ≤ |Real.log p.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) p.Gamma
    linarith
  have horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T := by
    simpa only [BlueprintNativeLayerRecursion.nativeGridTime, NNReal.coe_mul,
      NNReal.coe_natCast] using grid
  have ellOne : 1 ≤ ell.1 := (Finset.mem_Icc.mp ell.2).1
  have top : source.molecule.data.layers.bounds.ellHi = ell.1 :=
    (Quotient.out target).2.1.2.1
  -- 1. the removal identity
  have identity := rootScaled_removal_identity source p.epsilon_positive input
  rw [rootCard_wholeClassCandidate target candidate] at identity
  -- 2. the L¹ factor
  have isolated : ((isoLines source).card : ℝ) ≤ |Real.log p.epsilon| := by
    have roots := removal_rootCard source
    rw [rootCard_wholeClassCandidate target candidate] at roots
    have natural : (isoLines source).card ≤ s := by omega
    exact (Nat.cast_le.mpr natural).trans sLog
  have lOne := layerLOneNorm_topStartTime_pow_le_log_sq p hd two f0 finite E.betaPositive
    solution maxwellian grid before ellOne source top smallOne _ isolated
  -- 3. the branch of the removed class
  have profileEq : ((removal source).molecule.data.incidence.atomCount,
      truncationLowerRho source, truncationTopKappa source) = wholeClassProfile target := by
    rw [removal_atomCount, truncationLowerRho_wholeClassCandidate]
    rfl
  have leafNonnegative : 0 ≤ absorbedRateConstant E.leafConstant :=
    zero_le_one.trans (one_le_absorbedRateConstant _)
  have caseDNonnegative : 0 ≤ constantsD.caseBase := zero_le_one.trans constantsD.caseBase_one
  have caseGNonnegative : 0 ≤ constantsG.caseBase := zero_le_one.trans constantsG.caseBase_one
  have extraNonnegative : (0 : ℝ) ≤ 2 * (Gamma : ℝ) * constantsG.cStar := by
    have := zero_le_one.trans constantsG.cStar_one
    positivity
  have DeltaNonnegative : (0 : ℝ) ≤ (Delta.1 : ℝ) := Delta.1.2
  have branch : ENNReal.ofReal (p.epsilon ^ (Proposition97Blueprint.rootCard (removal source) *
        (d - 1))) *
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (removal source).molecule.data.incidence p.epsilon) *
          ∫⁻ raw, ENNReal.ofReal ((removalInput input).originalPlusQ
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
              (removalInput input).full).symm raw))
            ∂ActualNativeFreeSpine.actualSource (removal source).molecule.data
              (removal source).molecule.wellFormed d p.epsilon) ≤
      ENNReal.ofReal (classRate p d (caseBase * absorbedRateConstant E.leafConstant)
        (Delta.1 : ℝ) (absorbedLogPower E.leafLog 2 + cStar)
        (absorbedRootLogPower E.leafLog 2 (2 + 2 * (Gamma : ℝ)) + cStar +
          2 * (Gamma : ℝ) * constantsG.cStar)
        (absorbedGain (upsilon d) d constantsG.cThirteen) (wholeClassProfile target)) := by
    rw [← profileEq]
    by_cases large : TopRecollisionLarge p.Gamma source
    · by_cases selection : upsilon d / 2 + ((d : ℝ) - 1) * (truncationTopKappa source : ℝ) ≤
          constantsG.cThirteen⁻¹ * (truncationLowerRho source : ℝ) - 2 * ((d : ℝ) - 1)
      · refine (carrierLarge_branch_bound hd E rhoAbsorb caps p compatible sameL sameGamma small
          smallAbs smallG logSmall tauRange DeltaOne sizeExponent two f0 finite q ell before T
          horizon solutionBound source inputs large selection (removalInput input) rfl rfl
          rfl).trans ?_
        exact ENNReal.ofReal_le_ofReal (branchRate_le_common p d _ logOne caseGNonnegative
          leafNonnegative DeltaNonnegative caseG starG le_rfl)
      · refine (down_branch_bound hd E rhoAbsorb down constantsG.cThirteen_pos p compatible sameL
          sameGamma small smallAbs smallD logSmall tauRange DeltaOne sizeExponent two f0 finite q
          ell before T horizon solutionBound source inputs large (lt_of_not_ge selection)
          (removalInput input) rfl rfl rfl).trans ?_
        exact ENNReal.ofReal_le_ofReal (branchRate_le_common p d _ logOne caseDNonnegative
          leafNonnegative DeltaNonnegative caseD starD extraNonnegative)
    · have rootTerminal : Proposition97Blueprint.rootCard source ≤ p.A p.L := by
        rw [rootCard_wholeClassCandidate target candidate]
        exact (p.A_terminal_spec s).mpr sLog
      refine (carrierParticle_branch_bound hd E particleAbsorb caps p compatible sameL sameGamma
        small smallAbs smallG logSmall tauRange atomSmall sizeExponent two f0 finite q ell before T
        horizon solutionBound source inputs large rootTerminal (removalInput input) rfl rfl
        rfl).trans ?_
      exact ENNReal.ofReal_le_ofReal (branchRate_le_common p d _ logOne caseGNonnegative
        leafNonnegative DeltaNonnegative caseG starG le_rfl)
  -- 4. combine
  have rateNonnegative : 0 ≤ classRate p d (caseBase * absorbedRateConstant E.leafConstant)
      (Delta.1 : ℝ) (absorbedLogPower E.leafLog 2 + cStar)
      (absorbedRootLogPower E.leafLog 2 (2 + 2 * (Gamma : ℝ)) + cStar +
        2 * (Gamma : ℝ) * constantsG.cStar)
      (absorbedGain (upsilon d) d constantsG.cThirteen) (wholeClassProfile target) :=
    classRate_nonneg p d _ _ _ _ (mul_nonneg (caseDNonnegative.trans caseD) leafNonnegative)
      DeltaNonnegative
  calc
    _ = _ := identity
    _ ≤ ENNReal.ofReal (|Real.log p.epsilon| ^ (2 : ℝ)) * ENNReal.ofReal (classRate p d
          (caseBase * absorbedRateConstant E.leafConstant)
          (Delta.1 : ℝ) (absorbedLogPower E.leafLog 2 + cStar)
          (absorbedRootLogPower E.leafLog 2 (2 + 2 * (Gamma : ℝ)) + cStar +
            2 * (Gamma : ℝ) * constantsG.cStar)
          (absorbedGain (upsilon d) d constantsG.cThirteen) (wholeClassProfile target)) :=
      mul_le_mul' lOne branch
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), classRate_rootLog_mul]

end

end Boltzmann.Estimates.Section15SuppliedClassRateBranches
