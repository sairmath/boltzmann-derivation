module

public import Boltzmann.Estimates.Section15SuppliedClassRateBranches

/-!
# Section 15 supplied class rate: the artificial-root sequences at the class rate

Locked source: arXiv:2408.07818v3, printed page 178 (proof of Proposition 6.3 assuming
Proposition 15.1, Case 2: Proposition 9.7 for the regular family on `M` with `j ≤ 2` artificial
root lines, the cost `−(d−1)` per artificial root, (15.4); the particle-large alternative of
(3.7), paid by the time factor), and the per-leaf (9.81) of Section 9.2 (printed p. 90).

The per-leaf engine runs on the artificial-root carrier `C = M°^{+j}` of the proved composites
(`artificialRootComposite`, `particleLargeComposite`), with the proved Chapter 15 caps Output
and its two per-leaf exports (`Section15Export.CapsProducerNoOBorn.perLeaf`). The carrier
carries the integral of `M°` (`carrier_normalized_eq`). Its (9.51)
`C13⁻¹ρ(C) ≤ (υ/2)#good + (d−1)(s(C) − #bad)`, with `s(C) = s° + (2 − κ)`, is read at the roots
`s°` of `M°`, losing at most `2(d−1)`:

* `carrierLarge_branch_bound`: `Γ < ρ(Mℓ)` with the artificial-root bound selected
  (`υ/2 + (d−1)κ ≤ C13⁻¹ρ' − 2(d−1)`), giving (15.2') through `strong_le_max_twoRoots`;
* `carrierParticle_branch_bound`: `¬ Γ < ρ(Mℓ)`, ledger `C13⁻¹(ρ' + κ) − 2(d−1)`, with the size
  certificate `Λℓ < 2|M°| + s` (`particleLargeSize`) and the particle-large absorption.

The carrier's leaf count `C^m |log ε|^{C*ρ(C)}` is at most
`C^m |log ε|^{2C*(1+ρ'+κ)} · |log ε|^{2ΓC*}` since `ρ(C) ≤ 2ρ' + κ + 2 + 2Γ`.

Nonclaims: the removal identity, the candidate decomposition and the class sum are not used
here; nothing about Proposition 6.3 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15SuppliedClassRateBranches

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.HardSphere.Proposition97Qualified
open Kinetic RawIncidence
open Section92ActualCandidateLeafSum Section92ActualNinePointTwoAssembly
open Section92ActualLinkDeficitAbsorptionB Section92ActualPerLeafRateB
open Section92ActualCoveredWordFullAssemblyB Section92ActualCoveredWordVelocityTailB
open Section92ActualOBornEmptyEnds
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open Section92TruncationMemberFacts Section92TruncationMemberInputs
open Boltzmann.Molecule.Section15Quantitative
open Section15QuantitativeClassSum Section15RateAbsorption Section15ClassCoverage
open Section15QuantitativeCount Section15QuantitativeTree Section15QuantitativeTreeRemoval
open Section15QuantitativeTreeArtificialRoot Section15QuantitativeTreeParticleLarge
open Section15SuppliedClassRateLeafSum Section15SuppliedClassRateSourceRate
open Section15SuppliedClassRateCore Section15SuppliedClassRateFacts
open Section15SuppliedClassRateExports Section15SuppliedClassRateCarrier
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ## Shared steps of the carrier route -/

/-- The carrier's leaf count, read at the class profile with one extra root logarithm. -/
theorem carrier_leafCount {d : ℕ} {epsilon : ℝ} {constants : Constants} {C : InitialGainMolecule}
    {word : Word C d} (logOne : 1 ≤ |Real.log epsilon|) {rhoPrime kappa Gamma : ℕ}
    (count : (Fintype.card (Leaf word) : ℝ) ≤
      constants.caseBase ^ C.molecule.data.incidence.atomCount *
        Real.rpow |Real.log epsilon| (constants.cStar * (C.definition71Rho : ℝ)))
    (rhoUpper : C.definition71Rho ≤ 2 * rhoPrime + kappa + 2 + 2 * Gamma) :
    (Fintype.card (Leaf word) : ℝ) ≤
      constants.caseBase ^ C.molecule.data.incidence.atomCount *
        Real.rpow |Real.log epsilon|
          ((2 * constants.cStar) * (1 + (rhoPrime : ℝ) + (kappa : ℝ))) *
        |Real.log epsilon| ^ (2 * (Gamma : ℝ) * constants.cStar) := by
  have logPositive : 0 < |Real.log epsilon| := lt_of_lt_of_le one_pos logOne
  have starOne := constants.cStar_one
  have baseNonnegative : 0 ≤ constants.caseBase ^ C.molecule.data.incidence.atomCount :=
    pow_nonneg (zero_le_one.trans constants.caseBase_one) _
  refine count.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ baseNonnegative
  simp only [Real.rpow_eq_pow]
  rw [← Real.rpow_add logPositive]
  apply Real.rpow_le_rpow_of_exponent_le logOne
  have cast : (C.definition71Rho : ℝ) ≤
      2 * (rhoPrime : ℝ) + (kappa : ℝ) + 2 + 2 * (Gamma : ℝ) := by exact_mod_cast rhoUpper
  have kappaNonnegative : (0 : ℝ) ≤ (kappa : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- The carrier's (9.51), read at the roots of `M°`: if `s(C) = s° + (2 − κ)`, then
`C13⁻¹ρ(C) − 2(d−1) ≤ (υ/2)#good + (d−1)(s° − #bad)`. -/
theorem carrier_budget_ge {d : ℕ} (hd : 2 ≤ d) {Cthirteen rho : ℝ} {good bad roots carrierRoots kappa : ℕ}
    (rootsEq : carrierRoots = roots + (2 - kappa))
    (estimate : Cthirteen⁻¹ * rho - 0 ≤
      upsilon d / 2 * (good : ℝ) + ((d : ℝ) - 1) * ((carrierRoots : ℝ) - (bad : ℝ))) :
    Cthirteen⁻¹ * rho - 2 * ((d : ℝ) - 1) ≤ budget (upsilon d) d good roots bad := by
  unfold budget
  have dimension : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have extra : ((2 - kappa : ℕ) : ℝ) ≤ 2 := by
    have : 2 - kappa ≤ 2 := Nat.sub_le 2 kappa
    exact_mod_cast this
  have extraNonnegative : (0 : ℝ) ≤ ((2 - kappa : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [rootsEq] at estimate
  push_cast at estimate
  nlinarith

/-! ## The artificial-root sequence in the branch `Γ < ρ(Mℓ)` -/

/-- **The artificial-root sequence at the class rate, branch `Γ < ρ(Mℓ)`.** With the
artificial-root bound selected (`υ/2 + (d−1)κ ≤ C13⁻¹ρ' − 2(d−1)`, `C13` the caps constant), the
root-scaled normalized whole integral of `M°` with an aligned regular input is at most the
page-178 class rate at `(|M°|, ρ', κ)` with the caps case base and the doubled caps count
constant, and the extra root logarithm `2ΓC*`. -/
theorem carrierLarge_branch_bound {d Gamma L : ℕ} (hd : 2 ≤ d) {beta Bq : ℝ}
    {Delta : PositiveLayerWidth} (E : EngineAt d Gamma L hd beta Bq Delta)
    {epsilonAbs : ℝ} (absorb : RhoLargeLeafAbsorption d E.leafLog epsilonAbs)
    {constants : Constants} {epsilonG : ℝ}
    (caps : Section15Export.CapsProducerNoOBorn d Gamma L constants epsilonG)
    (p : Proposition325Parameters) (compatible : p.DimensionCompatible d) (sameL : p.L = L)
    (sameGamma : p.Gamma = Gamma) (small : p.epsilon ≤ E.threshold)
    (smallAbs : p.epsilon ≤ epsilonAbs) (smallG : p.epsilon < epsilonG)
    (logSmall : (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon|) (tauRange : p.tau.1 ≤ Delta.1)
    (DeltaOne : (Delta.1 : ℝ) ≤ 1)
    (sizeExponent : E.S = ((p.proposition104SizeExponent + 1 : ℕ) : ℝ))
    (two : ∀ n, 1 ≤ n → n ≤ p.L → 2 ≤ p.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (q : TimeDependentDensity d) (ell : PositiveCumulantLayerIndex p.L)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell.1) (T : ℝ)
    (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (source : InitialGainMolecule) (inputs : Section15ClassInputs p d ell source)
    (large : TopRecollisionLarge p.Gamma source)
    (selection : upsilon d / 2 + ((d : ℝ) - 1) * (truncationTopKappa source : ℝ) ≤
      constants.cThirteen⁻¹ * (truncationLowerRho source : ℝ) - 2 * ((d : ℝ) - 1))
    (input : QualifiedSourceInput (removal source) .regular d p.epsilon)
    (aligned : input.tau = p.tau)
    (density : input.fA = actualMeasurableLayerApproximation p hd two f0 finite)
    (canonical : input.presentations =
      (removal source).molecule.wellFormed.definition73AtomBranchPresentationFamily) :
    ENNReal.ofReal (p.epsilon ^ (Proposition97Blueprint.rootCard (removal source) * (d - 1))) *
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (removal source).molecule.data.incidence p.epsilon) *
          ∫⁻ raw, ENNReal.ofReal (input.originalPlusQ
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))
            ∂ActualNativeFreeSpine.actualSource (removal source).molecule.data
              (removal source).molecule.wellFormed d p.epsilon) ≤
      ENNReal.ofReal (classRate p d (constants.caseBase * absorbedRateConstant E.leafConstant)
        (Delta.1 : ℝ) (absorbedLogPower E.leafLog 2 + 2 * constants.cStar)
        (absorbedRootLogPower E.leafLog 2 (2 + 2 * (Gamma : ℝ)) + 2 * constants.cStar +
          2 * (Gamma : ℝ) * constants.cStar)
        (absorbedGain (upsilon d) d constants.cThirteen)
        ((removal source).molecule.data.incidence.atomCount, truncationLowerRho source,
          truncationTopKappa source)) := by
  obtain ⟨qualified, _rootCap, links, _provenance⟩ := inputs
  have truncation : source.ExactIsFTruncationErrorRepresentative (p.fParameters ell) :=
    (exactIsFTruncationErrorRepresentative_iff _ _).mpr qualified
  have clauses := truncationCountClauses_of_truncation truncation
  have dimension : 1 ≤ p.scaleDimension := by
    change p.scaleDimension = d at compatible
    omega
  have logOne : 1 ≤ |Real.log p.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) p.Gamma
    linarith
  obtain ⟨chosen, member, rootsEq, _rhoPrimeEq, rhoLower, rhoUpper⟩ :=
    artificialRootComposite p ell source clauses qualified.2 large links.1 links.2
  let carrier := artificialRoot (removal source) chosen.lines
  let carrierInputC := carrierInput chosen.lines input
  obtain ⟨output, _lowerNoWeak, _traces, separated, noOBorn⟩ :=
    Section15Export.CapsProducerNoOBorn.perLeaf caps p compatible sameL sameGamma smallG ell
      carrier member carrierInputC aligned
  let core := output.toPerLeafCore
  have rhoOne : 1 ≤ carrier.definition71Rho :=
    one_le_definition71Rho_artificialRoot_of_selection chosen
  have estimate (leaf : Leaf core.word) := output.estimate leaf
  have count954 : ∀ leaf : Leaf core.word, Eq954LeafCountBoundCore 10 core leaf := by
    intro leaf
    apply Section15Export.eq954LeafCountBoundCore_mono (by norm_num : 6 ≤ 10)
    apply Section15Export.eq954_six_of_ledger_nonneg core leaf rhoOne
    have bound : constants.cThirteen⁻¹ * (carrier.definition71Rho : ℝ) - 0 ≤
        upsilon d / 2 * (goodCount carrierInputC output.word leaf : ℝ) +
          ((d : ℝ) - 1) * ((Proposition97Blueprint.rootCard carrier : ℝ) -
            (badCount output.word leaf : ℝ)) := estimate leaf
    have rhoNonnegative : 0 ≤ constants.cThirteen⁻¹ * (carrier.definition71Rho : ℝ) :=
      mul_nonneg (inv_nonneg.mpr constants.cThirteen_pos.le) (Nat.cast_nonneg _)
    change 0 ≤ upsilon d / 2 * (goodCount carrierInputC output.word leaf : ℝ) +
      ((d : ℝ) - 1) * ((Proposition97Blueprint.rootCard carrier : ℝ) -
        (badCount output.word leaf : ℝ))
    linarith
  have facts := perLeafSourceFacts_artificialRoot_of_selection p two ell truncation chosen
  have lines : (carrier.molecule.data.incidence.lineCount : ℝ) ≤ |Real.log p.epsilon| ^ E.S := by
    rw [sizeExponent, Real.rpow_natCast]
    exact lineCount_artificialRoot_cast_le p dimension logSmall ell truncation chosen.lines
  have atoms : (carrier.molecule.data.incidence.atomCount : ℝ) ≤ |Real.log p.epsilon| ^ E.S := by
    rw [sizeExponent, Real.rpow_natCast]
    exact atomCount_artificialRoot_cast_le p dimension logSmall ell truncation chosen.lines
  have noTwo := noTwoOvSegments_artificialRoot links.1 chosen.lines
  have highest : carrier.molecule.data.layers.bounds.ellHi ≤ ell.1 :=
    (ellHi_artificialRoot p ell truncation chosen.lines).le
  obtain ⟨unpaid, sides, leafSum⟩ :=
    normalized_originalPlus_le_leafScalarDeficit_sum_of_facts hd E.cappedAt E.reserve E.S
      E.betaPositive E.reservePositive E.reserveUpper E.reserveRoom E.capRoom E.BqNonnegative
      E.C₀Positive E.K₀Nonnegative p compatible sameL sameGamma small logSmall tauRange two f0
      finite carrier constants carrierInputC ell facts aligned density rhoOne
      lines atoms core noTwo separated noOBorn count954 q ell.1 before highest T horizon
      solutionBound carrier.molecule.wellFormed.parentAcyclic.definition73AtomLinearization
  change _ ≤ ∑ leaf : Leaf core.word, _ at leafSum
  -- the roots of the carrier
  have rootsRemoval := removal_rootCard source
  have rootsCarrier : Proposition97Blueprint.rootCard carrier + (isoLines source).card =
      Proposition97Blueprint.rootCard source + (2 - truncationTopKappa source) := rootsEq
  have carrierRoots : Proposition97Blueprint.rootCard carrier =
      Proposition97Blueprint.rootCard (removal source) + (2 - truncationTopKappa source) := by
    omega
  have ledgerBound : ∀ leaf : Leaf output.word, 2 * upsilon d / 5 + strongCoefficient (upsilon d) d *
      (constants.cThirteen⁻¹ * (truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ)) ≤
        budget (upsilon d) d (goodCount carrierInputC output.word leaf)
          (Proposition97Blueprint.rootCard (removal source)) (badCount output.word leaf) := by
    intro leaf
    have strong := strong_le_max_twoRoots (C := constants.cThirteen)
      (rho := (truncationLowerRho source : ℝ)) (kappa := (truncationTopKappa source : ℝ)) hd
      (upsilon_pos d).le (RawIncidence.upsilon_lt_one d).le
      (mul_nonneg (inv_nonneg.mpr constants.cThirteen_pos.le) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
    rw [max_eq_left selection] at strong
    have budgetBound := carrier_budget_ge hd carrierRoots (estimate leaf)
    have rhoCast : (truncationLowerRho source : ℝ) ≤ (carrier.definition71Rho : ℝ) := by
      exact_mod_cast rhoLower
    have scaled : constants.cThirteen⁻¹ * (truncationLowerRho source : ℝ) ≤
        constants.cThirteen⁻¹ * (carrier.definition71Rho : ℝ) :=
      mul_le_mul_of_nonneg_left rhoCast (inv_nonneg.mpr constants.cThirteen_pos.le)
    linarith
  have count := carrier_leafCount (Gamma := Gamma) logOne output.leafCount
    (by rw [← sameGamma]; exact rhoUpper)
  have rhoBound : (carrier.definition71Rho : ℝ) ≤
      2 * (1 + (truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ)) +
        (2 + 2 * (Gamma : ℝ)) := by
    have cast : (carrier.definition71Rho : ℝ) ≤
        2 * (truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ) + 2 +
          2 * (p.Gamma : ℝ) := by exact_mod_cast rhoUpper
    rw [sameGamma] at cast
    have kappa : (0 : ℝ) ≤ (truncationTopKappa source : ℝ) := Nat.cast_nonneg _
    linarith
  have presentationsEq : carrierInputC.presentations =
      carrier.molecule.wellFormed.definition73AtomBranchPresentationFamily := canonical
  rw [presentationsEq] at leafSum
  unfold ActualNativeFreeSpine.actualSource
  exact rootScaled_leafSum_le_classRate_rhoLarge absorb p smallAbs E.leafConstant_nonneg
    Delta.2 DeltaOne constants.cThirteen_pos (by norm_num) (by positivity) rhoBound
    (fun leaf => goodCount carrierInputC output.word leaf) (fun leaf => badCount output.word leaf)
    unpaid (fun leaf => (sides leaf).1) (fun leaf => (sides leaf).2) ledgerBound count _ leafSum

/-! ## The particle-large branch -/

/-- **The particle-large branch at the class rate.** In the alternative `¬ Γ < ρ(Mℓ)` (so
`Λℓ < |p(Mℓ)|`), with `s ≤ A_L` and the per-atom smallness `max 1 C · Δ^{1/9} ≤ 1/2`, the
root-scaled normalized whole integral of `M°` with an aligned regular input is at most the
page-178 class rate at `(|M°|, ρ', κ)` with the caps case base and the doubled caps count
constant, and the extra root logarithm `2ΓC*`. The ledger is `C13⁻¹(ρ' + κ) − 2(d−1)`; its
deficit is paid by the time factor through the size certificate `Λℓ < 2|M°| + s`. -/
theorem carrierParticle_branch_bound {d Gamma L : ℕ} (hd : 2 ≤ d) {beta Bq : ℝ}
    {Delta : PositiveLayerWidth} (E : EngineAt d Gamma L hd beta Bq Delta)
    {epsilonAbs : ℝ} (absorb : ParticleLargeLeafAbsorption d E.leafLog epsilonAbs)
    {constants : Constants} {epsilonG : ℝ}
    (caps : Section15Export.CapsProducerNoOBorn d Gamma L constants epsilonG)
    (p : Proposition325Parameters) (compatible : p.DimensionCompatible d) (sameL : p.L = L)
    (sameGamma : p.Gamma = Gamma) (small : p.epsilon ≤ E.threshold)
    (smallAbs : p.epsilon ≤ epsilonAbs) (smallG : p.epsilon < epsilonG)
    (logSmall : (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon|) (tauRange : p.tau.1 ≤ Delta.1)
    (atomSmall : absorbedRateConstant E.leafConstant * (Delta.1 : ℝ) ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (sizeExponent : E.S = ((p.proposition104SizeExponent + 1 : ℕ) : ℝ))
    (two : ∀ n, 1 ≤ n → n ≤ p.L → 2 ≤ p.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (q : TimeDependentDensity d) (ell : PositiveCumulantLayerIndex p.L)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell.1) (T : ℝ)
    (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (source : InitialGainMolecule) (inputs : Section15ClassInputs p d ell source)
    (notLarge : ¬ TopRecollisionLarge p.Gamma source)
    (rootTerminal : Proposition97Blueprint.rootCard source ≤ p.A p.L)
    (input : QualifiedSourceInput (removal source) .regular d p.epsilon)
    (aligned : input.tau = p.tau)
    (density : input.fA = actualMeasurableLayerApproximation p hd two f0 finite)
    (canonical : input.presentations =
      (removal source).molecule.wellFormed.definition73AtomBranchPresentationFamily) :
    ENNReal.ofReal (p.epsilon ^ (Proposition97Blueprint.rootCard (removal source) * (d - 1))) *
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (removal source).molecule.data.incidence p.epsilon) *
          ∫⁻ raw, ENNReal.ofReal (input.originalPlusQ
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))
            ∂ActualNativeFreeSpine.actualSource (removal source).molecule.data
              (removal source).molecule.wellFormed d p.epsilon) ≤
      ENNReal.ofReal (classRate p d (constants.caseBase * absorbedRateConstant E.leafConstant)
        (Delta.1 : ℝ) (absorbedLogPower E.leafLog 2 + 2 * constants.cStar)
        (absorbedRootLogPower E.leafLog 2 (2 + 2 * (Gamma : ℝ)) + 2 * constants.cStar +
          2 * (Gamma : ℝ) * constants.cStar)
        (absorbedGain (upsilon d) d constants.cThirteen)
        ((removal source).molecule.data.incidence.atomCount, truncationLowerRho source,
          truncationTopKappa source)) := by
  obtain ⟨qualified, rootCap, links, _provenance⟩ := inputs
  have truncation : source.ExactIsFTruncationErrorRepresentative (p.fParameters ell) :=
    (exactIsFTruncationErrorRepresentative_iff _ _).mpr qualified
  have clauses := truncationCountClauses_of_truncation truncation
  have dimension : 1 ≤ p.scaleDimension := by
    change p.scaleDimension = d at compatible
    omega
  have logOne : 1 ≤ |Real.log p.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) p.Gamma
    linarith
  have ellLe : ell.1 ≤ p.L := (Finset.mem_Icc.mp ell.2).2
  obtain ⟨chosen, member, rootsEq, _rhoPrimeEq, rhoLower, rhoUpper⟩ :=
    particleLargeComposite p ell source clauses qualified.2 rootCap links.1 links.2
  let carrier := artificialRoot (removal source) chosen.lines
  let carrierInputC := carrierInput chosen.lines input
  obtain ⟨output, _lowerNoWeak, _traces, separated, noOBorn⟩ :=
    Section15Export.CapsProducerNoOBorn.perLeaf caps p compatible sameL sameGamma smallG ell
      carrier member carrierInputC aligned
  let core := output.toPerLeafCore
  have rhoOne : 1 ≤ carrier.definition71Rho :=
    one_le_definition71Rho_artificialRoot_of_selection chosen
  have estimate (leaf : Leaf core.word) := output.estimate leaf
  have count954 : ∀ leaf : Leaf core.word, Eq954LeafCountBoundCore 10 core leaf := by
    intro leaf
    apply Section15Export.eq954LeafCountBoundCore_mono (by norm_num : 6 ≤ 10)
    apply Section15Export.eq954_six_of_ledger_nonneg core leaf rhoOne
    have bound : constants.cThirteen⁻¹ * (carrier.definition71Rho : ℝ) - 0 ≤
        upsilon d / 2 * (goodCount carrierInputC output.word leaf : ℝ) +
          ((d : ℝ) - 1) * ((Proposition97Blueprint.rootCard carrier : ℝ) -
            (badCount output.word leaf : ℝ)) := estimate leaf
    have rhoNonnegative : 0 ≤ constants.cThirteen⁻¹ * (carrier.definition71Rho : ℝ) :=
      mul_nonneg (inv_nonneg.mpr constants.cThirteen_pos.le) (Nat.cast_nonneg _)
    change 0 ≤ upsilon d / 2 * (goodCount carrierInputC output.word leaf : ℝ) +
      ((d : ℝ) - 1) * ((Proposition97Blueprint.rootCard carrier : ℝ) -
        (badCount output.word leaf : ℝ))
    linarith
  have facts := perLeafSourceFacts_artificialRoot_of_selection p two ell truncation chosen
  have lines : (carrier.molecule.data.incidence.lineCount : ℝ) ≤ |Real.log p.epsilon| ^ E.S := by
    rw [sizeExponent, Real.rpow_natCast]
    exact lineCount_artificialRoot_cast_le p dimension logSmall ell truncation chosen.lines
  have atoms : (carrier.molecule.data.incidence.atomCount : ℝ) ≤ |Real.log p.epsilon| ^ E.S := by
    rw [sizeExponent, Real.rpow_natCast]
    exact atomCount_artificialRoot_cast_le p dimension logSmall ell truncation chosen.lines
  have noTwo := noTwoOvSegments_artificialRoot links.1 chosen.lines
  have highest : carrier.molecule.data.layers.bounds.ellHi ≤ ell.1 :=
    (ellHi_artificialRoot p ell truncation chosen.lines).le
  obtain ⟨unpaid, sides, leafSum⟩ :=
    normalized_originalPlus_le_leafScalarDeficit_sum_of_facts hd E.cappedAt E.reserve E.S
      E.betaPositive E.reservePositive E.reserveUpper E.reserveRoom E.capRoom E.BqNonnegative
      E.C₀Positive E.K₀Nonnegative p compatible sameL sameGamma small logSmall tauRange two f0
      finite carrier constants carrierInputC ell facts aligned density rhoOne
      lines atoms core noTwo separated noOBorn count954 q ell.1 before highest T horizon
      solutionBound carrier.molecule.wellFormed.parentAcyclic.definition73AtomLinearization
  -- the roots of the carrier
  have rootsRemoval := removal_rootCard source
  have rootsCarrier : Proposition97Blueprint.rootCard carrier + (isoLines source).card =
      Proposition97Blueprint.rootCard source + (2 - truncationTopKappa source) := rootsEq
  have carrierRoots : Proposition97Blueprint.rootCard carrier =
      Proposition97Blueprint.rootCard (removal source) + (2 - truncationTopKappa source) := by
    omega
  have ledgerBound : ∀ leaf : Leaf output.word,
      constants.cThirteen⁻¹ * ((truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ)) -
          2 * ((d : ℝ) - 1) ≤
        budget (upsilon d) d (goodCount carrierInputC output.word leaf)
          (Proposition97Blueprint.rootCard (removal source)) (badCount output.word leaf) := by
    intro leaf
    have budgetBound := carrier_budget_ge hd carrierRoots (estimate leaf)
    have rhoCast : (truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ) ≤
        (carrier.definition71Rho : ℝ) := by
      exact_mod_cast rhoLower
    have scaled : constants.cThirteen⁻¹ *
        ((truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ)) ≤
        constants.cThirteen⁻¹ * (carrier.definition71Rho : ℝ) :=
      mul_le_mul_of_nonneg_left rhoCast (inv_nonneg.mpr constants.cThirteen_pos.le)
    linarith
  have count := carrier_leafCount (Gamma := Gamma) logOne output.leafCount
    (by rw [← sameGamma]; exact rhoUpper)
  have rhoBound : (carrier.definition71Rho : ℝ) ≤
      2 * (1 + (truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ)) +
        (2 + 2 * (Gamma : ℝ)) := by
    have cast : (carrier.definition71Rho : ℝ) ≤
        2 * (truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ) + 2 +
          2 * (p.Gamma : ℝ) := by exact_mod_cast rhoUpper
    rw [sameGamma] at cast
    have kappa : (0 : ℝ) ≤ (truncationTopKappa source : ℝ) := Nat.cast_nonneg _
    linarith
  -- the size certificate and the scales of the layer
  have size : p.Lambda ell.1 ≤
      2 * carrier.molecule.data.incidence.atomCount + Proposition97Blueprint.rootCard source :=
    (particleLargeSize p ell source clauses notLarge).le
  have lambdaEq : p.Lambda ell.1 = p.A ell.1 ^ (10 * d) := by
    rw [p.Lambda_eq ell.1 ellLe, show p.scaleDimension = d from compatible]
  have terminal : p.A p.L ≤ p.A ell.1 := p.terminal_le_A dimension ellLe
  have rootCapA : Proposition97Blueprint.rootCard source ≤ p.A ell.1 :=
    rootTerminal.trans terminal
  have logCap : |Real.log p.epsilon| ≤ 2 * (p.A ell.1 : ℝ) := by
    have below := p.log_lt_A_terminal_succ
    have terminalOne : 1 ≤ p.A p.L := p.A_positive p.L le_rfl
    have cast : ((p.A p.L + 1 : ℕ) : ℝ) ≤ 2 * (p.A ell.1 : ℝ) := by
      have natural : p.A p.L + 1 ≤ 2 * p.A ell.1 := by omega
      exact_mod_cast natural
    linarith
  have presentationsEq : carrierInputC.presentations =
      carrier.molecule.wellFormed.definition73AtomBranchPresentationFamily := canonical
  rw [presentationsEq] at leafSum
  unfold ActualNativeFreeSpine.actualSource
  exact rootScaled_leafSum_le_classRate_particleLarge absorb p smallAbs E.leafConstant_nonneg
    Delta.2 constants.cThirteen_pos (by norm_num) (by positivity) atomSmall rhoBound size
    lambdaEq rootCapA logCap
    (fun leaf => goodCount carrierInputC output.word leaf) (fun leaf => badCount output.word leaf)
    unpaid (fun leaf => (sides leaf).1) (fun leaf => (sides leaf).2) ledgerBound count _ leafSum

end

end Boltzmann.Estimates.Section15SuppliedClassRateBranches
