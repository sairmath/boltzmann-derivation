module

public import Boltzmann.Estimates.Section15SuppliedClassRateLeafSum
public import Boltzmann.Estimates.Section15SuppliedClassRateSourceRate
public import Boltzmann.Estimates.Section15SuppliedClassRateCore
public import Boltzmann.Estimates.Section15SuppliedClassRateFacts
public import Boltzmann.Estimates.Section15SuppliedClassRateExports
public import Boltzmann.Estimates.Section15SuppliedClassRateCarrier
public import Boltzmann.Estimates.Section15ExportCapsNoOBorn
public import Boltzmann.Estimates.Section15ExportEq954
public import Boltzmann.Estimates.Section15QuantitativeTreeArtificialRootQualified
public import Boltzmann.Estimates.Section15QuantitativeTreeParticleLargeComposite
public import Boltzmann.Estimates.Section15ClassCoverageSupply

/-!
# Section 15 supplied class rate: the three Chapter 15 sequences of one class at the class rate

Locked source: arXiv:2408.07818v3, printed page 178 (proof of Proposition 6.3 assuming
Proposition 15.1: the alternative `ρ(Mℓ) > Γ` with Case 2, Proposition 9.7 on `M` with
artificial roots, and the DOWN sequence; the particle-large alternative `|Mℓ|_p > Λℓ` paid by
the time factor), (15.2)--(15.5), and the per-leaf (9.81) of Section 9.2 (printed p. 90).

For one class `M` with the Chapter 15 inputs and the removal `M° = removal M` with an aligned
regular input, the root-scaled normalized whole integral of `M°`,
`ε^{(d−1)s°} · I(M°)`, is bounded by the page-178 class rate at the profile `(|M|, ρ', κ)`:

* `down_branch_bound` (`Γ < ρ(Mℓ)`, DOWN selected): the per-leaf engine on `M°` itself with the
  exported DOWN Output (`DownBranchExportedProducer`), whose ledger `υ/2 + (d−1)κ` is (15.2')
  under the selection (`strong_le_max_twoRoots`); here `1 ≤ ρ(M°)` (the top rank is `> Γ`);
* `carrierLarge_branch_bound` (`Γ < ρ(Mℓ)`, artificial roots selected): the per-leaf engine on
  the artificial-root carrier `C = M°^{+j}` of `artificialRootComposite`, which carries the same
  integral (`carrier_normalized_eq`), with the PROVED Chapter 15 caps Output and its exports
  (`CapsProducerNoOBorn.perLeaf`); its (9.51) on `C` read at the roots of `M°` is
  `≥ C13⁻¹ρ' − 2(d−1)`, hence (15.2') under the selection;
* `carrierParticle_branch_bound` (`¬ Γ < ρ(Mℓ)`): the same carrier route with
  `particleLargeComposite`, ledger `≥ C13⁻¹(ρ' + κ) − 2(d−1)`, the size certificate
  `Λℓ < 2|M°| + s` and the particle-large absorption. The carrier always has `1 ≤ ρ(C)`, while
  `ρ(M°)` may vanish for a formal particle-large class (all roots isolated, rootless top
  cluster), where the engine could not run on `M°`.

The engine constants of one width are bundled in `EngineAt`.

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

/-! ## The engine constants of one width -/

/-- The per-leaf engine at one layer count `L`, the (9.54) constant `10`, one cap `Cv` and one
width `Δ`, with the radius reserve and the size exponent `S` of its leaf-sum bridge. -/
structure EngineAt (d Gamma L : ℕ) (hd : 2 ≤ d) (beta Bq : ℝ) (Delta : PositiveLayerWidth) where
  C₀ : ℝ
  Cv : ℝ
  K₀ : ℝ
  epsilonC : ℝ
  reserve : ℝ
  S : ℝ
  cappedAt : CappedLeafSumDeficitAtNBOn FactsSource d Gamma hd beta Bq C₀ L 10 Cv K₀ Delta
    epsilonC
  betaPositive : 0 < beta
  reservePositive : 0 < reserve
  reserveUpper : reserve ≤ 1
  reserveRoom : 5 * reserve ≤ beta
  capRoom : S + 2 ≤ 2 * Cv
  BqNonnegative : 0 ≤ Bq
  C₀Positive : 0 < C₀
  K₀Nonnegative : 0 ≤ K₀

namespace EngineAt

variable {d Gamma L : ℕ} {hd : 2 ≤ d} {beta Bq : ℝ} {Delta : PositiveLayerWidth}
  (E : EngineAt d Gamma L hd beta Bq Delta)

/-- The threshold of the leaf-sum bridge. -/
def threshold : ℝ :=
  min E.epsilonC (min (Real.exp (-max 1 (endDyadicConstant d E.reserve).toReal))
    (tailThreshold d E.reserve (max 1 (velocityTailLineConstant d beta Bq))
      (min 1 (E.C₀ * dyadicFactor d E.reserve * (Delta.1 : ℝ)))))

/-- The leaf constant `C₀ · dyadicFactor`. -/
def leafConstant : ℝ := E.C₀ * dyadicFactor d E.reserve

/-- The leaf logarithm `K₀ + 2·10 + 1`. -/
def leafLog : ℝ := E.K₀ + 2 * ((10 : ℕ) : ℝ) + 1

theorem leafConstant_nonneg : 0 ≤ E.leafConstant :=
  mul_nonneg E.C₀Positive.le (zero_le_one.trans (one_le_dyadicFactor d E.reserve))

theorem leafLog_nonneg : 0 ≤ E.leafLog := by
  unfold leafLog
  have := E.K₀Nonnegative
  positivity

end EngineAt

/-! ## The corrected `ρ` of the removal -/

/-- `ρ(M°) ≤ 2ρ' + κ + 2Γ` for a source with the count clauses: `ρ(M°) = ρ' + s° + R_ℓ`,
`s° ≤ κ + ρ'` and `R_ℓ ≤ 2Γ`. -/
theorem definition71Rho_removal_le (p : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex p.L) {source : InitialGainMolecule}
    (clauses : TruncationCountClauses (p.fParameters ell) source) :
    (removal source).definition71Rho ≤
      2 * truncationLowerRho source + truncationTopKappa source + 2 * p.Gamma := by
  have split := definition71Rho_eq_truncationLowerRho (removal source)
  have lower := removal_truncationLowerRho source
  have roots := removal_rootCard_le source
  have crossing : (removal source).molecule.layerCrossingNumber
        (removal source).molecule.data.layers.bounds.top =
      Proposition97Blueprint.rootCard (removal source) := rfl
  have rank : (removal source).molecule.layerRecollisionNumber
        (removal source).molecule.data.layers.bounds.top =
      source.molecule.layerRecollisionNumber source.molecule.data.layers.bounds.top :=
    removal_layerRecollisionNumber source source.molecule.data.layers.bounds.top
  have capped : source.molecule.layerRecollisionNumber source.molecule.data.layers.bounds.top ≤
      ((2 * p.Gamma : ℕ) : ℤ) := clauses.top.2.2.2.1
  have toNat : (source.molecule.layerRecollisionNumber
      source.molecule.data.layers.bounds.top).toNat ≤ 2 * p.Gamma := by
    omega
  rw [rank, crossing, lower] at split
  omega

/-- The real form `ρ(M°) ≤ 2(1 + ρ' + κ) + (2 + 2Γ)`. -/
theorem definition71Rho_removal_le_real (p : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex p.L) {source : InitialGainMolecule}
    (clauses : TruncationCountClauses (p.fParameters ell) source) :
    ((removal source).definition71Rho : ℝ) ≤
      2 * (1 + (truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ)) +
        (2 + 2 * (p.Gamma : ℝ)) := by
  have bound := definition71Rho_removal_le p ell clauses
  have cast : ((removal source).definition71Rho : ℝ) ≤
      2 * (truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ) +
        2 * (p.Gamma : ℝ) := by exact_mod_cast bound
  have kappa : (0 : ℝ) ≤ (truncationTopKappa source : ℝ) := Nat.cast_nonneg _
  linarith

/-! ## The DOWN branch -/

/-- **The DOWN branch at the class rate.** In the branch `Γ < ρ(Mℓ)` with the DOWN sequence
selected (`C13⁻¹ρ' − 2(d−1) < υ/2 + (d−1)κ`), the root-scaled normalized whole integral of
`M°` with an aligned regular input is at most the page-178 class rate at `(|M°|, ρ', κ)` with
the DOWN case base and count constant. -/
theorem down_branch_bound {d Gamma L : ℕ} (hd : 2 ≤ d) {beta Bq : ℝ}
    {Delta : PositiveLayerWidth} (E : EngineAt d Gamma L hd beta Bq Delta)
    {epsilonAbs : ℝ} (absorb : RhoLargeLeafAbsorption d E.leafLog epsilonAbs)
    {constants : Constants} {epsilonD : ℝ}
    (down : DownBranchExportedProducer d Gamma L constants epsilonD)
    {Cthirteen : ℝ} (thirteenPositive : 0 < Cthirteen)
    (p : Proposition325Parameters) (compatible : p.DimensionCompatible d) (sameL : p.L = L)
    (sameGamma : p.Gamma = Gamma) (small : p.epsilon ≤ E.threshold)
    (smallAbs : p.epsilon ≤ epsilonAbs) (smallD : p.epsilon < epsilonD)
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
    (selection : Cthirteen⁻¹ * (truncationLowerRho source : ℝ) - 2 * ((d : ℝ) - 1) <
      upsilon d / 2 + ((d : ℝ) - 1) * (truncationTopKappa source : ℝ))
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
        (Delta.1 : ℝ) (absorbedLogPower E.leafLog 2 + constants.cStar)
        (absorbedRootLogPower E.leafLog 2 (2 + 2 * (Gamma : ℝ)) + constants.cStar + 0)
        (absorbedGain (upsilon d) d Cthirteen)
        ((removal source).molecule.data.incidence.atomCount, truncationLowerRho source,
          truncationTopKappa source)) := by
  obtain ⟨qualified, _rootCap, links, provenance⟩ := inputs
  have truncation : source.ExactIsFTruncationErrorRepresentative (p.fParameters ell) :=
    (exactIsFTruncationErrorRepresentative_iff _ _).mpr qualified
  have clauses := truncationCountClauses_of_truncation truncation
  have dimension : 1 ≤ p.scaleDimension := by
    change p.scaleDimension = d at compatible
    omega
  have logOne : 1 ≤ |Real.log p.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) p.Gamma
    linarith
  obtain ⟨output, exports⟩ := down p compatible sameL sameGamma smallD ell source qualified large
    links (provenance large) input aligned
  -- the per-leaf core of the DOWN Output
  have rhoOne : 1 ≤ (removal source).definition71Rho :=
    one_le_definition71Rho_removal_of_large large
  have profileLe := truncationLowerRho_add_truncationTopKappa_le (removal source)
  let core := branchPerLeafCore output rhoOne profileLe logOne
  have separated : ThirtyThreeBSeparatedOnRestrictionCore core :=
    exports.separatedCore core
  have noOBorn : NoOBornEmptyEndCore core := exports.noOBornCore core
  have kappaSame := removal_truncationTopKappa source
  have lowerSame := removal_truncationLowerRho source
  have count954 : ∀ leaf : Leaf core.word, Eq954LeafCountBoundCore 10 core leaf := by
    intro leaf
    exact Section15Export.eq954LeafCountBoundCore_mono (by norm_num)
      (Section15Export.eq954_six_of_down core leaf rhoOne (truncationTopKappa (removal source))
        (output.estimate leaf))
  -- the leaf sum of the engine on `M°`
  have facts := perLeafSourceFacts_removal p two ell truncation
  have lines : ((removal source).molecule.data.incidence.lineCount : ℝ) ≤
      |Real.log p.epsilon| ^ E.S := by
    rw [sizeExponent, Real.rpow_natCast]
    exact lineCount_removal_cast_le p dimension logSmall ell truncation
  have atoms : ((removal source).molecule.data.incidence.atomCount : ℝ) ≤
      |Real.log p.epsilon| ^ E.S := by
    rw [sizeExponent, Real.rpow_natCast]
    exact atomCount_removal_cast_le p dimension logSmall ell truncation
  have noTwo := noTwoOvSegments_removal links.1
  have highest : (removal source).molecule.data.layers.bounds.ellHi ≤ ell.1 :=
    (ellHi_removal p ell truncation).le
  obtain ⟨unpaid, sides, leafSum⟩ :=
    normalized_originalPlus_le_leafScalarDeficit_sum_of_facts hd E.cappedAt E.reserve E.S
      E.betaPositive E.reservePositive E.reserveUpper E.reserveRoom E.capRoom E.BqNonnegative
      E.C₀Positive E.K₀Nonnegative p compatible sameL sameGamma small logSmall tauRange two f0
      finite (removal source) (doubledConstants constants) input ell facts aligned density rhoOne
      lines atoms core noTwo separated noOBorn count954 q ell.1 before highest T horizon
      solutionBound (removal source).molecule.wellFormed.parentAcyclic.definition73AtomLinearization
  rw [canonical] at leafSum
  -- the absorption
  have ledger : ∀ leaf : Leaf core.word, 2 * upsilon d / 5 + strongCoefficient (upsilon d) d *
      (Cthirteen⁻¹ * (truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ)) ≤
        budget (upsilon d) d (goodCount input core.word leaf)
          (Proposition97Blueprint.rootCard (removal source)) (badCount core.word leaf) := by
    intro leaf
    have strong := strong_le_max_twoRoots (C := Cthirteen) (rho := (truncationLowerRho source : ℝ))
      (kappa := (truncationTopKappa source : ℝ)) hd (upsilon_pos d).le
      (RawIncidence.upsilon_lt_one d).le
      (mul_nonneg (inv_nonneg.mpr thirteenPositive.le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    rw [max_eq_right selection.le] at strong
    have same : upsilon d / 2 + ((d : ℝ) - 1) * (truncationTopKappa source : ℝ) =
        upsilon d / 2 + ((d : ℝ) - 1) * (truncationTopKappa (removal source) : ℝ) := by
      rw [kappaSame]
    exact (strong.trans same.le).trans (output.estimate leaf)
  have count : (Fintype.card (Leaf core.word) : ℝ) ≤
      constants.caseBase ^ (removal source).molecule.data.incidence.atomCount *
        Real.rpow |Real.log p.epsilon|
          (constants.cStar * (1 + (truncationLowerRho source : ℝ) +
            (truncationTopKappa source : ℝ))) * |Real.log p.epsilon| ^ (0 : ℝ) := by
    rw [Real.rpow_zero, mul_one, ← kappaSame, ← lowerSame]
    exact output.leafCount
  have rhoBound : ((removal source).definition71Rho : ℝ) ≤
      2 * (1 + (truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ)) +
        (2 + 2 * (Gamma : ℝ)) := by
    have bound := definition71Rho_removal_le_real p ell clauses
    rw [sameGamma] at bound
    exact bound
  unfold ActualNativeFreeSpine.actualSource
  exact rootScaled_leafSum_le_classRate_rhoLarge absorb p smallAbs E.leafConstant_nonneg
    Delta.2 DeltaOne thirteenPositive (by norm_num) (by positivity)
    rhoBound (fun leaf => goodCount input core.word leaf)
    (fun leaf => badCount core.word leaf) unpaid (fun leaf => (sides leaf).1)
    (fun leaf => (sides leaf).2) ledger count _ leafSum

end

end Boltzmann.Estimates.Section15SuppliedClassRateBranches
