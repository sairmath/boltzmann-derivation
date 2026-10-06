module

public import Boltzmann.Estimates.Section92TruncationMemberInputs

/-!
# Section 15 supplied class rate: the per-leaf (9.81) leaf sum of a source with the facts

Locked source: arXiv:2408.07818v3, the per-leaf (9.81) and the paragraph after it (printed
p. 90), Part 6, and the remark of Section 15 (printed p. 178) that the Section 9.2 analysis
applies to `F^{trc.err}` "with slightly worse constants".

The per-leaf engine of Section 9.2 on the source facts
(`Section92TruncationMemberInputs.cappedLeafSumDeficitInputNBOn_holds`) applies to every source
with `PerLeafSourceFacts` at the chain's parameters. This module instantiates it at the facts
predicate itself and copies the leaf-sum bridge
`Section92ActualNinePointTwoNoOBornAssembly.normalized_originalPlus_le_leafScalarDeficit_sum_of_cappedAtNB`
with the source membership replaced by the facts and the two size bounds (`lines`, `atoms`, with
an arbitrary exponent `S`, `S + 2 ≤ 2·Cv`) taken as hypotheses: the derived sources of a
truncation class (its removal `M°` and the artificial-root carrier `M°^{+j}`) are neither in `F`
nor in bounded `F^err`, but their sizes are bounded by those of the truncation representative.

## What is proved

* `FactsSource`, `cappedLeafSumDeficitInputNBFacts_holds`: the sector input on the facts.
* `normalized_originalPlus_le_leafScalarDeficit_sum_of_facts`: the normalized whole integral of
  the original PLUS magnitude of one source with the facts is at most the leaf sum of the deficit
  scalars of an Output core with the `{33B}` separation, no O-born empty end and the (9.54)
  counts.

## Nonclaims

No Output, export, removal identity or class rate is produced here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15SuppliedClassRateLeafSum

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified
open RawIncidence
open Section92ActualCandidateLeafSum Section92ActualNinePointTwoAssembly
open Section92ActualLinkDeficitAbsorptionB
open Section92ActualNinePointTwoDeficitAssembly Section92ActualOBornEmptyEnds
open Section92ActualNinePointTwoNoOBornAssembly
open Section92ActualCoveredWordFullAssemblyB Section92ActualCoveredWordVelocityTailB
open Section92ActualPerLeafRateB Section92ActualLeafCountsB
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open Section92TruncationMemberFacts Section92TruncationMemberInputs
open scoped ENNReal BigOperators

noncomputable section

/-- The source predicate of the facts themselves. -/
abbrev FactsSource : ∀ p : Proposition325Parameters, PositiveCumulantLayerIndex p.L →
    InitialGainMolecule → Prop :=
  fun p capLayer source => PerLeafSourceFacts (p.fParameters capLayer) source

/-- **The per-leaf (9.81) sector input on the facts.** -/
theorem cappedLeafSumDeficitInputNBFacts_holds (d Gamma : ℕ) (hd : 2 ≤ d) :
    CappedLeafSumDeficitInputNBOn FactsSource d Gamma hd :=
  cappedLeafSumDeficitInputNBOn_holds d Gamma hd FactsSource
    (fun _p _two _capLayer _source facts => facts)

variable {d : ℕ}

/-- **The (9.81) leaf sum with deficits of one source with the facts** (the proof of
`normalized_originalPlus_le_leafScalarDeficit_sum_of_cappedAtNB`, with the size bounds as
hypotheses at an arbitrary exponent `S`). -/
theorem normalized_originalPlus_le_leafScalarDeficit_sum_of_facts {Gamma : ℕ} (hd : 2 ≤ d)
    {beta Bq C₀ : ℝ} {layers C954 : ℕ} {Cv K₀ : ℝ} {Delta : PositiveLayerWidth} {epsilonC : ℝ}
    (cappedAt : CappedLeafSumDeficitAtNBOn FactsSource d Gamma hd beta Bq C₀ layers C954 Cv K₀
      Delta epsilonC)
    (reserve S : ℝ) (betaPositive : 0 < beta) (reservePositive : 0 < reserve)
    (reserveUpper : reserve ≤ 1) (reserveRoom : 5 * reserve ≤ beta)
    (capRoom : S + 2 ≤ 2 * Cv)
    (BqNonnegative : 0 ≤ Bq) (C₀Positive : 0 < C₀) (K₀Nonnegative : 0 ≤ K₀)
    (p : Proposition325Parameters) (dimensionEq : p.scaleDimension = d)
    (layersEq : p.L = layers) (GammaEq : p.Gamma = Gamma)
    (small : p.epsilon ≤ min epsilonC (min (Real.exp (-max 1 (endDyadicConstant d reserve).toReal))
      (tailThreshold d reserve (max 1 (velocityTailLineConstant d beta Bq))
        (min 1 (C₀ * dyadicFactor d reserve * (Delta.1 : ℝ))))))
    (logSmall : (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon|) (tauRange : p.tau.1 ≤ Delta.1)
    (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (source : InitialGainMolecule) (constants : Constants)
    (input : QualifiedSourceInput source .regular d p.epsilon)
    (capLayer : PositiveCumulantLayerIndex p.L)
    (facts : PerLeafSourceFacts (p.fParameters capLayer) source)
    (tau_same : input.tau = p.tau)
    (density_same : input.fA = actualMeasurableLayerApproximation p hd two f0 finite)
    (rhoOne : 1 ≤ source.definition71Rho)
    (lines : (source.molecule.data.incidence.lineCount : ℝ) ≤ |Real.log p.epsilon| ^ S)
    (atoms : (source.molecule.data.incidence.atomCount : ℝ) ≤ |Real.log p.epsilon| ^ S)
    (output : PerLeafCore constants input)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (separated : ThirtyThreeBSeparatedOnRestrictionCore output)
    (noOBorn : NoOBornEmptyEndCore output)
    (count954 : ∀ leaf : Leaf output.word, Eq954LeafCountBoundCore C954 output leaf)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (T : ℝ)
    (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization) :
    ∃ unpaid : Leaf output.word → ℕ,
      (∀ leaf : Leaf output.word, 2 * unpaid leaf ≤ goodCount input output.word leaf ∧
        2 * unpaid leaf ≤ source.definition71Rho) ∧
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
          p.epsilon) *
        ∫⁻ raw, ENNReal.ofReal (input.originalPlusQ
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))
          ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
      ∑ leaf : Leaf output.word, ENNReal.ofReal (leafScalarDeficit d p.epsilon
        (C₀ * dyadicFactor d reserve) (K₀ + 2 * (C954 : ℝ) + 1) (Delta.1 : ℝ)
        source.molecule.data.incidence.atomCount source.definition71Rho
        (goodCount input output.word leaf) (badCount output.word leaf) (unpaid leaf)) := by
  have epsilonPositive := p.epsilon_positive
  have smallC : p.epsilon ≤ epsilonC := small.trans (min_le_left _ _)
  have smallDyadic : p.epsilon ≤ Real.exp (-max 1 (endDyadicConstant d reserve).toReal) :=
    (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallTail := (small.trans (min_le_right _ _)).trans (min_le_right _ _)
  have dyadicSmall : max 1 (endDyadicConstant d reserve).toReal ≤ |Real.log p.epsilon| :=
    le_abs_log_of_le_exp_neg epsilonPositive (zero_le_one.trans (le_max_left _ _)) smallDyadic
  have GammaNonnegative : (0 : ℝ) ≤ p.Gamma := Nat.cast_nonneg _
  have logTwo : 2 ≤ |Real.log p.epsilon| := by linarith
  obtain ⟨unpaid, sides, capped⟩ := cappedAt p dimensionEq layersEq GammaEq smallC logSmall
    tauRange two f0 finite source constants input capLayer facts tau_same density_same rhoOne
    output noTwo separated noOBorn count954 q ell before highest T horizon solutionBound schedule
  exact ⟨unpaid, sides, normalized_originalPlus_le_leafScalarDeficit_sum_of_capped p hd two f0
    finite input tau_same density_same Cv beta reserve S Bq C₀ K₀ (Delta.1 : ℝ) C954 betaPositive
    reservePositive reserveUpper reserveRoom capRoom BqNonnegative C₀Positive K₀Nonnegative
    Delta.2 q ell before highest T horizon solutionBound logTwo dyadicSmall smallTail lines atoms
    rhoOne output (fun leaf => (count954 leaf).emptyEnd_le) schedule unpaid capped⟩

end

end Boltzmann.Estimates.Section15SuppliedClassRateLeafSum
