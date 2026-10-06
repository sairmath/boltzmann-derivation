module

public import Boltzmann.Estimates.Prop97ActualHalfNoneFullProfileOutput
public import Boltzmann.Estimates.Prop97C12CertifiedOutput

/-!
# The certified Output of the zeta_D-absent small-root branch

Locked arXiv:2408.07818v3, Proposition 12.17 Part 1 (printed p. 150) inside the
small-root case of Proposition 9.7 (pp. 84-85): Reduction 1's original E split,
the all-layer half selection with `zeta_D` absent, the UP cut of the band, and
the Proposition 12.5 Choice 1/3 replacement of every leaf whose final bad
`{33A}` family is large.

GAIN's frozen author-PASS chain (`staged_actual_half_none_lower62_output459_sources`,
ported additively to main) produces, before epsilon, the constants and, for the
actual record, source and input in the recollision-small, small-root and
non-gain-dominant branch, an `Output` with no `{33B}` piece at any leaf. Its
Choice 1 `{44}` pieces use the repaired Definition 9.4 after-fixing reader
(the actual cut remainder) through the same-pair bridge
`pairPiece_becomesThirtyThreeA_of_raw`.

Every leaf therefore takes the `noThirtyThreeB` source of the frozen
`CertifiedOutput` type, so GAIN's published transport
`q97_lowerNoWeakExport_of_certifiedC12Output` applies to it.

## Nonclaims

Only the zeta_D-absent branch of the recollision-small case is produced here.
The zeta_D-present (weak and nonweak) branches, Proposition 12.11, the global
case split and `ComplementarySmallRootProducer` are not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- **The zeta_D-absent certified Output.**  The same before-epsilon constants
and actual source construction as the half-NONE Output; when `zeta_D` is absent
the produced Output, whose leaves carry no `{33B}` piece, is certified. -/
theorem c12_half_none_certified_output_of_source_clauses
    (d L Gamma : ℕ) (dimension : 2 ≤ d) (positiveLayers : 0 < L) :
    let theta : ℝ := upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)))
    let alpha : ℝ := theta / (160 * (L : ℝ))
    let delta : ℝ := (d : ℝ) + upsilon d / 2
    let B : ℕ := ((10 * d) ^ 2) ^ (L - 1) * (1 + 20 * d)
    ∃ (cTwo cThree cFour : ℝ) (K : LayerSelectionConstants) (cEight : ℝ)
        (constants : CombinationConstants),
      (
      cThree = cTwo ^ (100 : ℕ) ∧
      cFour = cThree ^ (100 : ℕ) ∧
      K.cFive = cFour ^ (100 : ℕ) ∧
      max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo ∧
      2 ≤ K.cFive ∧
      32 ≤ K.cSix ∧
      3 ≤ K.cSeven ∧
      4 ≤ K.cTen ∧
      2 ≤ cEight ∧
      10 * ((L * (Gamma + 2) : ℕ) : ℝ) ≤ K.cFive ∧
      10 * K.cFive ^ (L * (Gamma + 2) + 1) + 1 ≤ K.cSix ∧
      2 * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2) + 1) ≤ K.cSeven ∧
      (3 * (Gamma : ℝ) + 14) * K.cFive ≤ K.cSix ∧
      K.cFive ≤ cEight ∧
      4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2)) ≤ cEight ∧
      K.cTen = (cEight ^ 100) ^ 100 ∧
      K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100 ∧
      K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ∧
      2560 * ((d : ℝ) - 1) ≤ upsilon d * K.cFive ∧
      1280 * ((d : ℝ) - 1) * cEight ≤ upsilon d * K.cTen ∧
      2 * K.cSeven ^ L < K.cTwelve ∧
      K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (Gamma + 2)) ∧
      8 * delta ≤ alpha * K.cFive ∧
      4 * delta * cEight ≤ alpha * K.cTen ∧
      constants.caseBase = (268435456 : ℝ) ∧
      9 * K.cTwelve ≤ constants.cTwelve ∧
      1440 * cEight ≤ constants.cTwelve ∧
      5760 * cEight ≤ upsilon d * constants.cThirteen ∧
      9 / upsilon d ≤ constants.cThirteen ∧
      34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen ∧
      2 * ((B : ℝ) + 1) / constants.cTwelve + (7 * (B : ℝ) + 1) / 160 ≤
        constants.cStar ∧
      18 * cEight ≤ alpha * constants.cThirteen ∧
      4 * delta * cEight * (2 * (Gamma : ℝ) + 5) ≤ alpha * K.cTen ∧
      72 * delta * cEight ≤ alpha * constants.cTwelve ∧
      ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters)
        (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (ell : PositiveCumulantLayerIndex parameters.L) (family : Family)
        (source : InitialGainMolecule)
        (_lowestSource : source.molecule.data.layers.bounds.ellLo = 1)
        (_highest : source.molecule.data.layers.bounds.ellHi = (parameters.fParameters ell).ell)
        (_lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
        (_carrier : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          ExactLayerCarrierBounded source.molecule.data source.molecule.wellFormed layer
            ((parameters.fParameters ell).particleCap layer.1)
            ((parameters.fParameters ell).clusterCap layer.1) (parameters.fParameters ell).recollisionCap)
        (_clauseB : ∀ layer,
          source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
        (_sourceForests : ∀ layer,
          source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
        (_sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
        (_lowerD : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          layer.val < source.molecule.data.layers.bounds.ellHi →
            source.gain.Definition320ClauseDAt source.molecule.wellFormed layer)
        (_loopless : source.molecule.data.LinksLoopless)
        (_degree : source.molecule.data.AtMostTwoLinksPerEnd)
        (input : QualifiedSourceInput source family d parameters.epsilon)
        (originalD : source.molecule.data.incidence.SplittingData d)
        (_originalEpsilon : originalD.eps = parameters.epsilon)
        (_rootSmall : (rootCard source : ℝ) <
          constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
        (_gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
        (_recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation : ℝ) ≤
          K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)),
    0 < cEight ∧
    (source.definition71Rho : ℝ) ≤ 9 * (source.molecule.definition71Rho : ℝ) ∧
    ∃ (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data),
      trace.IsCompletedOriginalLayerRefinement rfl
        (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds)).toList ∧
      (∀ layer : AtomLayer source.molecule.data.layers.bounds,
        ∀ component : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.MoleculeComponent,
          (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentRecollisionNumber
            (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.bondOrientation component ≤
              (parameters.Gamma : ℤ)) ∧
      N.data.IsFull ∧ N.data.incidence.IsRegular ∧ N.data.incidence.NoTwoOvSegments ∧
      N.definition71Rho = source.molecule.definition71Rho ∧
      (trace.stepCount : ℝ) ≤ K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ) ∧
    ∃ (R : N.data.layers.Refinement) (_empty : R.deleted = ∅),
    ∃ _ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first),
      (∀ atom, R.index atom ≤ parameters.Gamma + 1) ∧
      (∀ layer : AtomLayer N.data.layers.bounds,
        N.data.incidence.tr129ZeroThinLayerClosed R layer) ∧
      (∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
        N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
          layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer) ∧
    ∃ (upper : q1213OriginalHalfUpper N R parameters.Gamma K)
      (lower : q1213OriginalHalfLower upper),
      0 < lower.rhoThird ∧
      (source.molecule.definition71Rho : ℝ) ≤ cEight * (lower.rhoThird : ℝ) ∧
    ∀ _absent : lower.zetaD = none,
      Nonempty (CertifiedOutput constants.toConstants input) := by
  intro theta alpha delta B
  have produced := actual_half_none_full_profile_output_lower_no_weak_of_source_clauses
    d L Gamma dimension positiveLayers
  dsimp only at produced
  obtain ⟨cTwo, cThree, cFour, K, cEight, constants, originalFields, fiveDebt, tenDebt,
    caseBase, rootConstants, residualPayment, halfGain, directGain, largeRootGain,
    casePayment, fullGain, gammaPayment, rootPayment, epsilon0, positive, atMostOne, packet⟩ := produced
  refine ⟨cTwo, cThree, cFour, K, cEight, constants, originalFields, fiveDebt, tenDebt,
    caseBase, rootConstants, residualPayment, halfGain, directGain, largeRootGain,
    casePayment, fullGain, gammaPayment, rootPayment, epsilon0, positive, atMostOne, ?_⟩
  intro parameters compatible sameL sameGamma small ell family source lowestSource highest
    lifespans carrier clauseB sourceForests sourceNoTwo lowerD loopless degree
    input originalD originalEpsilon rootSmall gainSmall recSmall
  have producedSource := packet parameters compatible sameL sameGamma small ell family source
    lowestSource highest lifespans carrier clauseB sourceForests sourceNoTwo lowerD loopless degree
    input originalD originalEpsilon rootSmall gainSmall recSmall
  obtain ⟨eightPositive, rhoNine, N, trace, completed, componentCaps, full, regular, noTwo,
    rho, sigma, R, empty, ordered, cap, zeroClosed, positiveFibers,
    upper, lower, lowerPositive, bareUpper, none⟩ := producedSource
  refine ⟨eightPositive, rhoNine, N, trace, completed, componentCaps, full, regular, noTwo,
    rho, sigma, R, empty, ordered, cap, zeroClosed, positiveFibers,
    upper, lower, lowerPositive, bareUpper, ?_⟩
  intro absent
  obtain ⟨output, noThirtyThreeB, _lowerNoWeak⟩ := none absent
  exact ⟨⟨output, fun leaf => .noThirtyThreeB fun _ X lookup =>
    noThirtyThreeB leaf X (List.mem_of_getElem? lookup)⟩⟩

end

end Boltzmann.HardSphere.Proposition97Qualified
