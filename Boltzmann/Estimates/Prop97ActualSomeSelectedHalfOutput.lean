module

public import Boltzmann.Estimates.Prop97ActualSomeFinalOutput
public import Boltzmann.Estimates.Prop97ActualRegularHalfSource
public import Boltzmann.Estimates.Prop1213HalfUniformOriginalConstants
public import Boltzmann.Estimates.Prop97ErrorFinalePackage
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinementSourceClauses
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplittingSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamilySourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorNonweakProfileTalliesSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBoundSourceClauses
public import Boltzmann.Estimates.Prop97ActualFreeSparseCaseCostSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudgetSourceClauses
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBLowerNoWeakSourceClauses
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses

/-!
# The actual all-layer selected SOME caller

The given common numerical packet is fixed before epsilon. One real
all-layer source producer supplies the prefix/refinement/half. On its
actual lower=some branch, uniform original powers derive the numerical
records and all-layer thin forests derive the lower forest. The same
selected packet then feeds the actual SOME Output, without a new source,
refinement, half choice or wanted numerical/geometry conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents Boltzmann.Molecule.Section10
open Boltzmann.HardSphere.Proposition97ErrorFinale
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Only the original numerical fields of the already selected common
power packet. Shifted B1213/C1215 records are derived below, not fields. -/
structure q97ActualSomeSelectedHalfNumeric (d L Gamma : ℕ) (K : LayerSelectionConstants)
    (cTwo cThree cFour cEight : ℝ) (constants : CombinationConstants) : Prop where
  dimension : 2 ≤ d
  six : 32 ≤ K.cSix
  seven : 3 ≤ K.cSeven
  ten : 4 ≤ K.cTen
  threePower : cThree = cTwo ^ 100
  fourPower : cFour = cThree ^ 100
  fivePower : K.cFive = cFour ^ 100
  large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
    (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
      (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo
  fiveEight : K.cFive ≤ cEight
  eightTwo : 2 ≤ cEight
  fiveThin : 10 * ((L * (Gamma + 2) : ℕ) : ℝ) ≤ K.cFive
  sixGrowth : 10 * K.cFive ^ (L * (Gamma + 2) + 1) + 1 ≤ K.cSix
  sevenGrowth : 2 * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2) + 1) ≤ K.cSeven
  hierarchy : (3 * (Gamma : ℝ) + 14) * K.cFive ≤ K.cSix
  scale : 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2)) ≤ cEight
  tenPower : K.cTen = (cEight ^ 100) ^ 100
  twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100
  top : 2 * K.cSeven ^ L < K.cTwelve
  strongThin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (Gamma + 2)
  rootConstants : 9 * K.cTwelve ≤ constants.cTwelve
  thirteen : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen
  casePayment :
    let B : ℕ := ((10 * d) ^ 2) ^ (L - 1) * (1 + 20 * d)
    2 * ((B : ℝ) + 1) / constants.cTwelve + (7 * (B : ℝ) + 1) / 160 ≤ constants.cStar

/-- Consume the exact original22-field common power bundle, retaining
its selected values. No numerical chooser or shifted-record proof is run. -/
theorem q97_actual_some_selected_half_numeric_of_common_powers
    {d L Gamma : ℕ} (dimension : 2 ≤ d) {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} (constants : CombinationConstants)
    (fields : cThree = cTwo ^ 100 ∧ cFour = cThree ^ 100 ∧ K.cFive = cFour ^ 100 ∧
      max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
        (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
          (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
          (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo ∧
      2 ≤ K.cFive ∧ 32 ≤ K.cSix ∧ 3 ≤ K.cSeven ∧ 4 ≤ K.cTen ∧ 2 ≤ cEight ∧
      10 * ((L * (Gamma + 2) : ℕ) : ℝ) ≤ K.cFive ∧
      10 * K.cFive ^ (L * (Gamma + 2) + 1) + 1 ≤ K.cSix ∧
      2 * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2) + 1) ≤ K.cSeven ∧
      (3 * (Gamma : ℝ) + 14) * K.cFive ≤ K.cSix ∧ K.cFive ≤ cEight ∧
      4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2)) ≤ cEight ∧
      K.cTen = (cEight ^ 100) ^ 100 ∧ K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100 ∧
      K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ∧
      2560 * ((d : ℝ) - 1) ≤ upsilon d * K.cFive ∧
      1280 * ((d : ℝ) - 1) * cEight ≤ upsilon d * K.cTen ∧
      2 * K.cSeven ^ L < K.cTwelve ∧
      K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (Gamma + 2))
    (rootConstants : 9 * K.cTwelve ≤ constants.cTwelve)
    (thirteen : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (casePayment :
      let B : ℕ := ((10 * d) ^ 2) ^ (L - 1) * (1 + 20 * d)
      2 * ((B : ℝ) + 1) / constants.cTwelve + (7 * (B : ℝ) + 1) / 160 ≤ constants.cStar) :
    q97ActualSomeSelectedHalfNumeric d L Gamma K cTwo cThree cFour cEight constants := by
  obtain ⟨threePower, fourPower, fivePower, large, _fiveTwo, six, seven, ten, eightTwo,
    fiveThin, sixGrowth, sevenGrowth, hierarchy, fiveEight, scale, tenPower, twelvePower,
    _thin, _fivePayment, _tenPayment, top, strongThin⟩ := fields
  exact ⟨dimension, six, seven, ten, threePower, fourPower, fivePower, large,
    fiveEight, eightTwo, fiveThin, sixGrowth, sevenGrowth, hierarchy, scale,
    tenPower, twelvePower, top, strongThin, rootConstants, thirteen, casePayment⟩

/-- Geometry actually produced by the one all-layer source call. It keeps
univ completion and univ debt; no filtered budget is inferred. -/
structure q97ActualSomeAllLayerHalfPacket (parameters : Proposition325Parameters)
    (source : InitialGainMolecule) (K : LayerSelectionConstants) (cEight : ℝ) where
  reduction : q1213OriginalReduction source.molecule K
  N : LabeledMolecule
  one : AtomLayer source.molecule.data.layers.bounds
  trace : ODeletionPrefix source.molecule.data N.data
  completed : trace.IsCompletedOriginalLayerRefinement rfl
    (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds)).toList
  budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds)),
    source.molecule.data.incidence.recollisionNumber source.molecule.wellFormed.bondOrientation
      (source.molecule.data.layers.atomsAt layer)
  full : N.data.IsFull
  regular : N.data.incidence.IsRegular
  noTwo : N.data.incidence.NoTwoOvSegments
  R : N.data.layers.Refinement
  empty : R.deleted = ∅
  ordered : ∀ first second, N.data.incidence.Parent first second →
    (R.thinLayer second).Le (R.thinLayer first)
  cap : ∀ atom, R.index atom ≤ parameters.Gamma + 1
  forests : ∀ layer : AtomLayer source.molecule.data.layers.bounds, ∀ k : ℕ,
    N.data.incidence.IsForestIn N.wellFormed.bondOrientation
      (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩)
  zero : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
    N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
      (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
    N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
      N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
  positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
    N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
      layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer
  closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer
  upper : q1213OriginalHalfUpper N R parameters.Gamma K
  lower : q1213OriginalHalfLower upper
  sameCutoff : upper.layerOne = AtomLayer.cast trace.bounds_eq one
  density : cEight⁻¹ * (source.molecule.definition71Rho : ℝ) ≤ (lower.rhoThird : ℝ)
  forestUpper : N.data.incidence.IsForestIn N.wellFormed.bondOrientation (R.atomsAtThin upper.zetaU)

private theorem packet_thin_forest
    {parameters : Proposition325Parameters} {source : InitialGainMolecule}
    {K : LayerSelectionConstants} {cEight : ℝ}
    (packet : q97ActualSomeAllLayerHalfPacket parameters source K cEight)
    (zeta : ThinLayer packet.N.data.layers.bounds) :
    packet.N.data.incidence.IsForestIn packet.N.wellFormed.bondOrientation (packet.R.atomsAtThin zeta) := by
  let original := AtomLayer.cast packet.trace.bounds_eq.symm zeta.layer
  have layer : AtomLayer.cast packet.trace.bounds_eq original = zeta.layer := by
    apply Subtype.ext
    simp only [AtomLayer.val_cast, original]
  have forest := packet.forests original zeta.index
  simpa only [layer] using forest

/-- The complete genuine NONE tally/count tail of the selected all-layer source.
The tally precedes every physical datum; no Word or second half is selected. -/
def q97ActualSelectedHalfNoneSource
    (parameters : Proposition325Parameters) (source : InitialGainMolecule)
    (K : LayerSelectionConstants) (cEight : ℝ)
    (lowestSource : source.molecule.data.layers.bounds.ellLo = 1)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (upper : q1213OriginalHalfUpper N R parameters.Gamma K)
    (lower : q1213OriginalHalfLower upper) : Prop :=
      ∀ _absent : lower.zetaD = none,
      let lowest : N.data.layers.bounds.ellLo = 1 := by
        rw [← trace.bounds_eq]
        exact lowestSource
      let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N upper.boundary)
        upper.lineSet none upper.zetaU
      let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) upper.zetaU
      let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
        N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
          q1217_actual_half_band_descendant_closed N.data R empty ordered upper.zetaU
      let F := generalCutOutputData N.data N.wellFormed A true
      let gain := q1217ActualOutputGain N.data N.wellFormed A
        (q1218ActualInitialGain trace source.gain) true
      let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
      let nativeY := Finset.univ.filter (fun a : F.incidence.Atom => (atoms a).val ∈ Y)
      let view := q1215_actual_output_thin_refinement N.data N.wellFormed A true R
      let entry := Finset.univ \ (view.atomsThinIio upper.zetaU \ nativeY)
      ∃ T : F.incidence.proposition1217Tally,
        T.start = Finset.univ ∧
        T.fourCount ≤ N.data.incidence.bondComponentNumber (R.atomsThinIio upper.zetaU \ Y) +
          N.data.incidence.bondComponentNumber (R.atomsAtThin upper.zetaU) ∧
        (T.fourCount : ℝ) ≤ 2 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
        (∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
          F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
          F.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
        (∀ (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
          (physicalDimension : ℕ) (D : N.data.incidence.SplittingData physicalDimension)
          (presentations : N.data.incidence.Definition73AtomBranchPresentationFamily)
          (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
            (presentations atom).definition73RegularContactStateSet D.eps),
          let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
          (q1217ActualSupportedNearEdges N lowest
            A closed candidate entry D).card ≤
            8 * T.steps.countP (fun sa => decide
              (F.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T) ∨
                F.incidence.PieceIsThirtyThreeA sa.1 sa.2))) ∧
        (∀ (physicalDimension : ℕ) (D : N.data.incidence.SplittingData physicalDimension),
          let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
          let inherited := q1217_inherited_link_splittingData nativeD F.links
          let actual := q1217_actual_tally_splittingData inherited T
          let count := T.steps.countP (fun sa => decide
            (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
              F.incidence.PieceIsThirtyThreeA sa.1 sa.2))
          (q1217HalfNoneRetained upper).card ≤ 20 * count +
            2 * q1213BoundaryUShift N R upper.boundary upper.layerOne (upper.thinIndex + 1) +
            4 * trace.stepCount) ∧
        ∀ (_five : 2 * K.cFive⁻¹ ≤ 1) (_six32 : 32 ≤ K.cSix)
          (physicalDimension : ℕ) (D : N.data.incidence.SplittingData physicalDimension),
          let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
          let inherited := q1217_inherited_link_splittingData nativeD F.links
          let actual := q1217_actual_tally_splittingData inherited T
          let count := T.steps.countP (fun sa => decide
            (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
              F.incidence.PieceIsThirtyThreeA sa.1 sa.2))
          (lower.rhoThird : ℝ) / 80 ≤ (count : ℝ) ∧
            cEight⁻¹ * (source.molecule.definition71Rho : ℝ) / 80 ≤ (count : ℝ)

/-- Both lower branches of one actual ALL selection. The NONE tail is retained
verbatim alongside the same N/trace/R/upper/lower used by the SOME consumer. -/
structure q97ActualSelectedAllLayerHalfPacket (parameters : Proposition325Parameters)
    (source : InitialGainMolecule) (K : LayerSelectionConstants) (cEight : ℝ)
    extends q97ActualSomeAllLayerHalfPacket parameters source K cEight where
  lowestSource : source.molecule.data.layers.bounds.ellLo = 1
  rho : N.definition71Rho = source.molecule.definition71Rho
  correctedBound : source.definition71Rho < 9 * source.molecule.definition71Rho
  lowerPositive : 0 < lower.rhoThird
  noneSource : q97ActualSelectedHalfNoneSource parameters source K cEight lowestSource
    N trace R empty ordered upper lower

theorem q97_actual_selected_all_layer_half_packet_of_source_clauses
    {d L Gamma : ℕ} {K : LayerSelectionConstants} {cTwo cThree cFour cEight : ℝ}
    (constants : CombinationConstants)
    (numeric : q97ActualSomeSelectedHalfNumeric d L Gamma K cTwo cThree cFour cEight constants)
    (parameters : Proposition325Parameters) (sameL : parameters.L = L) (sameGamma : parameters.Gamma = Gamma)
    (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule)
    (clauses : SmallRootClauses (parameters.fParameters ell) source)
    {family : Family} (input : QualifiedSourceInput source family d parameters.epsilon)
    (rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ) ≤
      K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) :
    Nonempty (q97ActualSelectedAllLayerHalfPacket parameters source K cEight) := by
  have sixTwo : 2 ≤ K.cSix := (by norm_num : (2 : ℝ) ≤ 32).trans numeric.six
  have layerCap : source.molecule.data.layers.bounds.ellHi ≤ parameters.L := by
    rw [clauses.highest]
    exact (parameters.fParameters ell).ell_le_L
  have caps : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
        (parameters.Gamma : ℤ) := fun layer cluster => ((clauses.carrier layer).2.2 cluster).2
  have lowerD : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      layer.val < source.molecule.data.layers.bounds.ellHi →
      source.gain.Definition320ClauseDAt source.molecule.wellFormed layer := by
    intro layer below
    apply clauses.lowerD layer
    simpa only [clauses.highest] using below
  have produced := actual_all_layer_half_source_of_source_clauses d
    (q97ActualSomeBranchwiseCaseConstants constants) K cEight sixTwo
    numeric.seven numeric.ten numeric.rootConstants parameters source clauses.lowest layerCap
    clauses.clauseB clauses.forests caps clauses.noTwo lowerD clauses.loopless clauses.atMostTwo
    input rootSmall gainSmall recSmall
    (by simpa only [sameL] using numeric.top)
    (by simpa only [sameL, sameGamma] using numeric.strongThin)
    (by simpa only [sameGamma] using numeric.hierarchy)
    (by simpa only [sameL, sameGamma] using numeric.scale)
  obtain ⟨reduction, _barePositive, correctedBound, _boundary, one, _adjacent,
    _crossing, _later, N, trace, completed, full, regular, noTwo, budget, _labels, rho,
    indices, empty, ordered, cap, _partition, _disjoint, _outside, forests,
    _sourceFibers, _zeroReader, _complement, _convex, zero, _nativeFibers, positive,
    upper, lower, sameCutoff, density, lowerPositive, _lowerUpper, forestUpper,
    closed, _zeroCount, noneSource⟩ := produced
  let base : q97ActualSomeAllLayerHalfPacket parameters source K cEight :=
    ⟨reduction, N, one, trace, completed, budget, full, regular, noTwo,
    actualGlobalThinRefinement N.data N.wellFormed indices, empty, ordered, cap,
    (fun layer k => forests layer (Finset.mem_univ _) k), zero, positive, closed,
    upper, lower, sameCutoff, density, forestUpper⟩
  exact ⟨{ toq97ActualSomeAllLayerHalfPacket := base
           lowestSource := clauses.lowest
           rho := rho
           correctedBound := correctedBound
           lowerPositive := lowerPositive
           noneSource := noneSource }⟩

/-- Execute the actual all-layer source exactly once. This projection
stores the existing produced geometry needed by the SOME caller. -/
theorem q97_actual_some_all_layer_half_packet_of_source_clauses
    {d L Gamma : ℕ} {K : LayerSelectionConstants} {cTwo cThree cFour cEight : ℝ}
    (constants : CombinationConstants)
    (numeric : q97ActualSomeSelectedHalfNumeric d L Gamma K cTwo cThree cFour cEight constants)
    (parameters : Proposition325Parameters) (sameL : parameters.L = L) (sameGamma : parameters.Gamma = Gamma)
    (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule)
    (clauses : SmallRootClauses (parameters.fParameters ell) source)
    {family : Family} (input : QualifiedSourceInput source family d parameters.epsilon)
    (rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ) ≤
      K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) :
    Nonempty (q97ActualSomeAllLayerHalfPacket parameters source K cEight) := by
  obtain ⟨packet⟩ := q97_actual_selected_all_layer_half_packet_of_source_clauses constants numeric
    parameters sameL sameGamma ell source clauses input rootSmall gainSmall recSmall
  exact ⟨packet.toq97ActualSomeAllLayerHalfPacket⟩

/-- The actual lower forest and both shifted numerical records are
produced from the same ALL packet and original common powers. -/
def q97ActualSomeAllLayerHalfPacket.final_source_of_selected
    {d L Gamma : ℕ} {K : LayerSelectionConstants} {cTwo cThree cFour cEight : ℝ}
    (constants : CombinationConstants)
    (numeric : q97ActualSomeSelectedHalfNumeric d L Gamma K cTwo cThree cFour cEight constants)
    {parameters : Proposition325Parameters} (sameL : parameters.L = L) (sameGamma : parameters.Gamma = Gamma)
    (ell : PositiveCumulantLayerIndex parameters.L) {source : InitialGainMolecule}
    (clauses : SmallRootClauses (parameters.fParameters ell) source)
    (rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (packet : q97ActualSomeAllLayerHalfPacket parameters source K cEight)
    (lowerLayer : ThinLayer packet.N.data.layers.bounds) (selected : packet.lower.zetaD = some lowerLayer) :
    q97ActualSomeFinalCellSource (parameters.fParameters ell) source.molecule packet.N source.gain d K
      cTwo cThree cFour cEight (q97ActualSomeBranchwiseCaseConstants constants) := by
  have lowest : packet.N.data.layers.bounds.ellLo = 1 := by
    rw [← packet.trace.bounds_eq]
    exact clauses.lowest
  have layerCap : packet.N.data.layers.bounds.ellHi ≤ parameters.L := by
    rw [← packet.trace.bounds_eq, clauses.highest]
    exact (parameters.fParameters ell).ell_le_L
  have sixTwo : 2 ≤ K.cSix := (by norm_num : (2 : ℝ) ≤ 32).trans numeric.six
  have records := q1213_half_uniform_original_constants lowest parameters.L layerCap
    packet.upper packet.lower sixTwo
    (by simpa only [sameL, sameGamma] using numeric.fiveThin)
    (by simpa only [sameL, sameGamma] using numeric.sixGrowth)
    (by simpa only [sameL, sameGamma] using numeric.sevenGrowth)
    (by simpa only [sameGamma] using numeric.hierarchy) cEight numeric.fiveEight
    (by simpa only [sameL, sameGamma] using numeric.scale) numeric.tenPower numeric.twelvePower
  exact
    { dimension := numeric.dimension
      sourceLowest := clauses.lowest
      sourceClauseB := clauses.clauseB
      sourceForests := clauses.forests
      sourceLifespans := clauses.lifespans
      sourceNoTwo := clauses.noTwo
      sourceLayerCap := by
        rw [clauses.highest]
        exact (parameters.fParameters ell).ell_le_L
      one := packet.one
      budgetLayers := Finset.univ
      completedLayers := Finset.univ
      ownerLayers := Finset.subset_univ _
      trace := packet.trace
      budget := packet.budget
      completed := packet.completed
      sourceCaps := fun layer _member cluster => ((clauses.carrier layer).2.2 cluster).2
      R := packet.R
      empty := packet.empty
      cap := packet.cap
      ordered := packet.ordered
      forests := fun layer _member k => packet.forests layer k
      zero := packet.zero
      positive := packet.positive
      closed := packet.closed
      sel := packet.upper
      lower := packet.lower
      sameCutoff := packet.sameCutoff
      cutoff := packet.sameCutoff
      lowerLayer := lowerLayer
      selected := selected
      forestUpper := packet.forestUpper
      forestLower := packet_thin_forest packet lowerLayer
      regular := packet.regular
      noTwo := packet.noTwo
      full := packet.full
      reduction := packet.reduction
      numericConstants := records.1
      thinConstants := records.2
      threePower := numeric.threePower
      fourPower := numeric.fourPower
      fivePower := numeric.fivePower
      large := numeric.large
      six := sixTwo
      seven := (by norm_num : (2 : ℝ) ≤ 3).trans numeric.seven
      fiveEight := numeric.fiveEight
      eightTwo := numeric.eightTwo
      fiveThin := by subst sameL sameGamma; exact numeric.fiveThin
      sixGrowth := by subst sameL sameGamma; exact numeric.sixGrowth
      sevenGrowth := by subst sameL sameGamma; exact numeric.sevenGrowth
      hierarchy := by subst sameL sameGamma; exact numeric.hierarchy
      scale := by subst sameL sameGamma; exact numeric.scale
      tenPower := numeric.tenPower
      twelvePower := numeric.twelvePower
      rootConstants := numeric.rootConstants
      thirteen := numeric.thirteen
      rootSmall := rootSmall.le
      gainSmall := gainSmall
      halfDensity := packet.density }

private theorem certificate_at_original_epsilon
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {constants : Constants}
    {epsilon originalEpsilon : ℝ} (read : epsilon = originalEpsilon)
    (input : QualifiedSourceInput source family d originalEpsilon)
    (produced : Nonempty (CertifiedOutput constants (read.symm ▸ input))) :
    Nonempty (CertifiedOutput constants input) := by
  cases read
  exact produced

/-- Fix the common base/epsilon first, run one ALL source prefix and half,
then consume its real selected SOME branch. The NONE packet is left to
its already produced branch; recLarge is handled separately by its owner. -/
theorem q97_actual_selected_some_all_layer_certified_output_uniform_of_source_clauses
    {d L Gamma : ℕ} {K : LayerSelectionConstants} {cTwo cThree cFour cEight : ℝ}
    (constants : CombinationConstants)
    (numeric : q97ActualSomeSelectedHalfNumeric d L Gamma K cTwo cThree cFour cEight constants) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters)
        (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule)
        (_clauses : SmallRootClauses (parameters.fParameters ell) source)
        (_rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
        (_gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
        (_recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation : ℝ) ≤
          K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
        (family : Family) (input : QualifiedSourceInput source family d parameters.epsilon),
        ∃ packet : q97ActualSomeAllLayerHalfPacket parameters source K cEight,
          ∀ (lowerLayer : ThinLayer packet.N.data.layers.bounds)
            (_selected : packet.lower.zetaD = some lowerLayer),
            ∀ (D : source.molecule.data.incidence.SplittingData d)
              (_originalEpsilon : D.eps = parameters.epsilon),
              Nonempty (CertifiedOutput
                (q97ActualSomeBranchwiseCaseConstants constants).toConstants input) := by
  have sixTwo : 2 ≤ K.cSix := (by norm_num : (2 : ℝ) ≤ 32).trans numeric.six
  have uniform := q97_actual_some_final_certified_output_uniform_of_source_clauses
    d L Gamma numeric.dimension K sixTwo cTwo cThree cFour cEight constants
  dsimp only at uniform
  obtain ⟨epsilon0, positive, atMostOne, producer⟩ := uniform numeric.casePayment
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro parameters compatible sameL sameGamma small ell source clauses rootSmall gainSmall recSmall family input
  obtain ⟨packet⟩ := q97_actual_some_all_layer_half_packet_of_source_clauses constants numeric
    parameters sameL sameGamma ell source clauses input rootSmall gainSmall recSmall
  refine ⟨packet, ?_⟩
  intro lowerLayer selected
  let facts := packet.final_source_of_selected constants numeric sameL sameGamma ell clauses
    rootSmall gainSmall lowerLayer selected
  obtain ⟨_TW, _TE, _weakWhole, _emptyWhole, outputs⟩ := producer parameters compatible sameL sameGamma
    small ell source.molecule packet.N source.gain clauses.highest clauses.carrier facts
  intro D originalEpsilon
  let actualInput : QualifiedSourceInput source family d D.eps := originalEpsilon.symm ▸ input
  have produced := outputs family D originalEpsilon actualInput
  exact certificate_at_original_epsilon originalEpsilon input produced

/-- Keep the exact selected packet and project its same certified Output.
No source, half, final selector or native E word is selected a second time. -/
theorem q97_actual_selected_some_all_layer_output_uniform_of_source_clauses
    {d L Gamma : ℕ} {K : LayerSelectionConstants} {cTwo cThree cFour cEight : ℝ}
    (constants : CombinationConstants)
    (numeric : q97ActualSomeSelectedHalfNumeric d L Gamma K cTwo cThree cFour cEight constants) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters)
        (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule)
        (_clauses : SmallRootClauses (parameters.fParameters ell) source)
        (_rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
        (_gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
        (_recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation : ℝ) ≤
          K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
        (family : Family) (input : QualifiedSourceInput source family d parameters.epsilon),
        ∃ packet : q97ActualSomeAllLayerHalfPacket parameters source K cEight,
          ∀ (lowerLayer : ThinLayer packet.N.data.layers.bounds)
            (_selected : packet.lower.zetaD = some lowerLayer),
            ∀ (D : source.molecule.data.incidence.SplittingData d)
              (_originalEpsilon : D.eps = parameters.epsilon),
              ∃ output : Output (q97ActualSomeBranchwiseCaseConstants constants).toConstants input,
                Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output := by
  have certified := q97_actual_selected_some_all_layer_certified_output_uniform_of_source_clauses
    constants numeric
  obtain ⟨epsilon0, positive, atMostOne, producer⟩ := certified
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro parameters compatible sameL sameGamma small ell source clauses rootSmall gainSmall recSmall family input
  obtain ⟨packet, outputs⟩ := producer parameters compatible sameL sameGamma small ell
    source clauses rootSmall gainSmall recSmall family input
  refine ⟨packet, ?_⟩
  intro lowerLayer selected D originalEpsilon
  obtain ⟨certificate⟩ := outputs lowerLayer selected D originalEpsilon
  exact ⟨certificate.output, q97_lowerNoWeakExport_of_certifiedC12Output certificate⟩

end
end Boltzmann.HardSphere.Proposition97Qualified
