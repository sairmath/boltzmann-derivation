module

public import Boltzmann.Estimates.Prop1217Remark102ActualNearFreeCount
public import Boltzmann.Estimates.Prop1217ActualHalfNoneUniformShapeNumeric
public import Boltzmann.Estimates.Prop1217HalfNoneOriginalPowers
public import Boltzmann.Estimates.Prop1213ActualHalfSelectorDensity

/-!
# Original no-lower-layer gain from counted Remark 10.2 good pieces

Use actual supported OWN identities without a near/far split. Original
source coverage and the genuine eight-to-one good-piece count give a
pure good count on the SAME geometry-only tally. The original constant
hierarchy absorbs its actual Four budget and recovers both rhoThird/C4
and the full pre-deletion rho/C11 gain. No far count is renamed good;
every counted piece has the first-cut witnesses from the actual tally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents
open scoped BigOperators

private theorem supported_charge_density
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data)
    (chosenLayers : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosenLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ a b, N.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (absent : lower.zetaD = none)
    (five : 2 * K.cFive⁻¹ ≤ 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    {d : ℕ} (D : N.data.incidence.SplittingData d) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
      N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed N.data R empty ordered sel.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement N.data N.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    let supported := q1217ActualSupportedEffectiveEdges N lowest A closed candidate entry
    let nextAvoidance := q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1)
    let total := layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation
    (q1217HalfNoneRetained sel).card ≤ 2 * supported.card + 2 * nextAvoidance + 4 * total ∧
      (lower.rhoThird : ℝ) / 2 ≤ 2 * (supported.card : ℝ) + 2 * nextAvoidance + 4 * total := by
  intro lowest Y A closed free atoms nativeY view entry supported nextAvoidance total
  obtain ⟨first, second, injective, actual, nonempty, count, density⟩ :=
    q1217_actual_reached_charge_density M N member trace chosenLayers budget R empty cap ordered
      sel lower absent five candidate
  let chosen := q1217HalfLinkedRetained sel
  let reached : Finset {p // p ∈ chosen} := Finset.univ.filter fun p =>
    N.data.incidence.LineIntersectsAtomSet A (N.data.incidence.lineOfEdge (second p).val)
  let embed := q1217ActualReachedBottomEmbedding N.data N.wellFormed A closed
  have witnesses (p : {p // p ∈ reached}) :
      ∃ edge : q1217ActualFreeEffectiveEdge N lowest A candidate,
        initialLinkReplacementBottomEndpoints N lowest candidate edge.val = Sym2.mk (first p.val) (second p.val) ∧
        edge ∈ supported := by
    have retained : p.val.val ∈ q1217HalfNoneRetained sel := (Finset.mem_filter.mp p.val.property).1
    have secondReached := (Finset.mem_filter.mp p.property).2
    let firstReached := q1217_half_supported_line_reaches_band R sel p.val.val retained _ (actual p.val).2.2.2
    let firstNative := embed ⟨first p.val, firstReached⟩
    let secondNative := embed ⟨second p.val, secondReached⟩
    obtain ⟨different, firstNonempty, secondNonempty, intact, _distance, edge, originalPair, nativePair⟩ :=
      q1217_actual_reached_support_pair_geometry N lowest R empty ordered sel candidate p.val.val retained
        (first p.val) (second p.val) (actual p.val).1 (nonempty p.val secondReached)
        (Ne.symm (actual p.val).2.1) (actual p.val).2.2.1 (actual p.val).2.2.2 secondReached D
    refine ⟨edge, originalPair, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, firstNative, secondNative,
      different, firstNonempty, secondNonempty, intact, nativePair⟩
  choose assigned ends covered using witnesses
  have charges := q1217_endpoint_pair_charge_count
    (fun p : {p // p ∈ reached} => first p.val) (injective.comp Subtype.val_injective)
    (fun edge : q1217ActualFreeEffectiveEdge N lowest A candidate =>
      initialLinkReplacementBottomEndpoints N lowest candidate edge.val)
    assigned supported covered (fun p => by rw [ends p]; exact Sym2.mem_mk_left _ _)
  have pairCount : reached.card ≤ 2 * supported.card := by
    simpa only [Fintype.card_coe] using charges
  have realCount : (reached.card : ℝ) ≤ 2 * (supported.card : ℝ) := by
    exact_mod_cast pairCount
  constructor
  · change (q1217HalfNoneRetained sel).card ≤ reached.card + 2 * nextAvoidance + 4 * total at count
    omega
  · change (lower.rhoThird : ℝ) / 2 ≤ (reached.card : ℝ) + 2 * nextAvoidance + 4 * total at density
    linarith


private theorem final_coefficient {cFour cEight : ℝ} (fourOne : 1 ≤ cFour)
    (order : cFour ≤ cEight) :
    (((cEight ^ 100) ^ 100) ^ 100)⁻¹ ≤ cFour⁻¹ * cEight⁻¹ := by
  have fourPositive : 0 < cFour := zero_lt_one.trans_le fourOne
  have eightPositive : 0 < cEight := fourPositive.trans_le order
  have eightOne : 1 ≤ cEight := fourOne.trans order
  have nineOne : 1 ≤ cEight ^ 100 := one_le_pow₀ eightOne
  have tenOne : 1 ≤ (cEight ^ 100) ^ 100 := one_le_pow₀ nineOne
  have square : cEight ^ 2 ≤ cEight ^ 100 := pow_le_pow_right₀ eightOne (by norm_num)
  have next : cEight ^ 100 ≤ (cEight ^ 100) ^ 100 := le_self_pow₀ nineOne (by norm_num)
  have last : (cEight ^ 100) ^ 100 ≤ ((cEight ^ 100) ^ 100) ^ 100 := le_self_pow₀ tenOne (by norm_num)
  have product : cFour * cEight ≤ ((cEight ^ 100) ^ 100) ^ 100 := by
    have weighted := mul_le_mul_of_nonneg_right order eightPositive.le
    nlinarith [square.trans (next.trans last)]
  have inverse := inv_anti₀ (mul_pos fourPositive eightPositive) product
  simpa only [mul_inv_rev, mul_comm] using inverse

/-- The original no-lower-layer source produces a pure Remark 10.2
#good count and the original C4/C11 gains, with the SAME D, tally and
pre-deletion rho. The intermediate 1/64 count suffices for the unchanged
original hundredth-power hierarchy; the printed auxiliary 1/8 is not claimed. -/
theorem q1217_actual_half_none_remark102_original_gain
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data)
    (chosenLayers : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosenLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ a b, N.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zeroClosed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (absent : lower.zetaD = none)
    (five : 2 * K.cFive⁻¹ ≤ 1) (six : 32 ≤ K.cSix)
    (reduction : q1213OriginalReduction M K) (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (parameters.recollisionCap + 2))
    (hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull)
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU)) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
      N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed N.data R empty ordered sel.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    ∃ T : free.incidence.proposition1217Tally, T.start = Finset.univ ∧
      T.fourCount ≤ N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
        free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    (d : ℕ) (D : N.data.incidence.SplittingData d)
    (_reductionOne : ∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
        N.data.incidence.PieceIsThirtyThreeA H B → N.data.incidence.IsGoodPiece H B D)
    (cTwo cThree cFour : ℝ) (_threePower : cThree = cTwo ^ 100)
    (_fourPower : cFour = cThree ^ 100) (_fivePower : K.cFive = cFour ^ 100)
    (_large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (cEight : ℝ) (_eightOrder : K.cFive ≤ cEight)
    (_scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight),
      let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
      let links := q1217Remark102Links free.incidence (q1217ActualFreeEffectivePairs N lowest A closed candidate)
      let good := q1217Remark102GoodCount nativeD T links
      (lower.rhoThird : ℝ) / 64 ≤ (good : ℝ) ∧
      cFour⁻¹ * (lower.rhoThird : ℝ) ≤ proposition1217Gain d good T.fourCount ∧
      (((cEight ^ 100) ^ 100) ^ 100)⁻¹ * (M.definition71Rho : ℝ) ≤
        proposition1217Gain d good T.fourCount := by
  intro lowest Y A closed free
  let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
  let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
  let view := q1215_actual_output_thin_refinement N.data N.wellFormed A true R
  let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
  obtain ⟨T, start, fourBudget, shapes, goodAll⟩ := q1217_actual_half_none_remark102_count
    N lowest regular noTwo full R empty ordered sel forestUpper
  have componentBudget := q1213_actual_half_none_four_budget M N member trace chosenLayers budget R empty cap
    ordered zeroClosed positive zero sel lower absent (by linarith) reduction L layerCap thin hierarchy
  have castBudget : (T.fourCount : ℝ) ≤
      (N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) : ℝ) +
        (N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) : ℝ) := by
    exact_mod_cast fourBudget
  have nonnegative : 0 ≤ K.cFive⁻¹ * (lower.rhoThird : ℝ) :=
    mul_nonneg (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive) (Nat.cast_nonneg _)
  have sourceReduction := q1213_actual_prefix_original_reduction M N member trace K reduction
  have nativeCap : N.data.layers.bounds.ellHi ≤ L := by rw [← trace.bounds_eq]; exact layerCap
  have loss := q1217_half_none_exception_loss_quarter sel lower absent six sourceReduction L nativeCap thin
  refine ⟨T, start, fourBudget, by linarith, shapes, ?_⟩
  intro candidate d D reductionOne cTwo cThree cFour threePower fourPower fivePower large cEight eightOrder scale
    nativeD links good
  have goodCount := goodAll candidate d D reductionOne
  have realCount : ((q1217ActualSupportedEffectiveEdges N lowest A closed candidate entry).card : ℝ) ≤
      8 * (good : ℝ) := by
    exact_mod_cast goodCount
  have density := (supported_charge_density M N member trace chosenLayers budget R empty cap ordered
    sel lower absent five candidate D).2
  change (lower.rhoThird : ℝ) / 2 ≤
    2 * ((q1217ActualSupportedEffectiveEdges N lowest A closed candidate entry).card : ℝ) +
      2 * (q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1) : ℝ) +
      4 * (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) at density
  have pureCount : (lower.rhoThird : ℝ) / 64 ≤ (good : ℝ) := by linarith
  have coefficient : cFour⁻¹ ≤ upsilon d / 128 - 100 * (d : ℝ) * K.cFive⁻¹ := by
    rw [fivePower, fourPower, threePower]
    exact q1217_half_none_constants_original_powers d large
  have weightedCount := mul_le_mul_of_nonneg_left pureCount
    (show 0 ≤ upsilon d / 2 from div_nonneg (upsilon_pos d).le (by norm_num))
  have numeric : (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) := by linarith
  have cost := mul_le_mul_of_nonneg_left numeric (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))
  have weightedCoefficient := mul_le_mul_of_nonneg_right coefficient (Nat.cast_nonneg lower.rhoThird)
  have gain : cFour⁻¹ * (lower.rhoThird : ℝ) ≤ proposition1217Gain d good T.fourCount := by
    unfold proposition1217Gain
    nlinarith
  have selectedScale := (q1213_half_scale_uniform lowest L nativeCap sel lower).trans scale
  have sourceDensity := q1213_actual_half_original_density M N member trace R K sel lower (by linarith) cEight selectedScale
  have twoOne : 1 ≤ cTwo := le_trans (by norm_num) ((le_max_left _ _).trans large)
  have fourOne : 1 ≤ cFour := by
    rw [fourPower, threePower]
    exact one_le_pow₀ (one_le_pow₀ twoOne)
  have fourFive : cFour ≤ K.cFive := by
    rw [fivePower]
    exact le_self_pow₀ fourOne (by norm_num)
  have coefficient := final_coefficient fourOne (fourFive.trans eightOrder)
  have weighted := mul_le_mul_of_nonneg_right coefficient (Nat.cast_nonneg M.definition71Rho)
  have retained := mul_le_mul_of_nonneg_left sourceDensity (inv_nonneg.mpr (zero_le_one.trans fourOne))
  have fullDensity : (((cEight ^ 100) ^ 100) ^ 100)⁻¹ * (M.definition71Rho : ℝ) ≤
      cFour⁻¹ * (lower.rhoThird : ℝ) := by
    apply le_trans ?_ retained
    simpa only [mul_assoc] using weighted
  exact ⟨pureCount, gain, fullDensity.trans gain⟩

end Boltzmann.HardSphere
