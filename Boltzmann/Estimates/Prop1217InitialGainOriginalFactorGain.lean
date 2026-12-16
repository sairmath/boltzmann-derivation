module

public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudget
public import Boltzmann.Estimates.Prop1217ActualHalfNoneOriginalFactorGain

/-!
# Original full-rho factor upper bound with isolated initial gains

One actual tally on the same actual cut output supplies its original Four
budget. The original scalar is paid exactly once together with the old
reached link product. Original C4 and C11 constants absorb the actual
exception and Four costs. This is a pointwise factor upper bound; it does
not reclassify unary support as an old good piece or assert an integral
identity or a pure equation-(12.11) count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents
open scoped BigOperators

private theorem initialGain_q1213_actual_prefix_original_reduction
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (K : LayerSelectionConstants)
    (reduction : q1213OriginalReduction M K) : q1213OriginalReduction N K := by
  have forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer :=
    fun layer => member.2.2.2.2.2.1.1 layer
  constructor
  · rw [q1213_actual_prefix_root_count trace, q1213_actual_prefix_original_rho M N trace forests]
    exact reduction.root_card_le
  · rw [q1213_actual_prefix_total_recollisions_eq M N trace forests,
      q1213_actual_prefix_original_rho M N trace forests]
    exact reduction.recollisions_le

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

theorem q1217_initialGain_actual_half_none_original_factor_gain
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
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
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull)
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU))
    {d : ℕ} (D : N.data.incidence.SplittingData d) (small : D.eps ≤ 1)
    (presentations : N.data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (reductionOne : ∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
        N.data.incidence.PieceIsThirtyThreeA H B → N.data.incidence.IsGoodPiece H B D)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet N)) → InitialLinkBoundaryConvention)
    (cTwo cThree cFour : ℝ) (threePower : cThree = cTwo ^ 100)
    (fourPower : cFour = cThree ^ 100) (fivePower : K.cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (cEight : ℝ) (eightOrder : K.cFive ≤ cEight)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
      N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed N.data R empty ordered sel.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    ∃ T : free.incidence.proposition1217Tally, T.start = Finset.univ ∧
      T.fourCount ≤ N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
      Real.rpow D.eps
          (proposition1217Gain d (T.goodCount (q1217_actual_tally_splittingData nativeD T)) T.fourCount) *
        (gain.factor d D.eps * q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary) ≤
          Real.rpow D.eps (cFour⁻¹ * (lower.rhoThird : ℝ)) ∧
      Real.rpow D.eps
          (proposition1217Gain d (T.goodCount (q1217_actual_tally_splittingData nativeD T)) T.fourCount) *
        (gain.factor d D.eps * q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary) ≤
          Real.rpow D.eps ((((cEight ^ 100) ^ 100) ^ 100)⁻¹ * (M.definition71Rho : ℝ)) := by
  intro lowest Y A closed free nativeD
  obtain ⟨T, start, fourBudget, _counts, _payment, unabsorbed⟩ :=
    q1217_initialGain_actual_half_none_near_far_tally M N gain member trace chosenLayers budget
      R empty cap ordered sel lower absent five candidate regular noTwo full forestUpper
      D small presentations contact reductionOne boundary
  have components := q1213_initialGain_actual_half_none_four_budget M N gain member trace chosenLayers budget
    R empty cap ordered zeroClosed positive zero sel lower absent (by linarith)
      reduction L layerCap thin hierarchy
  have castBudget : (T.fourCount : ℝ) ≤
      (N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) : ℝ) +
        (N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) : ℝ) := by
    exact_mod_cast fourBudget
  have nonnegative : 0 ≤ K.cFive⁻¹ * (lower.rhoThird : ℝ) :=
    mul_nonneg (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive) (Nat.cast_nonneg _)
  have numeric : (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) := by linarith
  have sourceReduction := initialGain_q1213_actual_prefix_original_reduction M N gain member trace K reduction
  have nativeCap : N.data.layers.bounds.ellHi ≤ L := by rw [← trace.bounds_eq]; exact layerCap
  have loss := q1217_half_none_exception_loss_quarter sel lower absent six sourceReduction L nativeCap thin
  have scaledLoss := mul_le_mul_of_nonneg_left loss
    (show 0 ≤ upsilon d / 32 from div_nonneg (upsilon_pos d).le (by norm_num))
  have cost := mul_le_mul_of_nonneg_left numeric (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))
  have coefficient : cFour⁻¹ ≤ upsilon d / 128 - 100 * (d : ℝ) * K.cFive⁻¹ := by
    rw [fivePower, fourPower, threePower]
    exact q1217_half_none_constants_original_powers d large
  have scaledCoefficient := mul_le_mul_of_nonneg_right coefficient (Nat.cast_nonneg lower.rhoThird)
  have absorbed : cFour⁻¹ * (lower.rhoThird : ℝ) ≤
      upsilon d / 64 * (lower.rhoThird : ℝ) -
        upsilon d / 16 * (q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1) : ℝ) -
          upsilon d / 8 * (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) -
            (d : ℝ) * (T.fourCount : ℝ) := by nlinarith
  have factor := unabsorbed.trans (Real.rpow_le_rpow_of_exponent_ge D.eps_pos small absorbed)
  have selectedScale := (q1213_half_scale_uniform lowest L nativeCap sel lower).trans scale
  have density : cEight⁻¹ * (M.definition71Rho : ℝ) ≤ (lower.rhoThird : ℝ) := by
    have scalePositive : 0 < 4 * K.cSeven ^ q1213BoundaryIndex sel.boundary *
        K.cSix ^ sel.thinIndex * K.cFive ^ lower.exponent := by
      have sevenPositive := zero_lt_one.trans_le K.one_le_cSeven
      have sixPositive := zero_lt_one.trans_le K.one_le_cSix
      have fivePositive := zero_lt_one.trans_le K.one_le_cFive
      positivity
    have eightPositive : 0 < cEight := scalePositive.trans_le selectedScale
    have originalDensity := q1213_half_original_density lower (by linarith)
    rw [q1213_actual_prefix_original_rho M N trace
      (fun layer => member.2.2.2.2.2.1.1 layer)] at originalDensity
    have enlarged := originalDensity.trans
      (mul_le_mul_of_nonneg_right selectedScale (Nat.cast_nonneg lower.rhoThird))
    calc
      _ ≤ cEight⁻¹ * (cEight * (lower.rhoThird : ℝ)) :=
        mul_le_mul_of_nonneg_left enlarged (inv_pos.mpr eightPositive).le
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ eightPositive.ne', one_mul]
  have twoOne : 1 ≤ cTwo := le_trans (by norm_num) ((le_max_left _ _).trans large)
  have fourOne : 1 ≤ cFour := by
    rw [fourPower, threePower]
    exact one_le_pow₀ (one_le_pow₀ twoOne)
  have fourFive : cFour ≤ K.cFive := by
    rw [fivePower]
    exact le_self_pow₀ fourOne (by norm_num)
  have finalCoefficient := final_coefficient fourOne (fourFive.trans eightOrder)
  have weighted := mul_le_mul_of_nonneg_right finalCoefficient (Nat.cast_nonneg M.definition71Rho)
  have retained := mul_le_mul_of_nonneg_left density (inv_nonneg.mpr (zero_le_one.trans fourOne))
  have exponent : (((cEight ^ 100) ^ 100) ^ 100)⁻¹ * (M.definition71Rho : ℝ) ≤
      cFour⁻¹ * (lower.rhoThird : ℝ) := by
    apply le_trans ?_ retained
    simpa only [mul_assoc] using weighted
  exact ⟨T, start, fourBudget, numeric, factor,
    factor.trans (Real.rpow_le_rpow_of_exponent_ge D.eps_pos small exponent)⟩

end Boltzmann.HardSphere
