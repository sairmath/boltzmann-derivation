module

public import Boltzmann.Estimates.Prop1217ActualHalfNoneSparseShapeNumeric
public import Boltzmann.Estimates.Prop1217HalfNoneOriginalPowers
public import Boltzmann.Estimates.Prop1213ActualHalfSelectorDensity

/-!
# Original full-rho gain and permitted shapes on ONE actual cutting

The actual geometry chooses one cutting before every physical state and
OWN candidate. Its retained two/three/four/pair-A shapes accompany the
sparse original-witness and far-factor gain through the original full
pre-deletion rho/C11 bound. No second tally supplies the shape facts;
this is the same constructive cutting throughout.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents
open scoped BigOperators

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

/-- One actual geometry-only cutting earns the original full-rho factor
gain using only the sparse actual original good witnesses. -/
theorem q1217_actual_half_none_uniform_sparse_shape_factor_gain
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
    (d : ℕ) (D : N.data.incidence.SplittingData d) (_small : D.eps ≤ 1)
    (presentations : N.data.incidence.Definition73AtomBranchPresentationFamily)
    (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (_reductionOne : ∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
        N.data.incidence.PieceIsThirtyThreeA H B → N.data.incidence.IsGoodPiece H B D)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet N)) → InitialLinkBoundaryConvention)
    (cTwo cThree cFour : ℝ) (_threePower : cThree = cTwo ^ 100)
    (_fourPower : cFour = cThree ^ 100) (_fivePower : K.cFive = cFour ^ 100)
    (_large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (cEight : ℝ) (_eightOrder : K.cFive ≤ cEight)
    (_scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight),
      let far := q1217ActualFreeFarEffectiveEdges N lowest A closed candidate D
      let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
      let selected := q1217ActualSparseWitnessChoice nativeD T lower.rhoThird
        ((fun edge => (nativeD.x edge, nativeD.v edge)), nativeD.t)
      (lower.rhoThird : ℝ) / 4 ≤
        16 * (q1217SparseWitnessCount selected : ℝ) +
          2 * far.card ∧
      q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary ≤
        initialLinkFarFactor d D.eps ^ far.card ∧
      cFour⁻¹ * (lower.rhoThird : ℝ) ≤
        proposition1217Gain d (q1217SparseWitnessCount selected) T.fourCount +
          upsilon d / 16 * (far.card : ℝ) ∧
      Real.rpow D.eps
          (proposition1217Gain d (q1217SparseWitnessCount selected) T.fourCount) *
        q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary ≤
          Real.rpow D.eps (cFour⁻¹ * (lower.rhoThird : ℝ)) ∧
      Real.rpow D.eps
          (proposition1217Gain d (q1217SparseWitnessCount selected) T.fourCount) *
        q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary ≤
          Real.rpow D.eps ((((cEight ^ 100) ^ 100) ^ 100)⁻¹ * (M.definition71Rho : ℝ)) := by
  intro lowest Y A closed free
  obtain ⟨T, start, fourBudget, numeric, shapes, uniform⟩ :=
    q1217_actual_half_none_uniform_sparse_shape_numeric_tally M N member trace chosenLayers budget R empty cap ordered
      zeroClosed positive zero sel lower absent five six reduction L layerCap thin hierarchy
      regular noTwo full forestUpper
  refine ⟨T, start, fourBudget, numeric, shapes, ?_⟩
  intro candidate d D small presentations contact reductionOne boundary cTwo cThree cFour
    threePower fourPower fivePower large cEight eightOrder scale far nativeD selected
  obtain ⟨counts, payment⟩ := uniform candidate d D small presentations contact reductionOne boundary
  let gain := proposition1217Gain d (q1217SparseWitnessCount selected) T.fourCount
  have coefficient : cFour⁻¹ ≤ upsilon d / 128 - 100 * (d : ℝ) * K.cFive⁻¹ := by
    rw [fivePower, fourPower, threePower]
    exact q1217_half_none_constants_original_powers d large
  have scaledDensity := mul_le_mul_of_nonneg_left counts
    (show 0 ≤ upsilon d / 32 from div_nonneg (upsilon_pos d).le (by norm_num))
  have cost := mul_le_mul_of_nonneg_left numeric (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))
  have scaledCoefficient := mul_le_mul_of_nonneg_right coefficient (Nat.cast_nonneg lower.rhoThird)
  have joint : cFour⁻¹ * (lower.rhoThird : ℝ) ≤ gain + upsilon d / 16 * (far.card : ℝ) := by
    dsimp only [gain, proposition1217Gain]
    nlinarith
  have exponent : cFour⁻¹ * (lower.rhoThird : ℝ) ≤ gain + upsilon d * (far.card : ℝ) := by
    have nonnegative : 0 ≤ upsilon d * (far.card : ℝ) := mul_nonneg (upsilon_pos d).le (Nat.cast_nonneg _)
    nlinarith
  have farPower : initialLinkFarFactor d D.eps ^ far.card = Real.rpow D.eps (upsilon d * (far.card : ℝ)) := by
    change (Real.rpow D.eps (upsilon d)) ^ far.card = _
    exact (Real.rpow_mul_natCast D.eps_pos.le _ _).symm
  have factor : Real.rpow D.eps gain * q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary ≤
      Real.rpow D.eps (cFour⁻¹ * (lower.rhoThird : ℝ)) := by
    calc
      _ ≤ Real.rpow D.eps gain * initialLinkFarFactor d D.eps ^ far.card :=
        mul_le_mul_of_nonneg_left payment (Real.rpow_nonneg D.eps_pos.le _)
      _ = Real.rpow D.eps (gain + upsilon d * (far.card : ℝ)) := by
        rw [farPower]
        exact (Real.rpow_add D.eps_pos gain _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge D.eps_pos small exponent
  have nativeCap : N.data.layers.bounds.ellHi ≤ L := by rw [← trace.bounds_eq]; exact layerCap
  have selectedScale := (q1213_half_scale_uniform lowest L nativeCap sel lower).trans scale
  have density := q1213_actual_half_original_density M N member trace R K sel lower (by linarith) cEight selectedScale
  have twoOne : 1 ≤ cTwo := le_trans (by norm_num) ((le_max_left _ _).trans large)
  have fourOne : 1 ≤ cFour := by
    rw [fourPower, threePower]
    exact one_le_pow₀ (one_le_pow₀ twoOne)
  have fourFive : cFour ≤ K.cFive := by
    rw [fivePower]
    exact le_self_pow₀ fourOne (by norm_num)
  have coefficient := final_coefficient fourOne (fourFive.trans eightOrder)
  have weighted := mul_le_mul_of_nonneg_right coefficient (Nat.cast_nonneg M.definition71Rho)
  have retained := mul_le_mul_of_nonneg_left density (inv_nonneg.mpr (zero_le_one.trans fourOne))
  have exponent : (((cEight ^ 100) ^ 100) ^ 100)⁻¹ * (M.definition71Rho : ℝ) ≤
      cFour⁻¹ * (lower.rhoThird : ℝ) := by
    apply le_trans ?_ retained
    simpa only [mul_assoc] using weighted
  exact ⟨counts, payment, joint, factor,
    factor.trans (Real.rpow_le_rpow_of_exponent_ge D.eps_pos small exponent)⟩

end Boltzmann.HardSphere
