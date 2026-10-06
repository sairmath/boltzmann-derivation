module

public import Boltzmann.Estimates.Prop1217ActualHalfNoneNumericTally
public import Boltzmann.Estimates.Prop1217HalfNoneOriginalPowers

/-!
# Actual cutting gain together with its original far-link payment

The SAME physical tally and source-derived good/far density pay the full
original Four cost. Original hundredth powers leave rhoThird/C4. The
actual reached initial-link product supplies the far part of the gain,
giving a genuine pointwise product estimate. This does not identify a
weighted far gain with the pure-good inequality (12.11).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- Original source data construct one actual tally whose cutting
factor times the original reached product has the stated epsilon gain. -/
theorem q1217_actual_half_none_joint_factor_gain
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
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
      N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed N.data R empty ordered sel.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let far := q1217ActualFreeFarEffectiveEdges N lowest A closed candidate D
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    ∃ T : free.incidence.proposition1217Tally, T.start = Finset.univ ∧
      T.fourCount ≤ N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
      (lower.rhoThird : ℝ) / 4 ≤
        16 * (T.goodCount (q1217_actual_tally_splittingData nativeD T) : ℝ) +
          2 * far.card ∧
      q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary ≤
        initialLinkFarFactor d D.eps ^ far.card ∧
      cFour⁻¹ * (lower.rhoThird : ℝ) ≤
        proposition1217Gain d (T.goodCount (q1217_actual_tally_splittingData nativeD T)) T.fourCount +
          upsilon d / 16 * (far.card : ℝ) ∧
      Real.rpow D.eps
          (proposition1217Gain d (T.goodCount (q1217_actual_tally_splittingData nativeD T)) T.fourCount) *
        q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary ≤
          Real.rpow D.eps (cFour⁻¹ * (lower.rhoThird : ℝ)) := by
  intro lowest Y A closed free far nativeD
  obtain ⟨T, start, fourBudget, numeric, counts, payment⟩ := q1217_actual_half_none_numeric_tally
    M N member trace chosenLayers budget R empty cap ordered zeroClosed positive zero sel lower absent five six
      reduction L layerCap thin hierarchy candidate regular noTwo full forestUpper D small presentations contact
      reductionOne boundary
  let gain := proposition1217Gain d (T.goodCount (q1217_actual_tally_splittingData nativeD T)) T.fourCount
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
  exact ⟨T, start, fourBudget, numeric, counts, payment, joint, factor⟩

end Boltzmann.HardSphere
