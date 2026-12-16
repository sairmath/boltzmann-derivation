module

public import Boltzmann.Estimates.Prop1217Remark102NoneWholeGain

/-!
# Proposition 12.17 none branch with the original constant powers

Discharge the outer root-scale inequality from the original C8-to-C12
hundredth-power hierarchy. One complete actual whole tally then has its
source-paid Four cost, genuine generated history, physical good pairs,
and actual Remark 10.2 good count yielding the unchanged original rho/C11.
This is only the no-lower-layer combinatorial branch, not all Chapter 12.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open scoped BigOperators

private theorem root_scale_original_powers (K : LayerSelectionConstants) (L gamma : ℕ)
    (cEight : ℝ) (eightOrder : K.cFive ≤ cEight)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (gamma + 1) * K.cFive ^ (L * (gamma + 2)) ≤ cEight)
    (twelve : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100) :
    K.cTwelve⁻¹ * (4 * K.cSeven ^ L * K.cSix ^ (gamma + 1)) ≤ K.cFive⁻¹ := by
  have fivePositive : 0 < K.cFive := zero_lt_one.trans_le K.one_le_cFive
  have eightPositive : 0 < cEight := fivePositive.trans_le eightOrder
  have eightOne : 1 ≤ cEight := K.one_le_cFive.trans eightOrder
  have nineOne : 1 ≤ cEight ^ 100 := one_le_pow₀ eightOne
  have tenOne : 1 ≤ (cEight ^ 100) ^ 100 := one_le_pow₀ nineOne
  have elevenOne : 1 ≤ ((cEight ^ 100) ^ 100) ^ 100 := one_le_pow₀ tenOne
  have square : cEight ^ 2 ≤ cEight ^ 100 := pow_le_pow_right₀ eightOne (by norm_num)
  have next : cEight ^ 100 ≤ (cEight ^ 100) ^ 100 := le_self_pow₀ nineOne (by norm_num)
  have after : (cEight ^ 100) ^ 100 ≤ ((cEight ^ 100) ^ 100) ^ 100 := le_self_pow₀ tenOne (by norm_num)
  have last : ((cEight ^ 100) ^ 100) ^ 100 ≤ (((cEight ^ 100) ^ 100) ^ 100) ^ 100 :=
    le_self_pow₀ elevenOne (by norm_num)
  have product : K.cFive * cEight ≤ K.cTwelve := by
    rw [twelve]
    have weighted := mul_le_mul_of_nonneg_right eightOrder eightPositive.le
    nlinarith [square.trans (next.trans (after.trans last))]
  have baseNonnegative : 0 ≤ 4 * K.cSeven ^ L * K.cSix ^ (gamma + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans K.one_le_cSeven) _))
      (pow_nonneg (zero_le_one.trans K.one_le_cSix) _)
  have baseBound : 4 * K.cSeven ^ L * K.cSix ^ (gamma + 1) ≤ cEight :=
    (le_mul_of_one_le_right baseNonnegative (one_le_pow₀ K.one_le_cFive)).trans scale
  have inverse := inv_anti₀ (mul_pos fivePositive eightPositive) product
  calc
    _ ≤ K.cTwelve⁻¹ * cEight := mul_le_mul_of_nonneg_left baseBound
      (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cTwelve)
    _ ≤ (K.cFive * cEight)⁻¹ * cEight := mul_le_mul_of_nonneg_right inverse eightPositive.le
    _ = K.cFive⁻¹ := by field_simp

/-- Source-level combinatorial none branch, using only the original
constant powers and source laws. The whole tally supplies its own real
history; every replacement candidate uses that SAME completed tally. -/
theorem q1217_actual_half_none_original_combinatorial_core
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
      (R.atomsAtThin sel.zetaU))
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (reductionOne : ∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
        N.data.incidence.PieceIsThirtyThreeA H B → N.data.incidence.IsGoodPiece H B D)
    (cTwo cThree cFour cEight : ℝ) (threePower : cThree = cTwo ^ 100)
    (fourPower : cFour = cThree ^ 100) (fivePower : K.cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (eightOrder : K.cFive ≤ cEight)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.fortyFourCount = 0 ∧
      (T.fourCount : ℝ) ≤ 6 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
      let actual := q1217_actual_tally_splittingData D T
      actual.eps = D.eps ∧ actual.x = D.x ∧ actual.v = D.v ∧ actual.t = D.t ∧
        actual.initialLink = D.initialLink ∧ actual.layer = D.layer ∧
        (∀ A B, actual.precedesCut A B ↔ N.data.incidence.CutPrecedes
          (q1217StepsCutTree N.data.incidence T.steps) A B) ∧
        (∀ sa ∈ T.steps, ∀ p, actual.freeEndOrBondIn sa.2 p ↔
          N.data.incidence.portAtom p ∈ sa.2 ∧
            (N.data.incidence.piecePortForm sa.1 sa.2 p = .bond ∨
              N.data.incidence.piecePortForm sa.1 sa.2 p = .nonemptyEnd .free)) ∧
        ∀ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)),
          let links := q1217Remark102Links N.data.incidence
            (initialLinkReplacementBottomPairs N lowest candidate)
          let good := q1217Remark102GoodCount D T links
          (∀ sa ∈ T.steps, N.data.incidence.PieceIsThirtyThree sa.1 sa.2 →
            N.data.incidence.IsGoodPiece sa.1 sa.2 actual) ∧
          (lower.rhoThird : ℝ) / 64 ≤ (good : ℝ) ∧
          cFour⁻¹ * (lower.rhoThird : ℝ) ≤ proposition1217Gain d good T.fourCount ∧
          (((cEight ^ 100) ^ 100) ^ 100)⁻¹ * (M.definition71Rho : ℝ) ≤
            proposition1217Gain d good T.fourCount := by
  intro lowest
  have rootScale := root_scale_original_powers K L parameters.recollisionCap cEight eightOrder scale twelvePower
  obtain ⟨_bandT, _P, _Q, T, _bandStart, _bandNoB, _bandNo44, _pStart, _pEnd, _pSteps,
    _qStart, start, _steps, no44, fourCost, gains⟩ :=
    q1217_actual_half_none_remark102_whole_gain M N member trace chosenLayers budget R empty cap ordered
      zeroClosed positive zero sel lower absent five six reduction L layerCap thin hierarchy rootScale
      regular noTwo full forestUpper
  obtain ⟨eps, positions, velocities, times, originalLinks, layers⟩ := q1217_actual_tally_physical_readers D T
  refine ⟨T, start, no44, fourCost, eps, positions, velocities, times, originalLinks, layers,
    q1217_actual_tally_order_reader D T, q1217_actual_tally_port_history D T, ?_⟩
  intro candidate
  obtain ⟨pairs, _preserved, count, gain, originalGain⟩ := gains candidate d D reductionOne
    cTwo cThree cFour threePower fourPower fivePower large cEight eightOrder scale
  exact ⟨pairs, count, gain, originalGain⟩

end Boltzmann.HardSphere
