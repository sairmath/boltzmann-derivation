module

public import Boltzmann.Estimates.Section14LocalizedGammaAbsorption
public import Boltzmann.Molecule.Section14RootSegmentOriginalInput

/-!
# Bounded real tests for the actual Section 14 native cases

The existing terminal estimates take real measurable tests with a
pointwise amplitude bound. The compensated original Gaussian weights
remain nonnegative throughout the actual layer range. Therefore the
constructed ENNReal case tests are at most one, and taking toReal keeps
their exact values, nonzero supports and native integrals. No raw-volume
essential norm is substituted for a pointwise bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal
noncomputable section

private theorem compensated_weights_nonnegative {L previous : ℕ} (layers : 0 < L)
    (inRange : previous ≤ L) {beta : ℝ} (nonnegative : 0 ≤ beta) :
    0 ≤ Boltzmann.layerBeta L beta previous - (beta / (100000 * (L : ℝ))) / 2 ∧
      0 ≤ beta - (beta / (100000 * (L : ℝ))) / 2 := by
  have one : (1 : ℝ) ≤ L := by exact_mod_cast Nat.succ_le_iff.mpr layers
  have cost : beta / (100000 * (L : ℝ)) ≤ beta / 10 :=
    div_le_div_of_nonneg_left nonnegative (by norm_num) (by nlinarith)
  have weight := Boltzmann.layerBeta_anti (L := L) inRange nonnegative
  rw [Boltzmann.layerBeta_last] at weight
  constructor <;> linarith

/-- The actual compensated Gaussian majorant gives real case tests with
amplitude one. Pointwise equality of ofReal and exact support equality
make them usable in the existing native local bounds and good counts. -/
theorem native_case_real_tests {M : RawIncidence} {d L previous : ℕ}
    (root : FixedTopEdge M) (layers : 0 < L) (inRange : previous ≤ L)
    {beta : ℝ} (nonnegative : 0 ≤ beta) (V : Finset M.Edge)
    {J : Type} (qCase : J → Definition73AllEdgeRealAssociatedVariables d (incidence root) → ℝ≥0∞)
    (measurableCase : ∀ branch, Measurable (qCase branch))
    (gaussian : ∀ branch state, qCase branch state ≤
      ∏ edge : M.BottomEnd, ENNReal.ofReal (Real.exp
        (-(if edge.1 ∈ V then Boltzmann.layerBeta L beta previous - (beta / (100000 * (L : ℝ))) / 2
          else beta - (beta / (100000 * (L : ℝ))) / 2) *
            ‖((stateRecover root state).1 edge.1).2‖ ^ 2))) :
    ∃ test : J → Definition73AllEdgeRealAssociatedVariables d (incidence root) → ℝ,
      (∀ branch, Measurable (test branch)) ∧
      (∀ branch state, 0 ≤ test branch state ∧ |test branch state| ≤ 1) ∧
      (∀ branch state, ENNReal.ofReal (test branch state) = qCase branch state) ∧
      (∀ branch, Function.support (test branch) = Function.support (qCase branch)) ∧
      ∀ (branch : J) (mu : Measure (Definition73AllEdgeRealAssociatedVariables d (incidence root))),
        (∫⁻ state, ENNReal.ofReal |test branch state| ∂mu) = ∫⁻ state, qCase branch state ∂mu := by
  have weights := compensated_weights_nonnegative layers inRange nonnegative
  have bounded (branch state) : qCase branch state ≤ 1 := by
    apply (gaussian branch state).trans
    apply Finset.prod_le_one₀
    · intro edge _
      exact zero_le
    · intro edge _
      apply ENNReal.ofReal_le_one.mpr
      apply Real.exp_le_one_iff.mpr
      have weight : 0 ≤ if edge.1 ∈ V then
          Boltzmann.layerBeta L beta previous - (beta / (100000 * (L : ℝ))) / 2
          else beta - (beta / (100000 * (L : ℝ))) / 2 := by
        split_ifs
        · exact weights.1
        · exact weights.2
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr weight) (sq_nonneg _)
  have finite (branch state) : qCase branch state ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (bounded branch state)
  let test := fun branch state => (qCase branch state).toReal
  have same (branch state) : ENNReal.ofReal (test branch state) = qCase branch state :=
    ENNReal.ofReal_toReal (finite branch state)
  refine ⟨test, (fun branch => (measurableCase branch).ennreal_toReal), ?_, same, ?_, ?_⟩
  · intro branch state
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using bounded branch state)
  · intro branch
    ext state
    change test branch state ≠ 0 ↔ qCase branch state ≠ 0
    constructor
    · intro nonzero zero
      exact nonzero (by simp only [test, zero, ENNReal.toReal_zero])
    · intro nonzero zero
      exact nonzero ((same branch state).symm.trans (by rw [zero, ENNReal.ofReal_zero]))
  · intro branch mu
    apply lintegral_congr
    intro state
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact same branch state

end
end Boltzmann.Molecule.Section14RootSegment
