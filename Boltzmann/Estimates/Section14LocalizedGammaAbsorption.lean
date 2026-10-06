module

public import Boltzmann.Estimates.Section14SubleadingMaxwellian
public import Boltzmann.Estimates.Section14AllVelocityLocalization

/-!
# Gaussian absorption for the constructed all-velocity localization pieces

Theorem 1 consumes these pieces in Section 14.3 Point 3. The same original
energy balance absorbs both the gamma/2 compensation used to keep all
velocity tails and the prescribed gamma cost of Proposition 9.8. Each
piece therefore keeps the four required Gaussian factors on every original
fixed-root fiber. Its epsilon gain remains in the external coefficients.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration
open scoped BigOperators ENNReal
noncomputable section

private theorem bottom_gaussian_product {M : RawIncidence} {d : ℕ}
    (V : Finset M.Edge) (subset : V ⊆ M.bottomEndEdges) (selected other : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (∏ edge : M.BottomEnd, ENNReal.ofReal (Real.exp
      (-(if edge.1 ∈ V then selected else other) * ‖(state.1 edge.1).2‖ ^ 2))) =
    ENNReal.ofReal (Real.exp (-(selected * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2) +
      other * (∑ edge ∈ M.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2)))) := by
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
  apply congrArg (fun x => ENNReal.ofReal (Real.exp x))
  have reindex := Finset.sum_subtype (p := M.IsBottomEnd) (F := inferInstance)
    M.bottomEndEdges (fun _ => Iff.rfl)
    (fun edge => -(if edge ∈ V then selected else other) * ‖(state.1 edge).2‖ ^ 2)
  rw [← reindex]
  have chosen : M.bottomEndEdges.filter (fun edge => edge ∈ V) = V := by
    ext edge
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨subset h, h⟩⟩
  have remaining : M.bottomEndEdges.filter (fun edge => edge ∉ V) = M.bottomEndEdges \ V := by
    ext edge
    simp only [Finset.mem_filter, Finset.mem_sdiff]
  simp_rw [neg_ite, ite_mul]
  rw [Finset.sum_ite, chosen, remaining, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private theorem joint_cost_bounds {L : ℕ} (positiveLayers : 0 < L)
    {beta : ℝ} (betaNonnegative : 0 ≤ beta) :
    (3 / 2 : ℝ) * (beta / (100000 * (L : ℝ))) ≤ beta / (80 * (L : ℝ)) ∧
      (3 / 2 : ℝ) * (beta / (100000 * (L : ℝ))) ≤ beta / 4 := by
  have layerOne : (1 : ℝ) ≤ L := by exact_mod_cast Nat.succ_le_iff.mpr positiveLayers
  have first : beta / (100000 * (L : ℝ)) ≤ beta / (120 * (L : ℝ)) :=
    div_le_div_of_nonneg_left betaNonnegative (by positivity) (by nlinarith)
  have second : beta / (100000 * (L : ℝ)) ≤ beta / 6 :=
    div_le_div_of_nonneg_left betaNonnegative (by norm_num) (by nlinarith)
  have identity : beta / (80 * (L : ℝ)) = (3 / 2 : ℝ) * (beta / (120 * (L : ℝ))) := by ring
  constructor
  · rw [identity]
    exact mul_le_mul_of_nonneg_left first (by norm_num)
  · linarith

/-- Every constructed compensated Gaussian piece absorbs the original
P9.8 exponential while retaining the selected, other, root and remaining
output weights. The Gaussian premise is supplied by the proved actual
all-velocity localization, independently of the fixed root. -/
theorem section14_ae_retained_localized_gamma_absorption
    {M : RawIncidence} {d L : ℕ} (positiveLayers : 0 < L)
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon beta : ℝ} (epsilonPositive : 0 < epsilon) (betaNonnegative : 0 ≤ beta)
    (previous : ℕ) (root : FixedTopEdge M) (fixed : FixedTopPhase d M)
    (V : Finset M.Edge) (subset : V ⊆ M.bottomEndEdges)
    (q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (gaussian : ∀ state, q state ≤ ∏ edge : M.BottomEnd, ENNReal.ofReal (Real.exp
      (-(if edge.1 ∈ V then Boltzmann.layerBeta L beta previous - (beta / (100000 * (L : ℝ))) / 2
        else beta - (beta / (100000 * (L : ℝ))) / 2) * ‖(state.1 edge.1).2‖ ^ 2))) :
    ∀ᵐ state ∂retainedFixedTopKernel schedule path presentations epsilon fixed,
      ENNReal.ofReal (Real.exp ((beta / (100000 * (L : ℝ))) *
        (∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))) *
        (ENNReal.ofReal (Real.exp (Boltzmann.layerBeta L beta (previous + 1) * ‖(fixed root).2‖ ^ 2)) * q state) ≤
      ENNReal.ofReal (Real.exp (-(beta / (40 * L)) * ‖(fixed root).2‖ ^ 2) *
        Real.exp (-(beta / (80 * L)) * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2)) *
        Real.exp (-(beta / 4) * (∑ edge ∈ M.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2)) *
        Real.exp (-(section14IntermediateBeta L beta previous) *
          (∑ edge ∈ M.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2))) := by
  have cost := joint_cost_bounds positiveLayers betaNonnegative
  filter_upwards [section14_ae_retained_subleading_energy positiveLayers schedule path presentations
    epsilonPositive betaNonnegative previous root fixed V subset] with state energy
  have bound := (gaussian state).trans_eq (bottom_gaussian_product V subset _ _ state)
  let selected := ∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2
  let other := ∑ edge ∈ M.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2
  let gamma := beta / (100000 * (L : ℝ))
  have bottom : (∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) = selected + other := by
    have partition := Finset.sum_sdiff subset (f := fun edge => ‖(state.1 edge).2‖ ^ 2)
    dsimp only [selected, other]
    linarith
  have selectedCost := mul_le_mul_of_nonneg_right cost.1
    (show 0 ≤ selected from Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have otherCost := mul_le_mul_of_nonneg_right cost.2
    (show 0 ≤ other from Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have half : beta / (40 * (L : ℝ)) = 2 * (beta / (80 * (L : ℝ))) := by ring
  calc
    _ ≤ ENNReal.ofReal (Real.exp (gamma * ∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) *
        (ENNReal.ofReal (Real.exp (Boltzmann.layerBeta L beta (previous + 1) * ‖(fixed root).2‖ ^ 2)) *
          ENNReal.ofReal (Real.exp (-((Boltzmann.layerBeta L beta previous - gamma / 2) * selected +
            (beta - gamma / 2) * other)))) := mul_le_mul_right (mul_le_mul_right bound _) _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      simp only [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [bottom]
      change _ ≤ _ at energy
      dsimp only [selected, other, gamma] at *
      rw [half] at energy
      nlinarith

end
end Boltzmann.Molecule
