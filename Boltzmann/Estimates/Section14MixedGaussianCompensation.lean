module

public import Boltzmann.Molecule.Section14MixedInputProduct
public import Boltzmann.Kinetic.BolNorm

/-!
# Literal mixed-input compensation for the velocity-tail decomposition

The dyadic source step inserts exp(alpha * original bottom energy).
This is exactly Gaussian reweighting of each original input, with the
same V and whole clock domain. Each input's Bol norm is unchanged when
its exponent is reduced by alpha. This supplies the actual input family
needed to apply the localized bounds to compensated velocity tails.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Kinetic
open scoped ENNReal BigOperators
noncomputable section

private theorem signed_compensation {d : ℕ} (data : MoleculeData)
    (tau : PositiveLayerWidth) (f remainder : PhasePoint d → ℝ)
    (V : Finset data.incidence.Edge) (subset : V ⊆ data.incidence.bottomEndEdges)
    (alpha : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    data.section14SubleadingInputQ tau
      (fun phase => Real.exp (alpha * ‖phase.2‖ ^ 2) * f phase)
      (fun phase => Real.exp (alpha * ‖phase.2‖ ^ 2) * remainder phase) V state =
    Real.exp (alpha * ∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) *
      data.section14SubleadingInputQ tau f remainder V state := by
  rw [data.section14SubleadingInputQ_eq_bottom_product tau _ _ V subset,
    data.section14SubleadingInputQ_eq_bottom_product tau f remainder V subset]
  split_ifs
  · let phase := fun edge : data.incidence.BottomEnd =>
      ((state.1 edge.1).1 + (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)) •
        (state.1 edge.1).2, (state.1 edge.1).2)
    have factors (edge : data.incidence.BottomEnd) :
        (if edge.1 ∈ V then (fun z : PhasePoint d => Real.exp (alpha * ‖z.2‖ ^ 2) * remainder z)
          else (fun z => Real.exp (alpha * ‖z.2‖ ^ 2) * f z)) (phase edge) =
        Real.exp (alpha * ‖(state.1 edge.1).2‖ ^ 2) * (if edge.1 ∈ V then remainder else f) (phase edge) := by
      split_ifs <;> rfl
    have energy : (∑ edge : data.incidence.BottomEnd, ‖(state.1 edge.1).2‖ ^ 2) =
        ∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 :=
      (Finset.sum_subtype (p := data.incidence.IsBottomEnd) (F := inferInstance)
        data.incidence.bottomEndEdges (fun _ => Iff.rfl) (fun edge => ‖(state.1 edge).2‖ ^ 2)).symm
    calc
      _ = ∏ edge : data.incidence.BottomEnd, Real.exp (alpha * ‖(state.1 edge.1).2‖ ^ 2) *
          (if edge.1 ∈ V then remainder else f) (phase edge) := Finset.prod_congr rfl (fun edge _ => factors edge)
      _ = _ := by rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, energy]
  · rw [mul_zero]

/-- The original bottom-energy compensation is exactly the absolute
literal mixed input with each of its original factors reweighted. -/
theorem section14_mixed_absolute_gaussian_compensation {d : ℕ} (data : MoleculeData)
    (tau : PositiveLayerWidth) (f remainder : PhasePoint d → ℝ)
    (V : Finset data.incidence.Edge) (subset : V ⊆ data.incidence.bottomEndEdges)
    (alpha : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    ENNReal.ofReal (Real.exp (alpha * ∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) *
      ENNReal.ofReal |data.section14SubleadingInputQ tau f remainder V state| =
    ENNReal.ofReal |data.section14SubleadingInputQ tau
      (fun phase => Real.exp (alpha * ‖phase.2‖ ^ 2) * f phase)
      (fun phase => Real.exp (alpha * ‖phase.2‖ ^ 2) * remainder phase) V state| := by
  rw [signed_compensation data tau f remainder V subset alpha state, abs_mul,
    abs_of_pos (Real.exp_pos _), ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Gaussian compensation preserves the actual input Bol norm with its
correspondingly reduced exponent, including infinite values. -/
theorem section14_gaussian_compensation_bolNorm {d : ℕ} (beta alpha : ℝ) (f : PhasePoint d → ℝ) :
    bolNormReal (beta - alpha) (fun phase => Real.exp (alpha * ‖phase.2‖ ^ 2) * f phase) =
      bolNormReal beta f := by
  unfold bolNormReal bolNorm
  apply tsum_congr
  intro cell
  unfold bolLocalSup
  apply iSup_congr
  intro phase
  unfold bolIntegrand maxwellianWeight
  dsimp only
  rw [abs_mul, abs_of_pos (Real.exp_pos _), ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  ring

end
end Boltzmann.Molecule
