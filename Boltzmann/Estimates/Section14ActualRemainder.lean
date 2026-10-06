module

public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates

/-!
# Section 14: the actual approximation remainder from equation (3.16)

Equation (3.16) calls `data.fAError` the truncation error in the recursive
definition of `f^A`. Equation (6.1) uses a different remainder: `f^A - f`.
The two errors are kept distinct here. The analytic bounds for the signed
`T` sum and the `TError` sum are explicit remaining Section-14 premises.

The actual formula consumer targets the canonical `ctx.proposition61Remainder`
and `CommonProposition61At`. The formula estimates below cover positive layers;
layer-zero initialization and complete Section-14 estimates remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic Boltzmann.Molecule
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-- Choosing the canonical difference is exactly the paper's assertion of
an error with (6.1) and the (6.2) bound, not an additional restriction on
that error. Pointwise (6.1) uniquely determines it. This equivalence does
not identify it with the separate expansion error in (3.16). -/
theorem commonProposition61At_iff_exists_remainder
    (ctx : MainEstimateCommonContext d) (ell : ℕ) :
    CommonProposition61At ctx ell ↔
      ∃ remainder : Boltzmann.PhasePoint d → ℝ,
        (∀ z, ctx.data.fA (ctx.parameters.layerTime ell) z =
          (ctx.solution (ctx.time ell) z).toReal + remainder z) ∧
        bolNormReal (ctx.weight ell) remainder ≤
          ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell) := by
  constructor
  · intro h
    exact ⟨ctx.proposition61Remainder ell, h⟩
  · rintro ⟨remainder, equation, bound⟩
    have unique : remainder = ctx.proposition61Remainder ell := by
      funext z
      dsimp only [MainEstimateCommonContext.proposition61Remainder]
      linarith [equation z]
    rw [unique] at equation bound
    exact ⟨equation, bound⟩

/-- Equation (3.16) gives an exact decomposition of the actual (6.1)
remainder into the signed molecule sum minus the Boltzmann solution, plus
the separate formula error. No Section-14 analytic estimate is assumed. -/
theorem section14_proposition61Remainder_eq_signedSum_sub_solution_add_formulaError
    (ctx : MainEstimateCommonContext d)
    (payload : Proposition325ExactRootFiberEnumerationPayload ctx)
    (ell : PositiveCumulantLayerIndex ctx.parameters.L)
    (h316 : Proposition325ExactRootFiberEquation316 ctx.data
      payload.classes payload.integrals)
    (z : Boltzmann.PhasePoint d) :
    ctx.proposition61Remainder ell.1 z =
      (proposition325ExactTSignedSum payload.integrals ell z -
        (ctx.solution (ctx.time ell.1) z).toReal) +
        ctx.data.fAError (ctx.parameters.layerTime ell.1) z := by
  unfold MainEstimateCommonContext.proposition61Remainder
  rw [(h316.2 ell z).1]
  ring

/-- The pointwise `TError` majorant of (3.16) controls the signed `Bol` norm
of that very formula error. This consumes (3.16)'s real pointwise bound and
does not assume any bound on the target remainder from (6.1). The future
Section-14.3 caller must estimate the concrete majorant on the right. -/
theorem section14FormulaError_bolNorm_le_majorant
    (ctx : MainEstimateCommonContext d)
    (payload : Proposition325ExactRootFiberEnumerationPayload ctx)
    (ell : PositiveCumulantLayerIndex ctx.parameters.L)
    (h316 : Proposition325ExactRootFiberEquation316 ctx.data
      payload.classes payload.integrals)
    (beta : ℝ) :
    bolNormReal beta
        (ctx.data.fAError (ctx.parameters.layerTime ell.1)) ≤
      bolNormReal beta (fun z : Boltzmann.PhasePoint d =>
        Real.rpow |Real.log ctx.parameters.epsilon| ctx.parameters.Cstar *
          proposition325ExactTErrorAbsoluteSum payload.integrals ell z) := by
  apply bolNormReal_mono
  intro z
  have hpoint := (h316.2 ell z).2
  have hnonneg :
      0 ≤ Real.rpow |Real.log ctx.parameters.epsilon| ctx.parameters.Cstar *
        proposition325ExactTErrorAbsoluteSum payload.integrals ell z :=
    (abs_nonneg _).trans hpoint
  simpa only [abs_of_nonneg hnonneg] using hpoint

/-- The signed triangle inequality for the actual two terms in the
(3.16)-to-(6.1) bridge. The local cell supremum and lattice sum are those of
(1.15); this private helper is used by the quantitative bridge below. -/
private theorem section14_bolNormReal_add_le
    (beta : ℝ) (f g : Boltzmann.PhasePoint d → ℝ) :
    bolNormReal beta (fun z => f z + g z) ≤
      bolNormReal beta f + bolNormReal beta g := by
  have hcell (k : Fin d → ℤ) :
      bolLocalSup beta (fun z => ENNReal.ofReal |f z + g z|) k ≤
        bolLocalSup beta (fun z => ENNReal.ofReal |f z|) k +
          bolLocalSup beta (fun z => ENNReal.ofReal |g z|) k := by
    apply iSup_le
    intro z
    calc
      bolIntegrand beta (fun w => ENNReal.ofReal |f w + g w|) z.1 ≤
          maxwellianWeight beta z.1 *
            (ENNReal.ofReal |f z.1| + ENNReal.ofReal |g z.1|) := by
          unfold bolIntegrand
          apply mul_le_mul' le_rfl
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      _ = bolIntegrand beta (fun w => ENNReal.ofReal |f w|) z.1 +
            bolIntegrand beta (fun w => ENNReal.ofReal |g w|) z.1 := by
          simp only [bolIntegrand, mul_add]
      _ ≤ _ := add_le_add
          (le_iSup (fun w : {w : Boltzmann.PhasePoint d //
            ‖w.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} =>
              bolIntegrand beta (fun q => ENNReal.ofReal |f q|) w.1) z)
          (le_iSup (fun w : {w : Boltzmann.PhasePoint d //
            ‖w.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} =>
              bolIntegrand beta (fun q => ENNReal.ofReal |g q|) w.1) z)
  unfold bolNormReal bolNorm
  calc
    (∑' k : Fin d → ℤ,
        bolLocalSup beta (fun z => ENNReal.ofReal |f z + g z|) k) ≤
        ∑' k : Fin d → ℤ,
          (bolLocalSup beta (fun z => ENNReal.ofReal |f z|) k +
            bolLocalSup beta (fun z => ENNReal.ofReal |g z|) k) :=
      ENNReal.tsum_le_tsum hcell
    _ = (∑' k : Fin d → ℤ,
          bolLocalSup beta (fun z => ENNReal.ofReal |f z|) k) +
        ∑' k : Fin d → ℤ,
          bolLocalSup beta (fun z => ENNReal.ofReal |g z|) k :=
      ENNReal.tsum_add

/-- The actual positive-layer (6.1) remainder has this `A+B` bound from
the recursive (3.16) identity. `A` must bound the concrete signed `T` sum
minus the Boltzmann solution (leading comparison plus subleading `T` terms);
`B` must bound the concrete `TError` majorant. Neither is the target P6.1
bound, and both remain to be proved by Sections 14.1--14.3. -/
theorem section14_proposition61Remainder_bolNorm_le_of_formula316
    (ctx : MainEstimateCommonContext d)
    (payload : Proposition325ExactRootFiberEnumerationPayload ctx)
    (ell : PositiveCumulantLayerIndex ctx.parameters.L)
    (h316 : Proposition325ExactRootFiberEquation316 ctx.data
      payload.classes payload.integrals)
    (A B : ℝ≥0∞)
    (hT : bolNormReal (ctx.weight ell.1) (fun z : Boltzmann.PhasePoint d =>
      proposition325ExactTSignedSum payload.integrals ell z -
        (ctx.solution (ctx.time ell.1) z).toReal) ≤ A)
    (hTError : bolNormReal (ctx.weight ell.1)
      (fun z : Boltzmann.PhasePoint d =>
        Real.rpow |Real.log ctx.parameters.epsilon| ctx.parameters.Cstar *
          proposition325ExactTErrorAbsoluteSum payload.integrals ell z) ≤ B) :
    bolNormReal (ctx.weight ell.1)
      (ctx.proposition61Remainder ell.1) ≤ A + B := by
  have hfun : ctx.proposition61Remainder ell.1 =
      (fun z : Boltzmann.PhasePoint d =>
        (proposition325ExactTSignedSum payload.integrals ell z -
          (ctx.solution (ctx.time ell.1) z).toReal) +
          ctx.data.fAError (ctx.parameters.layerTime ell.1) z) := by
    funext z
    exact section14_proposition61Remainder_eq_signedSum_sub_solution_add_formulaError
      ctx payload ell h316 z
  rw [hfun]
  calc
    _ ≤
        bolNormReal (ctx.weight ell.1) (fun z : Boltzmann.PhasePoint d =>
          proposition325ExactTSignedSum payload.integrals ell z -
            (ctx.solution (ctx.time ell.1) z).toReal) +
          bolNormReal (ctx.weight ell.1)
            (ctx.data.fAError (ctx.parameters.layerTime ell.1)) :=
      section14_bolNormReal_add_le _ _ _
    _ ≤ A + B := add_le_add hT
      ((section14FormulaError_bolNorm_le_majorant
        ctx payload ell h316 _).trans hTError)

/-- Correct positive-layer P6.1, conditional only on the actual Section-14
`T` and `TError` estimates and their numerical budget. Equation (6.1) is
definitionally true for the actual remainder; (6.2) is produced from (3.16).
The future all-layer caller must supply the zero-layer initialization and
inductively prove the two displayed molecular estimates at each layer. -/
theorem section14_commonProposition61At_of_formula316
    (ctx : MainEstimateCommonContext d)
    (payload : Proposition325ExactRootFiberEnumerationPayload ctx)
    (ell : PositiveCumulantLayerIndex ctx.parameters.L)
    (h316 : Proposition325ExactRootFiberEquation316 ctx.data
      payload.classes payload.integrals)
    (A B : ℝ≥0∞)
    (hT : bolNormReal (ctx.weight ell.1) (fun z : Boltzmann.PhasePoint d =>
      proposition325ExactTSignedSum payload.integrals ell z -
        (ctx.solution (ctx.time ell.1) z).toReal) ≤ A)
    (hTError : bolNormReal (ctx.weight ell.1)
      (fun z : Boltzmann.PhasePoint d =>
        Real.rpow |Real.log ctx.parameters.epsilon| ctx.parameters.Cstar *
          proposition325ExactTErrorAbsoluteSum payload.integrals ell z) ≤ B)
    (hbudget : A + B ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell.1)) :
    CommonProposition61At ctx ell.1 := by
  refine ⟨?_, (section14_proposition61Remainder_bolNorm_le_of_formula316
    ctx payload ell h316 A B hT hTError).trans hbudget⟩
  intro z
  unfold MainEstimateCommonContext.proposition61Remainder
  ring

end

end Boltzmann.Estimates
