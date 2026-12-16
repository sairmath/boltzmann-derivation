module

public import Boltzmann.Estimates.OriginalTwoTopOUniformLogGain

/-!
# Finite bounded original two-top O uniform logarithmic gain

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79 and the fixed-constant convention on printed page 14.

The original retained-top source, fixed F.top0/G.top1 phases, signed clocks
and literal epsilon factor remain unchanged. F is O and G may have either
kind. For positive finite B the unit theorem applies to Q/B with the SAME
nonzero support and either original paper hypothesis. Constant scaling
then derives actual Q integrability and the normalized signed estimate.
When B=0, the pointwise bound forces Q=0 and no division is used.

The threshold is exactly the unit theorem's, before upsilon, the fixed
tuple, arbitrary real Cstar, Q and B. The exponent remains
(d+1)*max(0,Cstar)+2 and the paper's strict upsilon range is retained.
This uses a pointwise bound, not an ambient essential-norm restriction.
No supplied L1, endpoint-speed, contact or source-law premise, fixed-flag
retagging, physical Delta identification or full Proposition 9.3 closure
is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopOScaledUniformLogGain

open Classical MeasureTheory
open RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-- Finite pointwise test scaling preserves the original O two-top source,
the uniform threshold and the derived raw-source integrability. -/
theorem integrable_and_abs_normalizedIntegral_le_scaled_original_cases_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind F = .O) (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (hsmall :
      let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
      let kappa : ℝ := 2 * max 1 T
      let sigma : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ
      let q : ℝ := 1 + 1 / Real.log 2
      let Kbox : ℝ := sigma.toReal *
        ((2 : ℝ) ^ (d + 1) * (2 * kappa + 16 * kappa * q + 4 * (tau.1 : ℝ)) +
          4 * (tau.1 : ℝ) * (16 : ℝ) ^ (d - 1) +
          (tau.1 : ℝ) * (3 + T) * (2 * (3 + T)) ^ d)
      let Ktransverse : ℝ :=
        4 * (tau.1 : ℝ) * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
      let KshortBox : ℝ := sigma.toReal * (2 : ℝ) ^ (d + 1)
      epsilon ≤ Real.exp (-(max 1 (Kbox + Ktransverse + KshortBox))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (fixed : FixedTopPhase d data.incidence) (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (cases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
      (∀ state, Q state ≠ 0 →
        (epsilon ^ (1 - upsilon) ≤
            max ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
                (state.1 ((presentations G).topEdgeAtSlot 1)).1‖
              ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2 -
                (state.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
          epsilon ^ upsilon ≤ |state.2 F - state.2 G|))) :
    Integrable Q (retainedFixedTopKernel schedule
      wellFormed.linePathWellFormed presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule
          wellFormed.linePathWellFormed presentations epsilon fixed| ≤
        B * epsilon ^ upsilon * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2) := by
  let source := retainedFixedTopKernel schedule
    wellFormed.linePathWellFormed presentations epsilon fixed
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let logPower := |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)
  change Integrable Q source ∧
    |factor * ∫ state, Q state ∂source| ≤ B * epsilon ^ upsilon * logPower
  by_cases zeroBound : B = 0
  · have zeroTest : Q = fun _ => 0 := by
      funext state
      have absolute : |Q state| ≤ 0 := by simpa only [zeroBound] using bound state
      exact abs_eq_zero.mp (le_antisymm absolute (abs_nonneg _))
    refine ⟨?_, ?_⟩
    · rw [zeroTest]
      exact integrable_zero _ ℝ source
    · simp only [zeroTest, integral_zero, mul_zero, abs_zero, zeroBound, zero_mul, le_refl]
  · have positiveBound : 0 < B := lt_of_le_of_ne hB (Ne.symm zeroBound)
    let unitTest := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      Q state / B
    have measurableUnit : Measurable unitTest := hQ.div_const B
    have unitBound : ∀ state, |unitTest state| ≤ 1 := by
      intro state
      change |Q state / B| ≤ 1
      rw [abs_div, abs_of_pos positiveBound]
      exact (div_le_one positiveBound).mpr (bound state)
    have originalNonzero (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
        (nonzero : unitTest state ≠ 0) : Q state ≠ 0 := by
      intro zero
      exact nonzero (by simp only [unitTest, zero, zero_div])
    have unitSupport (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
        (nonzero : unitTest state ≠ 0) :
        (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
          state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau :=
      support state (originalNonzero state nonzero)
    have unitGain : Integrable unitTest source ∧
        |factor * ∫ state, unitTest state ∂source| ≤ epsilon ^ upsilon * logPower := by
      refine OriginalTwoTopOUniformLogGain.integrable_and_abs_normalizedIntegral_le_original_cases_log
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule hO hd he tau hsmall
        upsilon hupsilon fixed Cstar unitTest measurableUnit unitBound unitSupport ?_
      rcases cases with differentLayers | separated
      · exact Or.inl differentLayers
      · exact Or.inr (fun state nonzero => separated state (originalNonzero state nonzero))
    have testScaling : Q = fun state => unitTest state * B := by
      funext state
      exact (div_mul_cancel₀ (Q state) zeroBound).symm
    have integralScaling : (∫ state, Q state ∂source) =
        (∫ state, unitTest state ∂source) * B := by
      rw [testScaling]
      exact integral_mul_const B unitTest
    refine ⟨?_, ?_⟩
    · rw [testScaling]
      exact unitGain.1.mul_const B
    · calc
        |factor * ∫ state, Q state ∂source| =
            B * |factor * ∫ state, unitTest state ∂source| := by
          rw [integralScaling]
          have product : factor * ((∫ state, unitTest state ∂source) * B) =
              B * (factor * ∫ state, unitTest state ∂source) := by ring
          rw [product, abs_mul, abs_of_nonneg hB]
        _ ≤ B * (epsilon ^ upsilon * logPower) :=
          mul_le_mul_of_nonneg_left unitGain.2 hB
        _ = B * epsilon ^ upsilon * logPower := (mul_assoc _ _ _).symm

end

end Boltzmann.Molecule.OriginalTwoTopOScaledUniformLogGain
