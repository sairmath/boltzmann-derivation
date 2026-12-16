module

public import Boltzmann.Estimates.OutgoingOriginalCLogGain
public import Boltzmann.Estimates.OutgoingOriginalCDistinctLayerLogGain

/-!
# Finite bounded original C-source gain under either paper hypothesis

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, with the fixed-constant convention on page 14.
The source is the ORIGINAL retained-fixed-bottom kernel for the explicit
F.top(slot)=G.bottom0 geometry, F of kind C and either literal slot.

The original layer inequality OR the literal original nonzero-Q support
alternative (9.22) is retained. Both proved source gains are used at the
larger distinct-layer threshold Ktotal=K_C+short. Its extra short
coefficient is nonnegative, so the alternative threshold follows
monotonically; no case-dependent smallness assumption is introduced.

For a positive finite real B, Q/B is measurable with the SAME nonzero
support. The unit theorem gives actual ORIGINAL integrability, and
Bochner scaling transports both integrability and the signed estimate
back to Q, preserving the original epsilon factor. B=0 is handled by
pointwise zero without division. The threshold precedes B, Q, the fixed
tuple and real Cstar and does not depend on any of them.

The honest exponent is (d+1)*max 0 Cstar+3, retaining the double logarithm
in the C high coefficient. B is a pointwise bound, not an ambient
essential norm. There is no new endpoint-speed, source-law, contact or L1
premise. Arbitrary G kind, signed original clocks and native measures
remain; other orientations, physical Delta and full P9.3 remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOriginalCBoundedEitherGain

open Classical MeasureTheory
open RetainedFixedBottomDisintegration OutgoingTwoAtomBottomCarriers
open OutgoingOriginalCLogGain OutgoingOriginalCDistinctLayerLogGain
open scoped ENNReal

noncomputable section

/-- Either literal paper hypothesis gives original Q integrability and the
finite-B normalized C gain, for both outgoing slots, at one threshold
independent of B, the original fixed tuple, Q and real Cstar. -/
theorem integrable_and_abs_normalizedIntegral_le_bounded_either_case_C_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot slot = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hC : data.incidence.atomKind F = .C)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (hsmall :
      let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
      let kappa : ℝ := 2 * max 1 T
      let q : ℝ := 1 + 1 / Real.log 2
      let sigma : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ
      let D₀ : ℝ := (d : ℝ) * 2 * (2 : ℝ) ^ (d - 1)
      let K_C : ℝ :=
        (2 : ℝ) ^ (d + 1) *
          (D₀ * (tau.1 : ℝ) + 2 * kappa * sigma.toReal +
            32 * D₀ * kappa * q ^ 2 + 8 * D₀ * (tau.1 : ℝ) * q) +
        D₀ * (tau.1 : ℝ) * (2 : ℝ) ^ (d + 1) * (1 + 16 * q) +
        (3 + T) * (tau.1 : ℝ) * sigma.toReal * (2 : ℝ) ^ d +
        4 * (tau.1 : ℝ) * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
      let Ktotal : ℝ := K_C +
        (HardSphere.collisionSphereMeasure d Set.univ).toReal * (2 : ℝ) ^ (d + 1)
      epsilon ≤ Real.exp (-(max 1 Ktotal)))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (originalFixed : FixedBottomPhase d data.incidence) (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (paperCases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
      ∀ originalState, Q originalState ≠ 0 →
        (epsilon ^ (1 - upsilon) ≤
          max ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
              (originalState.1 ((presentations G).bottomEdgeAtSlot 1)).1‖
            ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
              (originalState.1 ((presentations G).bottomEdgeAtSlot 1)).2‖ ∨
          epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G|)) :
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon originalFixed) ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
          ∫ originalState, Q originalState
            ∂retainedFixedBottomKernel schedule presentations epsilon originalFixed| ≤
        B * epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3) := by
  let source := retainedFixedBottomKernel schedule presentations epsilon originalFixed
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let logPower := |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)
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
        (∀ edge : data.incidence.Edge,
          ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
          state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau :=
      support state (originalNonzero state nonzero)
    have unitGain : Integrable unitTest source ∧
        |factor * ∫ state, unitTest state ∂source| ≤ epsilon ^ upsilon * logPower := by
      rcases paperCases with differentLayers | separated
      · exact integrable_and_abs_normalizedIntegral_le_distinct_layers_C_log
          data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
          firstBond secondBond fixed_shape noEmpty schedule hC differentLayers hd2 he tau
          hsmall upsilon hupsilon originalFixed Cstar unitTest measurableUnit unitBound unitSupport
      · refine integrable_and_abs_normalizedIntegral_le_original_alternative_C_log
          data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
          firstBond secondBond fixed_shape noEmpty schedule hC hd2 he tau ?_
          upsilon hupsilon originalFixed Cstar unitTest measurableUnit unitBound
          (fun state nonzero => ⟨(unitSupport state nonzero).1,
            (unitSupport state nonzero).2, separated state (originalNonzero state nonzero)⟩)
        dsimp only at hsmall ⊢
        apply hsmall.trans
        apply Real.exp_le_exp.mpr
        apply neg_le_neg
        apply max_le_max le_rfl
        exact le_add_of_nonneg_right (by positivity)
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

end Boltzmann.Molecule.OutgoingOriginalCBoundedEitherGain
