module

public import Boltzmann.Estimates.IncomingOMixedUniformLogGain

/-!
# Finite bounded original incoming mixed uniform logarithmic gain



Locked arXiv:2408.07818v3, P9.3(1), complete printed78--79 and
the fixed-constant convention on printed14. The source is the literal
native free-phase volume.bind of the actual backward kernel at the
original top chart, fixedF.top0/G.bottom1, F=C/G=O, both bond slots.
It is not a retained-TOP kernel or an assumed physical conditional fiber.

For positive finite real B, apply the original mixed unit theorem to Q/B
with its original support, clocks, all-edge speeds and either paper case.
Constant scaling proves actual native-source L1 for the SAME real Q and
its signed coefficient-one B*epsilon^upsilon logarithmic estimate.
At B=0 the pointwise bound forces Q=0, without division. The threshold
is unchanged and precedes upsilon, the fixed tuple, arbitrary real Cstar,
Q and B. No endpoint-speed, L1, source-law, contact or ambient-AE input
is added. No physicalDelta or complete P9.3/Section6 claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedScaledUniformLogGain

open Classical MeasureTheory
open IncomingOMixedTopChart IncomingOMixedFixedPairVolume RegularJointBackwardAssembly
open scoped ENNReal

noncomputable section

/-- The original mixed native unit estimate extends to every finite real
pointwise bound B at the SAME threshold and with genuine raw-source L1. -/
theorem integrable_and_abs_normalizedIntegral_le_scaled_original_cases_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot slot = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hC : data.incidence.atomKind F = .C) (hO : data.incidence.atomKind G = .O)
    (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon)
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
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (cases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
      (∀ state, Q state ≠ 0 →
        (epsilon ^ (1 - upsilon) ≤
            max ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
                (state.1 ((presentations G).bottomEdgeAtSlot 1)).1‖
              ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2 -
                (state.1 ((presentations G).bottomEdgeAtSlot 1)).2‖ ∨
          epsilon ^ upsilon ≤ |state.2 F - state.2 G|))) :
    let topChart := originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d
    let fixedPair := (fixedPairChart data wellFormed F G presentations fixed_shape d) fixed
    let source := (volume : Measure (PhasePoint d)).bind (fun free : PhasePoint d =>
      backwardRegularStateKernel schedule wellFormed.linePathWellFormed presentations epsilon
        (topChart.symm (fixedPair.1, (free, fixedPair.2))))
    Integrable Q source ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ state, Q state ∂source| ≤
        B * epsilon ^ upsilon * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3) := by
  let topChart := originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let fixedPair := (fixedPairChart data wellFormed F G presentations fixed_shape d) fixed
  let source := (volume : Measure (PhasePoint d)).bind (fun free : PhasePoint d =>
    backwardRegularStateKernel schedule wellFormed.linePathWellFormed presentations epsilon
      (topChart.symm (fixedPair.1, (free, fixedPair.2))))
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
        (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
          state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau :=
      support state (originalNonzero state nonzero)
    have unitGain : Integrable unitTest source ∧
        |factor * ∫ state, unitTest state ∂source| ≤ epsilon ^ upsilon * logPower := by
      refine IncomingOMixedUniformLogGain.integrable_and_abs_normalizedIntegral_le_original_cases_log
        data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule hC hO hd he tau hsmall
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

end Boltzmann.Molecule.IncomingOMixedScaledUniformLogGain
