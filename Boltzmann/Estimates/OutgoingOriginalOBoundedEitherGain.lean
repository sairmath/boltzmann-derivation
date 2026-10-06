module

public import Boltzmann.Estimates.OutgoingOriginalOLogGain
public import Boltzmann.Estimates.OutgoingOriginalODistinctLayerLogGain

/-!
# Finite bounded original O tests under either paper support alternative

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, with the fixed-threshold convention on page 14.
The literal outgoing bond is F.top1=G.bottom0 with F of kind O, and the
original fixed bottom ends are F.bottom0 and G.bottom1.

The two original-source logarithmic gains share the larger distinct-layer
threshold. The extra short-window coefficient is nonnegative, so this
threshold also implies the one for the literal (9.22) support alternative.
The alternatives are exactly different ORIGINAL layers OR the pointwise
original (9.22); original speed/domain support is retained in both cases.

For a finite positive real B, the SAME original test Q/B has unit bound
and the same nonzero support. Original Q L1 follows by scalar multiplication
on the unchanged retained-bottom source, and its signed integral scales by
B. For B=0, Q is pointwise zero and no division is used. The threshold is
independent of B, fixed phases, Q and the arbitrary real support exponent.

No nested source is substituted for the original source. The original
epsilon factor is untouched, and there is no extra source-identity, L1,
endpoint-speed or ambient essential-norm premise. Other orientations,
physical Delta and complete Proposition 9.3 remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOriginalOBoundedEitherGain

open Classical MeasureTheory
open RetainedFixedBottomDisintegration

noncomputable section

/-- The two literal paper alternatives yield genuine original Q L1 and
a finite pointwise-B logarithmic bound, with one common threshold fixed
before B, the original tuple, Q and its real support exponent. -/
theorem integrable_and_abs_normalizedIntegral_le_original_bounded_either_O_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind F = .O)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (hsmall :
      let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
      let kappa : ℝ := 2 * max 1 T
      let q : ℝ := 1 + 1 / Real.log 2
      let Kbox : ℝ := (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        ((2 : ℝ) ^ (d + 1) * (2 * kappa + 16 * kappa * q + 4 * (tau.1 : ℝ)) +
          4 * (tau.1 : ℝ) * (16 : ℝ) ^ (d - 1) +
          (tau.1 : ℝ) * (3 + T) * (2 * (3 + T)) ^ d)
      let Ktotal : ℝ := Kbox +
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
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2) := by
  let source := retainedFixedBottomKernel schedule presentations epsilon originalFixed
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let logPower := |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)
  change Integrable Q source ∧
    |factor * ∫ originalState, Q originalState ∂source| ≤ B * epsilon ^ upsilon * logPower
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
    have gain : Integrable unitTest source ∧
        |factor * ∫ originalState, unitTest originalState ∂source| ≤
          epsilon ^ upsilon * logPower := by
      rcases paperCases with differentLayers | separated
      · exact OutgoingOriginalODistinctLayerLogGain.integrable_and_abs_normalizedIntegral_le_distinct_layers_O_log
          data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
          firstBond secondBond fixed_shape noEmpty schedule hO differentLayers hd2 he tau
          hsmall upsilon hupsilon originalFixed Cstar unitTest measurableUnit unitBound
          (fun state nonzero => support state (originalNonzero state nonzero))
      · refine OutgoingOriginalOLogGain.integrable_and_abs_normalizedIntegral_le_original_alternative_O_log
          data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
          firstBond secondBond fixed_shape noEmpty schedule hO hd2 he tau ?_
          upsilon hupsilon originalFixed Cstar unitTest measurableUnit unitBound
          (fun state nonzero => ⟨(support state (originalNonzero state nonzero)).1,
            (support state (originalNonzero state nonzero)).2,
            separated state (originalNonzero state nonzero)⟩)
        dsimp only at hsmall ⊢
        apply hsmall.trans
        apply Real.exp_le_exp.mpr
        apply neg_le_neg
        apply max_le_max le_rfl
        exact le_add_of_nonneg_right (by positivity)
    have testScaling : Q = fun state => unitTest state * B := by
      funext state
      exact (div_mul_cancel₀ (Q state) zeroBound).symm
    have integralScaling : (∫ originalState, Q originalState ∂source) =
        (∫ originalState, unitTest originalState ∂source) * B := by
      rw [testScaling]
      exact integral_mul_const B unitTest
    refine ⟨?_, ?_⟩
    · rw [testScaling]
      exact gain.1.mul_const B
    · calc
        |factor * ∫ originalState, Q originalState ∂source| =
            B * |factor * ∫ originalState, unitTest originalState ∂source| := by
          rw [integralScaling]
          have product : factor * ((∫ originalState, unitTest originalState ∂source) * B) =
              B * (factor * ∫ originalState, unitTest originalState ∂source) := by ring
          rw [product, abs_mul, abs_of_nonneg hB]
        _ ≤ B * (epsilon ^ upsilon * logPower) :=
          mul_le_mul_of_nonneg_left gain.2 hB
        _ = B * epsilon ^ upsilon * logPower := (mul_assoc _ _ _).symm

end

end Boltzmann.Molecule.OutgoingOriginalOBoundedEitherGain
