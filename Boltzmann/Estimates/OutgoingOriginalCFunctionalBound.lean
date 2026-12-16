module

public import Boltzmann.Estimates.OutgoingOriginalCBoundedEitherGain
public import Boltzmann.Molecule.Definition93OutgoingOriginalFixedBottomVolume
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Native ALL-fixed output essential bound for both original C slots

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the outgoing C geometry and the two literal paper
hypotheses, with the fixed-threshold convention on printed page 14.

The measurable functional is the ORIGINAL epsilon factor times the
integral of the SAME original Q against its actual retained-fixed-bottom
kernel. Its argument is the complete original ALL-fixed tuple, converted
only through the existing literal scalar-one fixedBottomChart.

Actual s-finite kernel integration and the chart give measurability.
The proved every-tuple finite-B bound gives the OUTPUT eLpNorm at infinity
on original ALL-fixed native volume. No ambient almost-everywhere input
bound is restricted to this source, and no input L1, source identity,
endpoint-speed or extra measurability premise is introduced.

Both literal C slots, arbitrary G kind, original signed clocks and
normalization are preserved. The common threshold is independent of B,
Q, the tuple and arbitrary real Cstar. The honest exponent is p+3,
retaining the double logarithm in the C coefficient; no sharper p+2,
other orientation, physical Delta or full Proposition 9.3 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOriginalCFunctionalBound

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OutgoingOriginalFixedBottomVolume
open OutgoingOriginalCBoundedEitherGain
open scoped ENNReal

noncomputable section

/-- The original normalized C functional is measurable on the complete
original fixed carrier and has its native OUTPUT essential bound, for
both literal outgoing slots and either original paper hypothesis. -/
theorem measurable_and_eLpNorm_top_normalizedIntegral_le_bounded_either_C_log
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
    (Cstar : ℝ)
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
    let chart := fixedBottomChart data F G presentations fixed_shape d
    let J := fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
      definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ originalState, Q originalState
          ∂retainedFixedBottomKernel schedule presentations epsilon (chart originalFixed)
    Measurable J ∧
      eLpNorm J ∞ (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) ≤
        ENNReal.ofReal (B * epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) := by
  let chart := fixedBottomChart data F G presentations fixed_shape d
  let actualKernel : Kernel (FixedBottomPhase d data.incidence)
      (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
    retainedFixedBottomKernel schedule presentations epsilon
  letI : IsSFiniteKernel actualKernel :=
    isSFiniteKernel_retainedFixedBottomKernel schedule presentations epsilon
  let J := fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
    definition73AssociatedEpsilonFactor d data.incidence epsilon *
      ∫ originalState, Q originalState ∂actualKernel (chart originalFixed)
  have testMeasurable : Measurable
      (fun input : FixedBottomPhase d data.incidence ×
        Definition73AllEdgeRealAssociatedVariables d data.incidence => Q input.2) :=
    hQ.comp measurable_snd
  have integrated : Measurable
      (fun fixed : FixedBottomPhase d data.incidence =>
        ∫ originalState, Q originalState ∂actualKernel fixed) :=
    (testMeasurable.stronglyMeasurable.integral_kernel_prod_right'
      (κ := actualKernel)).measurable
  have hJ : Measurable J := measurable_const.mul (integrated.comp chart.measurable)
  change Measurable J ∧
    eLpNorm J ∞ (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) ≤
      ENNReal.ofReal (B * epsilon ^ upsilon *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3))
  refine ⟨hJ, ?_⟩
  rw [eLpNorm_exponent_top hJ.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  exact Filter.Eventually.of_forall fun originalFixed => by
    have gain := integrable_and_abs_normalizedIntegral_le_bounded_either_case_C_log
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hC hd2 he tau hsmall upsilon hupsilon
      (chart originalFixed) Cstar Q hQ B hB bound support paperCases
    have estimate := gain.2
    change |J originalFixed| ≤ B * epsilon ^ upsilon *
      |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3) at estimate
    simpa only [Real.norm_eq_abs] using estimate

end

end Boltzmann.Molecule.OutgoingOriginalCFunctionalBound
