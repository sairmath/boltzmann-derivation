module

public import Boltzmann.Estimates.OutgoingOriginalOBoundedEitherGain
public import Boltzmann.Molecule.Definition93OutgoingOriginalFixedBottomVolume
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Native ALL-fixed output essential bound for the original outgoing O source

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the legal outgoing O slot and the two literal paper
hypotheses, with the fixed-threshold convention on printed page 14.

The displayed functional integrates the SAME original Q against the
ACTUAL original retained-fixed-bottom kernel and multiplies the ORIGINAL
epsilon factor. Its argument is the COMPLETE original ALL-fixed tuple.
The already proved fixedBottomChart retains the literal raw labels and
has scalar-one native volume; no independent coordinate law is assumed.

Measurability follows directly from the actual s-finite kernel, measurable
integration of Q and composition with that existing measurable chart.
The proved pointwise finite-B logarithmic bound then supplies the OUTPUT
eLpNorm at infinity on original ALL-fixed native volume. It is not an
ambient almost-everywhere input bound or a restriction of such a bound
to a singular source. No input L1 or extra measurability premise is added.

The threshold remains independent of B, Q, the fixed tuple and arbitrary
real Cstar. Original signed clocks, fixed phases, physical dimension and
normalization remain unchanged. Other fixed orientations, a physical
Delta correspondence and full Proposition 9.3 are not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOriginalOFunctionalBound

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OutgoingOriginalFixedBottomVolume
open OutgoingOriginalOBoundedEitherGain
open scoped ENNReal

noncomputable section

/-- The original normalized outgoing O functional is measurable on the
complete original fixed carrier and has the stated native OUTPUT essential
bound. The input assumptions remain pointwise on the SAME original Q. -/
theorem measurable_and_eLpNorm_top_normalizedIntegral_le_bounded_either_O_log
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
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)) := by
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
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2))
  refine ⟨hJ, ?_⟩
  rw [eLpNorm_exponent_top hJ.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  exact Filter.Eventually.of_forall fun originalFixed => by
    have gain := integrable_and_abs_normalizedIntegral_le_original_bounded_either_O_log
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hO hd2 he tau hsmall upsilon hupsilon
      (chart originalFixed) Cstar Q hQ B hB bound support paperCases
    have estimate := gain.2
    change |J originalFixed| ≤ B * epsilon ^ upsilon *
      |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2) at estimate
    simpa only [Real.norm_eq_abs] using estimate

end

end Boltzmann.Molecule.OutgoingOriginalOFunctionalBound
