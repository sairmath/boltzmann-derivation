module

public import Boltzmann.Molecule.Definition93OutgoingOriginalOAlternativeGain
public import Boltzmann.Molecule.Definition93OriginalRetainedBottomEndpointSpeed
public import Boltzmann.HardSphere.OriginalAlternativeLogCoefficient
public import Boltzmann.Estimates.ActualSupportLogPowers

/-!
# Uniform original-source logarithmic gain for the legal outgoing O slot

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, alternative (9.22), with the constant convention
on printed page 14. The original geometry is F.top1=G.bottom0, F is O,
and the original fixed ends are F.bottom0 and G.bottom1.

The existing exact original-source gain gives genuine original Q L1.
Only if its ORIGINAL signed integral is nonzero does native retained
fixed-bottom readback derive the two supplied endpoint speed bounds.
The already proved incoming numerical coefficient lemma applies literally
to the unchanged O three-term coefficient. Its fixed constant is then
absorbed into one additional real logarithmic power.

The explicit threshold depends only on physical d, original ellHi and
tau, before varying upsilon, the original fixed tuple, real Cstar or Q.
Negative Cstar is retained through max 0 Cstar. Numerical d=1 in the
coefficient-absorption lemma changes no physical dimension or original
epsilon factor. There is no supplied endpoint-speed, L1, profile-support
or source-law premise, and no global O top=bottom assertion.

This is a pointwise-bounded measurable-test result on the literal original
retained-bottom regular source. Other orientations, distinct layers,
ambient essential-norm transfer, physical Delta and full P9.3 remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOriginalOLogGain

open Classical MeasureTheory
open RetainedFixedBottomDisintegration OutgoingTwoAtomBottomCarriers
open OutgoingOriginalOAlternativeGain OriginalRetainedBottomEndpointSpeed
open scoped ENNReal

noncomputable section

/-- Original support and (9.22) give a coefficient-one logarithmic bound
for the actual ORIGINAL source, at a threshold fixed before the supplied
fixed phases, real support exponent and SAME original Q. -/
theorem integrable_and_abs_normalizedIntegral_le_original_alternative_O_log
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
      epsilon ≤ Real.exp (-(max 1 Kbox)))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (originalFixed : FixedBottomPhase d data.incidence) (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ 1)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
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
        epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2) := by
  let source := retainedFixedBottomKernel schedule presentations epsilon originalFixed
  let first : FixedBottomEdge data.incidence :=
    ⟨⟨(presentations F).bottomEdgeAtSlot 0,
      fixedEnd_isBottomEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let last : FixedBottomEdge data.incidence :=
    ⟨⟨(presentations G).bottomEdgeAtSlot 1,
      fixedEnd_isBottomEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
  let z₁ := originalFixed first
  let z₇ := originalFixed last
  let L := |Real.log epsilon|
  let R := L ^ Cstar
  let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
  let kappa : ℝ := 2 * max 1 T
  let sigma : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ
  let q : ℝ := 1 + 1 / Real.log 2
  let Kbox : ℝ := sigma.toReal *
    ((2 : ℝ) ^ (d + 1) * (2 * kappa + 16 * kappa * q + 4 * (tau.1 : ℝ)) +
      4 * (tau.1 : ℝ) * (16 : ℝ) ^ (d - 1) +
      (tau.1 : ℝ) * (3 + T) * (2 * (3 + T)) ^ d)
  let p : ℝ := ((d : ℝ) + 1) * max 0 Cstar
  change epsilon ≤ Real.exp (-(max 1 Kbox)) at hsmall
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left 1 Kbox))))
  have log_le : Real.log epsilon ≤ -(max 1 Kbox) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have hLogOne : 1 ≤ |Real.log epsilon| :=
    (le_max_left 1 Kbox).trans
      ((by linarith : max 1 Kbox ≤ -Real.log epsilon).trans (neg_le_abs _))
  have hR : 0 ≤ R := Real.rpow_nonneg (abs_nonneg _) Cstar
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let C : ℝ≥0∞ := 4 * ENNReal.ofReal (R + ‖z₇.2‖) *
    ENNReal.ofReal (2 * R) ^ (d - 1)
  let N : ℝ := 1 + L / Real.log 2
  let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal (1 : ℝ)
  let Khigh : ℝ≥0∞ := c *
    (2 * ENNReal.ofReal kappa * V + 4 * ENNReal.ofReal N * ENNReal.ofReal kappa * C +
      C * ENNReal.ofReal (tau.1 : ℝ)) * sigma
  let Khalf : ℝ≥0∞ := c *
    ENNReal.ofReal ((2 * R) * (8 * (R + ‖z₇.2‖)) ^ (d - 1)) *
    ENNReal.ofReal (tau.1 : ℝ) * sigma
  let Ksmall : ℝ := (1 : ℝ) * (3 + T) * (tau.1 : ℝ) * sigma.toReal *
    (volume (Metric.closedBall (0 : Velocity d) (3 + T))).toReal
  have gain := integrable_and_abs_normalizedIntegral_le_original_alternative_O
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule hO hd2 he heOne tau upsilon hupsilon
    originalFixed Q hQ 1 R zero_le_one hR bound support
  change Integrable Q source ∧
    |definition73AssociatedEpsilonFactor d data.incidence epsilon *
      ∫ originalState, Q originalState ∂source| ≤
      epsilon ^ upsilon * (Khigh.toReal + Khalf.toReal + Ksmall) at gain
  change Integrable Q source ∧
    |definition73AssociatedEpsilonFactor d data.incidence epsilon *
      ∫ originalState, Q originalState ∂source| ≤ epsilon ^ upsilon * L ^ (p + 2)
  refine ⟨gain.1, ?_⟩
  by_cases zero : (∫ originalState, Q originalState ∂source) = 0
  · rw [zero, mul_zero, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg he.le upsilon)
      (Real.rpow_nonneg (abs_nonneg _) (p + 2))
  · have endpoints := fixed_bottom_speeds_of_integral_ne_zero
      schedule wellFormed.linePathWellFormed presentations epsilon originalFixed Q R
      (fun originalState nonzero => (support originalState nonzero).1) zero
    have firstSpeed : ‖z₁.2‖ ≤ R := endpoints first
    have lastSpeed : ‖z₇.2‖ ≤ R := endpoints last
    have coefficient :=
      HardSphere.OriginalAlternativeLogCoefficient.original_alternative_coefficient_toReal_le_log
        hd2 he hLogOne data.layers.bounds.ellHi (tau.1 : ℝ) Cstar
        (NNReal.coe_nonneg tau.1) z₁ z₇ firstSpeed lastSpeed
    change Khigh.toReal + Khalf.toReal + Ksmall ≤ Kbox * L ^ (p + 1) at coefficient
    have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
      (d := 1) (B := epsilon ^ upsilon) (K := Kbox) (p := p + 1)
      he (Real.rpow_nonneg he.le upsilon) hsmall
    have exponent : p + 1 + 1 = p + 2 := by ring
    have absorption : epsilon ^ upsilon * Kbox * L ^ (p + 1) ≤
        epsilon ^ upsilon * L ^ (p + 2) := by
      simpa only [Nat.sub_self, pow_zero, inv_one, one_mul, exponent] using absorbed
    calc
      _ ≤ epsilon ^ upsilon * (Khigh.toReal + Khalf.toReal + Ksmall) := gain.2
      _ ≤ epsilon ^ upsilon * (Kbox * L ^ (p + 1)) :=
        mul_le_mul_of_nonneg_left coefficient (Real.rpow_nonneg he.le upsilon)
      _ = epsilon ^ upsilon * Kbox * L ^ (p + 1) := (mul_assoc _ _ _).symm
      _ ≤ _ := absorption

end

end Boltzmann.Molecule.OutgoingOriginalOLogGain
