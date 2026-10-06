module

public import Boltzmann.Molecule.Definition93OutgoingOriginalCDistinctLayerGain
public import Boltzmann.Molecule.Definition93OriginalRetainedBottomEndpointSpeed
public import Boltzmann.HardSphere.OriginalCOutputLogCoefficient
public import Boltzmann.Estimates.ActualSupportLogPowers

/-!
# Uniform original C-source logarithmic gain for different original layers

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, case (i), with the constant convention on page 14.
The literal outgoing geometry is F.top(slot)=G.bottom0 with F of kind C,
either slot and original fixed F.bottom0 and G.bottom1. The layer labels
and full all-edge Q remain ORIGINAL.

The original distinct-layer source theorem supplies genuine Q L1 first,
from all-edge speed and original-domain support, with no (9.22), supplied
time window, profile support or source-law premise. Native retained-bottom
readback derives both fixed speeds only in the nonzero signed-integral
branch. The exact C high coefficient retains BOTH logarithmic factors;
C1030 bounds the short coefficient plus all four C coefficients.

The threshold uses Ktotal=K_C+sigma.toReal*2^(d+1), depending only on
physical d, original ellHi and tau, before varying upsilon, the original
fixed tuple, real Cstar or Q. One existing numerical absorption yields
the honest coefficient-one exponent (d+1)*max 0 Cstar+3. Its auxiliary
d=1 does not change physical dimension or the original epsilon factor.
No coefficient-one exponent +2 or full Proposition 9.3 is asserted.

All original fixed parameters, signed clocks, arbitrary G kind, negative
Cstar and native volume/sphere normalizations are unchanged. Ambient
essential-norm transfer, other orientations and physical Delta remain
separate; no supplied endpoint speed or L1 hypothesis is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOriginalCDistinctLayerLogGain

open Classical MeasureTheory
open RetainedFixedBottomDisintegration OutgoingTwoAtomBottomCarriers
open OutgoingOriginalCDistinctLayerGain OriginalRetainedBottomEndpointSpeed
open scoped ENNReal

noncomputable section

/-- Different original layers yield original-source L1 and a coefficient-one
logarithmic gain, at an explicit threshold independent of fixed phases, Q
and the real support exponent. No (9.22) support alternative is required. -/
theorem integrable_and_abs_normalizedIntegral_le_distinct_layers_C_log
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
    (layerDifferent : data.layers.atomLayer F ≠ data.layers.atomLayer G)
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
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ 1)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) :
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon originalFixed) ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
          ∫ originalState, Q originalState
            ∂retainedFixedBottomKernel schedule presentations epsilon originalFixed| ≤
        epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3) := by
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
  let D₀ : ℝ := (d : ℝ) * 2 * (2 : ℝ) ^ (d - 1)
  let K_C : ℝ :=
    (2 : ℝ) ^ (d + 1) *
      (D₀ * (tau.1 : ℝ) + 2 * kappa * sigma.toReal +
        32 * D₀ * kappa * q ^ 2 + 8 * D₀ * (tau.1 : ℝ) * q) +
    D₀ * (tau.1 : ℝ) * (2 : ℝ) ^ (d + 1) * (1 + 16 * q) +
    (3 + T) * (tau.1 : ℝ) * sigma.toReal * (2 : ℝ) ^ d +
    4 * (tau.1 : ℝ) * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
  let Ktotal : ℝ := K_C + sigma.toReal * (2 : ℝ) ^ (d + 1)
  let p : ℝ := ((d : ℝ) + 1) * max 0 Cstar
  change epsilon ≤ Real.exp (-(max 1 Ktotal)) at hsmall
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left 1 Ktotal))))
  have log_le : Real.log epsilon ≤ -(max 1 Ktotal) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have hLogOne : 1 ≤ |Real.log epsilon| :=
    (le_max_left 1 Ktotal).trans
      ((by linarith : max 1 Ktotal ≤ -Real.log epsilon).trans (neg_le_abs _))
  have hR : 0 ≤ R := Real.rpow_nonneg (abs_nonneg _) Cstar
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let W : ℝ≥0∞ := sigma * V
  let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
  let N : ℝ := 1 + L / Real.log 2
  let X : ℝ≥0∞ := D * V
  let Y : ℝ≥0∞ := D * (8 * ENNReal.ofReal N * ENNReal.ofReal (R + ‖z₇.2‖) *
    ENNReal.ofReal (2 * R) ^ (d - 1))
  let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal (1 : ℝ)
  let Khigh : ℝ≥0∞ := c * (X * ENNReal.ofReal (tau.1 : ℝ) +
    2 * ENNReal.ofReal kappa * W + 4 * ENNReal.ofReal N * ENNReal.ofReal kappa * Y +
    Y * ENNReal.ofReal (tau.1 : ℝ))
  let Khalf : ℝ≥0∞ := c * (D * ENNReal.ofReal
    ((2 * R) ^ d + 16 * (1 + upsilon * L / Real.log 2) *
      (R + ‖z₇.2‖) * (2 * R) ^ (d - 1))) * ENNReal.ofReal (tau.1 : ℝ)
  let Kserial : ℝ := (1 : ℝ) * (3 + T) * (tau.1 : ℝ) * sigma.toReal * V.toReal
  let Kcross : ℝ := (1 : ℝ) * (2 * R) * (tau.1 : ℝ) * sigma.toReal * (2 * R) *
    (2 * (3 + T)) ^ (d - 1)
  let Kshort : ℝ := (1 : ℝ) * (2 * R) * sigma.toReal * V.toReal
  have gain := integrable_and_abs_normalizedIntegral_le_distinct_layers_C
    data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule hC layerDifferent hd2 he heOne tau
    upsilon hupsilon originalFixed Q hQ 1 R zero_le_one hR bound support
  change Integrable Q source ∧
    |definition73AssociatedEpsilonFactor d data.incidence epsilon *
      ∫ originalState, Q originalState ∂source| ≤
      epsilon ^ upsilon * (Kshort + Khigh.toReal + Khalf.toReal + Kserial + Kcross) at gain
  change Integrable Q source ∧
    |definition73AssociatedEpsilonFactor d data.incidence epsilon *
      ∫ originalState, Q originalState ∂source| ≤ epsilon ^ upsilon * L ^ (p + 3)
  refine ⟨gain.1, ?_⟩
  by_cases zero : (∫ originalState, Q originalState ∂source) = 0
  · rw [zero, mul_zero, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg he.le upsilon)
      (Real.rpow_nonneg (abs_nonneg _) (p + 3))
  · have endpoints := fixed_bottom_speeds_of_integral_ne_zero
      schedule wellFormed.linePathWellFormed presentations epsilon originalFixed Q R
      (fun originalState nonzero => (support originalState nonzero).1) zero
    have firstSpeed : ‖z₁.2‖ ≤ R := endpoints first
    have lastSpeed : ‖z₇.2‖ ≤ R := endpoints last
    have coefficient :=
      HardSphere.OriginalCOutputLogCoefficient.original_C_output_distinct_layer_coefficient_toReal_le_log
        hd2 he hLogOne data.layers.bounds.ellHi (tau.1 : ℝ) Cstar
        (NNReal.coe_nonneg tau.1) upsilon hupsilon z₁ z₇ firstSpeed lastSpeed
    change Kshort + Khigh.toReal + Khalf.toReal + Kserial + Kcross ≤
      Ktotal * L ^ (p + 2) at coefficient
    have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
      (d := 1) (B := epsilon ^ upsilon) (K := Ktotal) (p := p + 2)
      he (Real.rpow_nonneg he.le upsilon) hsmall
    have exponent : p + 2 + 1 = p + 3 := by ring
    have absorption : epsilon ^ upsilon * Ktotal * L ^ (p + 2) ≤
        epsilon ^ upsilon * L ^ (p + 3) := by
      simpa only [Nat.sub_self, pow_zero, inv_one, one_mul, exponent] using absorbed
    calc
      _ ≤ epsilon ^ upsilon * (Kshort + Khigh.toReal + Khalf.toReal + Kserial + Kcross) :=
        gain.2
      _ ≤ epsilon ^ upsilon * (Ktotal * L ^ (p + 2)) :=
        mul_le_mul_of_nonneg_left coefficient (Real.rpow_nonneg he.le upsilon)
      _ = epsilon ^ upsilon * Ktotal * L ^ (p + 2) := (mul_assoc _ _ _).symm
      _ ≤ _ := absorption

end

end Boltzmann.Molecule.OutgoingOriginalCDistinctLayerLogGain
