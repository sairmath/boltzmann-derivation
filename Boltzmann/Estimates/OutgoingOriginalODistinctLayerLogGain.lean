module

public import Boltzmann.Molecule.Definition93OutgoingOriginalODistinctLayerGain
public import Boltzmann.Molecule.Definition93OriginalRetainedBottomEndpointSpeed
public import Boltzmann.HardSphere.OriginalAlternativeLogCoefficient
public import Boltzmann.HardSphere.OriginalShortTimeLogCoefficient
public import Boltzmann.Estimates.ActualSupportLogPowers

/-!
# Uniform original O-source logarithmic gain for different original layers

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, case (i), with the constant convention on page 14.
The literal outgoing geometry is F.top1=G.bottom0 with F of kind O and
original fixed F.bottom0 and G.bottom1. The layers are ORIGINAL labels.

The exact distinct-layer source theorem supplies genuine ORIGINAL Q L1
and its four-term coefficient from original velocity/domain support alone.
There is no alternative (9.22), profile-support or time-window premise.
Only if the original signed integral is nonzero does native retained-bottom
readback derive both supplied endpoint speed bounds. The existing three-term
and short-time numerical lemmas then give Ktotal = Kbox + sigma*2^(d+1).

At epsilon <= exp(-max 1 Ktotal), one application of the existing numerical
absorption lemma gives the coefficient-one real logarithmic exponent
(d+1)*max 0 Cstar+2. The threshold depends only on physical d, original
ellHi and tau, before varying upsilon, the original fixed tuple, Cstar or Q.
Negative Cstar, the SAME original Q and the original epsilon factor remain.
Numerical d=1 for absorption does not change the physical dimension.

This is a pointwise-bounded measurable-test theorem for the actual original
retained-bottom regular source. No endpoint-speed, L1 or source-law premise
is added. Other orientations, ambient essential-norm transfer, physical
Delta and all Proposition 9.3 remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOriginalODistinctLayerLogGain

open Classical MeasureTheory
open RetainedFixedBottomDisintegration OutgoingTwoAtomBottomCarriers
open OutgoingOriginalODistinctLayerGain OriginalRetainedBottomEndpointSpeed
open scoped ENNReal

noncomputable section

/-- Different original layers yield original-source L1 and a coefficient-one
logarithmic gain, at an explicit threshold independent of fixed phases, Q
and the real support exponent. No (9.22) support alternative is required. -/
theorem integrable_and_abs_normalizedIntegral_le_distinct_layers_O_log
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
    (layerDifferent : data.layers.atomLayer F ≠ data.layers.atomLayer G)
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
  let Ktotal : ℝ := Kbox + sigma.toReal * (2 : ℝ) ^ (d + 1)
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
  let Kshort : ℝ := (1 : ℝ) * (2 * R) * sigma.toReal * V.toReal
  have gain := integrable_and_abs_normalizedIntegral_le_distinct_layers_O
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule hO layerDifferent hd2 he heOne tau
    upsilon hupsilon originalFixed Q hQ 1 R zero_le_one hR bound support
  change Integrable Q source ∧
    |definition73AssociatedEpsilonFactor d data.incidence epsilon *
      ∫ originalState, Q originalState ∂source| ≤
      epsilon ^ upsilon * (Kshort + Khigh.toReal + Khalf.toReal + Ksmall) at gain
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
    have shortCoefficient :=
      HardSphere.OriginalShortTimeLogCoefficient.original_short_time_coefficient_le_log
        d epsilon Cstar hLogOne
    change Kshort ≤ (sigma.toReal * (2 : ℝ) ^ (d + 1)) * L ^ (p + 1) at shortCoefficient
    have totalCoefficient :
        Kshort + Khigh.toReal + Khalf.toReal + Ksmall ≤ Ktotal * L ^ (p + 1) := by
      calc
        _ = Kshort + (Khigh.toReal + Khalf.toReal + Ksmall) := by ring
        _ ≤ (sigma.toReal * (2 : ℝ) ^ (d + 1)) * L ^ (p + 1) +
            Kbox * L ^ (p + 1) := add_le_add shortCoefficient coefficient
        _ = Ktotal * L ^ (p + 1) := by dsimp only [Ktotal]; ring
    have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
      (d := 1) (B := epsilon ^ upsilon) (K := Ktotal) (p := p + 1)
      he (Real.rpow_nonneg he.le upsilon) hsmall
    have exponent : p + 1 + 1 = p + 2 := by ring
    have absorption : epsilon ^ upsilon * Ktotal * L ^ (p + 1) ≤
        epsilon ^ upsilon * L ^ (p + 2) := by
      simpa only [Nat.sub_self, pow_zero, inv_one, one_mul, exponent] using absorbed
    calc
      _ ≤ epsilon ^ upsilon * (Kshort + Khigh.toReal + Khalf.toReal + Ksmall) := gain.2
      _ ≤ epsilon ^ upsilon * (Ktotal * L ^ (p + 1)) :=
        mul_le_mul_of_nonneg_left totalCoefficient (Real.rpow_nonneg he.le upsilon)
      _ = epsilon ^ upsilon * Ktotal * L ^ (p + 1) := (mul_assoc _ _ _).symm
      _ ≤ _ := absorption

end

end Boltzmann.Molecule.OutgoingOriginalODistinctLayerLogGain
