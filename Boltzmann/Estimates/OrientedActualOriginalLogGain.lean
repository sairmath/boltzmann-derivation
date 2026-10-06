module

public import Boltzmann.Molecule.Definition93OrientedActualOriginalAlternativeGain
public import Boltzmann.Molecule.Definition93OrientedActualNestedEndpointSpeed
public import Boltzmann.HardSphere.OriginalAlternativeLogCoefficient
public import Boltzmann.Estimates.ActualSupportLogPowers

/-!
# A uniform logarithmic gain for the actual original-test nested source

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the literal alternative (9.22) and the oriented j=2
source following (9.26); the fixed-constant convention is on page 14.

The SAME original real Q is bounded pointwise by one and supported in
the original all-edge velocity box, original time domain and (9.22).
The actual G profile's original support gives genuine outer integrability
and the already proved high/half/small coefficient sum. If the signed
functional is nonzero, its actual F source supplies one native-readback
witness, deriving BOTH original supplied fixed endpoint speed bounds.
Only in that branch is the uniform numerical coefficient estimate used.
No fixed-speed premise is added; the zero-functional branch is direct.

The explicit small-epsilon threshold is fixed by d, the original upper
layer and tau before varying the fixed tuple, real support exponent or Q.
The exponent Cstar remains real, including negative values. One additional
logarithmic power absorbs the explicit coefficient; the numerical d=1
absorption invocation does not change the physical dimension or introduce
an inverse epsilon factor. The original associated prefactor stays on the
left throughout.

This is a gain for the constructed dependent actual nested source, not
an identification of every original mixed-fixed fiber, an ambient ess-sup
transfer, a physical weak-contact indicator, or complete Proposition 9.3.
The explicit oriented geometry and original support remain unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualOriginalLogGain

open Classical MeasureTheory
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration
open GeneralCutRawStateRecovery OrientedActualOriginalAlternativeGain
open OrientedActualNestedEndpointSpeed
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal

noncomputable section

/-- A threshold fixed before the boundary tuple and Q gives the literal
epsilon gain and a coefficient-one real logarithmic bound for the actual
nested source, with genuine outer integrability and no fixed-speed premise. -/
theorem integrable_and_abs_normalizedIntegral_le_original_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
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
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ 1)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      (epsilon ^ (1 - upsilon) ≤
          max ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
              (originalState.1 ((presentations G).topEdgeAtSlot 1)).1‖
            ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
              (originalState.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
        epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G|)) :
    let Free := (generalCutOutputData data wellFormed {F} true).incidence
    let Fixed := (generalCutOutputData data wellFormed {F} false).incidence
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    let fixedPresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations
    let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let firstFixed : Definition73FixedEdge data.incidence :=
      ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
    let z₁ := originalFixed firstFixed
    let H := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
      let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
        (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
          (definition73RestrictStarPhase d Free freeState.1))
      let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
      ∫ fixedState,
        Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
        ∂retainedFixedTopKernel fixedSchedule
          (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
          fixedPresentations epsilon fixedTop
    Integrable H (retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => z₁)) ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
          ∫ freeState, H freeState
            ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => z₁)| ≤
        epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2) := by
  let Free := (generalCutOutputData data wellFormed {F} true).incidence
  let Fixed := (generalCutOutputData data wellFormed {F} false).incidence
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let fixedPresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} false wholePresentations
  let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let fixedPath :=
    (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
  let firstFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
  let lastFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
  let z₁ := originalFixed firstFixed
  let z₇ := originalFixed lastFixed
  let H := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
    let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
      (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
        (definition73RestrictStarPhase d Free freeState.1))
    let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
    ∫ fixedState,
      Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
      ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon fixedTop
  let source := retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => z₁)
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
  have gain := integrable_and_abs_normalizedIntegral_le_original_alternative
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule hd2 he heOne tau upsilon hupsilon
    originalFixed Q hQ 1 R zero_le_one hR bound support
  change Integrable H source ∧
    |definition73AssociatedEpsilonFactor d data.incidence epsilon *
      ∫ freeState, H freeState ∂source| ≤
      epsilon ^ upsilon * (Khigh.toReal + Khalf.toReal + Ksmall) at gain
  change Integrable H source ∧
    |definition73AssociatedEpsilonFactor d data.incidence epsilon *
      ∫ freeState, H freeState ∂source| ≤ epsilon ^ upsilon * L ^ (p + 2)
  refine ⟨gain.1, ?_⟩
  by_cases zero : (∫ freeState, H freeState ∂source) = 0
  · rw [zero, mul_zero, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg he.le upsilon)
      (Real.rpow_nonneg (abs_nonneg _) (p + 2))
  · have endpoints := fixed_endpoint_speeds_of_actual_nested_integral_ne_zero
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule epsilon originalFixed Q hQ R
      (fun originalState nonzero => (support originalState nonzero).1) zero
    change ‖z₁.2‖ ≤ R ∧ ‖z₇.2‖ ≤ R at endpoints
    have coefficient :=
      HardSphere.OriginalAlternativeLogCoefficient.original_alternative_coefficient_toReal_le_log
        hd2 he hLogOne data.layers.bounds.ellHi (tau.1 : ℝ) Cstar
        (NNReal.coe_nonneg tau.1) z₁ z₇ endpoints.1 endpoints.2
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

end Boltzmann.Molecule.OrientedActualOriginalLogGain
