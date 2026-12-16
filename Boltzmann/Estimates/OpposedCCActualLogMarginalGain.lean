module

public import Boltzmann.Molecule.Definition93OpposedCCActualMarginalGain
public import Boltzmann.Estimates.OpposedCCNativeLogCoefficient

/-!
# The actual opposed C/C logarithmic marginal gain



Locked arXiv:2408.07818v3, P9.3(2), Case 1, printed pages 79--80,
(9.23) and (9.30)--(9.34). The weight is the SAME original real test's
absolute value, on the actual original scheduled regular joint measure.
The ALL-fixed reader and literal F.top0/G.bottom0 fixed flags are unchanged.

The existing actual marginal theorem supplies native-volume AE RN control
and domination of the normalized weighted measure. Exact native ball
scaling and fixed-coefficient absorption replace its coefficient by the
literal real logarithmic power `2 * (d - 1) * Cstar + 1`. The threshold
is fixed before the gain exponent, support exponent and test; Cstar is
arbitrary real. The bound epsilon <= 1 is derived from that threshold.

No source law, absolute continuity, density estimate or integrability is
assumed. This controls the absolute weighted marginal; it does not identify
an every-fixed physical fiber, an unrestricted Delta or a signed integral
without its required integrability argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpposedCCActualLogMarginalGain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The original absolute weighted marginal obeys coefficient-one
logarithmic RN and measure bounds on the native ALL-fixed carrier. -/
theorem normalized_rnDeriv_le_and_marginal_le_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 0)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (omega0 : HardSphere.CollisionNormal d) (tau : PositiveLayerWidth)
    (hsmall :
      let unitVolume :=
        (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
          (Metric.closedBall 0 1)
      let K : ℝ := ((2 : ℝ) ^ (d - 1) * unitVolume.toReal) ^ 2 * (tau.1 : ℝ) ^ 2
      epsilon ≤ Real.exp (-(max 1 K)))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
    (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ originalState, |Q originalState| ≤ 1)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G| ∧
      (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
        edge ≠ edge' →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ upsilon ≤ ‖(originalState.1 edge).2 - (originalState.1 edge').2‖)) :
    let marginal :=
      ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity
        (fun state => ENNReal.ofReal |Q state|)).map
          (fun state => definition73RestrictFixedPhase d data.incidence state.1)
    let nativeVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
    let factor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon)
    let gain := ENNReal.ofReal (epsilon ^ upsilon *
      |Real.log epsilon| ^ (2 * ((d - 1 : ℕ) : ℝ) * Cstar + 1))
    (∀ᵐ fixed ∂nativeVolume, factor * marginal.rnDeriv nativeVolume fixed ≤ gain) ∧
      factor • marginal ≤ gain • nativeVolume := by
  let unitVolume :=
    (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
      (Metric.closedBall 0 1)
  let K : ℝ := ((2 : ℝ) ^ (d - 1) * unitVolume.toReal) ^ 2 * (tau.1 : ℝ) ^ 2
  have heOne : epsilon ≤ 1 :=
    hsmall.trans (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left 1 K))))
  let P : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
    fun state => ENNReal.ofReal |Q state|
  have hP : Measurable P := hQ.abs.ennreal_ofReal
  have pBound (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      P state ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (bound state)
  have pSupport (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
      (nonzero : P state ≠ 0) := support state (by
        intro zero
        exact nonzero (by simp only [P, zero, abs_zero, ENNReal.ofReal_zero]))
  have actual := OpposedCCActualMarginalGain.normalized_rnDeriv_le_and_marginal_le
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule hCF hCG hd he heOne
    upsilon hupsilon tau (|Real.log epsilon| ^ Cstar) 1 P hP pBound pSupport omega0
  let marginal :=
    ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity P).map
      (fun state => definition73RestrictFixedPhase d data.incidence state.1)
  let nativeVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
  let factor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon)
  let V := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
    (Metric.closedBall 0 (2 * |Real.log epsilon| ^ Cstar))
  let nativeCoefficient := ENNReal.ofReal (epsilon ^ upsilon) * V ^ 2 *
    ENNReal.ofReal (tau.1 : ℝ) ^ 2
  let gain := ENNReal.ofReal (epsilon ^ upsilon *
    |Real.log epsilon| ^ (2 * ((d - 1 : ℕ) : ℝ) * Cstar + 1))
  have coefficient : nativeCoefficient ≤ gain :=
    OpposedCCNativeLogCoefficient.native_ball_coefficient_le_log
      omega0 tau he hsmall Cstar upsilon
  have nativeBounds :
      (∀ᵐ fixed ∂nativeVolume,
        factor * marginal.rnDeriv nativeVolume fixed ≤ nativeCoefficient) ∧
        factor • marginal ≤ nativeCoefficient • nativeVolume := by
    simpa only [mul_one] using actual
  change (∀ᵐ fixed ∂nativeVolume, factor * marginal.rnDeriv nativeVolume fixed ≤ gain) ∧
    factor • marginal ≤ gain • nativeVolume
  constructor
  · filter_upwards [nativeBounds.1] with fixed hfixed
    exact hfixed.trans coefficient
  · exact nativeBounds.2.trans
      (IsOrderedSMul.smul_le_smul_right _ _ coefficient nativeVolume)

end

end Boltzmann.Molecule.OpposedCCActualLogMarginalGain
