module

public import Boltzmann.Molecule.Definition93OriginalCrossBottomActualMarginalGain
public import Boltzmann.Estimates.OriginalCrossBottomNativeLogCoefficient

/-!
# The actual original cross-bottom logarithmic marginal gain


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed pages
80--81, (9.23) and (9.35)--(9.40). The weight is the absolute value of
the SAME original real test on the actual scheduled regular joint source.
The original ALL-fixed reader and F.top0/G.bottom1 flags are unchanged.

The actual marginal theorem gives native-volume AE RN control and
domination with the native perpendicular ball, native perpendicular
sphere and squared alpha/time-window factors. Exact coefficient
absorption replaces these by the real logarithmic power
`(((d - 1 : Nat) : Real) + 2) * Cstar + 1`, including negative Cstar.
The single threshold is fixed before upsilon, Cstar and Q. Its two
components separately give epsilon <= 1/64 and the logarithmic bound.

No source, density, absolute-continuity, profile-finiteness, integrability
or physical every-fixed-fiber premise is added. This is an absolute
weighted marginal result, not a signed-integral identity or unrestricted
Delta identification. The intrinsic sphere normalization includes d=2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossBottomActualLogMarginalGain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The original absolute weighted Case 2 marginal obeys coefficient-one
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
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (omega0 : HardSphere.CollisionNormal d) (tau : PositiveLayerWidth)
    (hsmall :
      let unitVolume :=
        (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
          (Metric.closedBall 0 1)
      let S :=
        (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ
      let K : ℝ := (2 : ℝ) ^ (d - 1) * unitVolume.toReal * S.toReal * 4 * (tau.1 : ℝ) ^ 2
      epsilon ≤ min (1 / 64) (Real.exp (-(max 1 K))))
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
      |Real.log epsilon| ^ ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1))
    (∀ᵐ fixed ∂nativeVolume, factor * marginal.rnDeriv nativeVolume fixed ≤ gain) ∧
      factor • marginal ≤ gain • nativeVolume := by
  let unitVolume :=
    (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
      (Metric.closedBall 0 1)
  let S :=
    (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ
  let K : ℝ := (2 : ℝ) ^ (d - 1) * unitVolume.toReal * S.toReal * 4 * (tau.1 : ℝ) ^ 2
  have heSixtyFour : epsilon ≤ 1 / 64 := hsmall.trans (min_le_left _ _)
  have hlog : epsilon ≤ Real.exp (-(max 1 K)) := hsmall.trans (min_le_right _ _)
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
  have actual := OriginalCrossBottomActualMarginalGain.normalized_rnDeriv_le_and_marginal_le
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule hCF hCG hd he heSixtyFour
    upsilon hupsilon tau (|Real.log epsilon| ^ Cstar) 1 P hP pBound pSupport omega0
  let marginal :=
    ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity P).map
      (fun state => definition73RestrictFixedPhase d data.incidence state.1)
  let nativeVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
  let factor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon)
  let V := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
    (Metric.closedBall 0 (2 * |Real.log epsilon| ^ Cstar))
  let nativeCoefficient := ENNReal.ofReal (epsilon ^ upsilon) * V * S *
    ENNReal.ofReal (2 * |Real.log epsilon| ^ Cstar) ^ 2 * ENNReal.ofReal (tau.1 : ℝ) ^ 2
  let gain := ENNReal.ofReal (epsilon ^ upsilon *
    |Real.log epsilon| ^ ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1))
  have coefficient : nativeCoefficient ≤ gain :=
    OriginalCrossBottomNativeLogCoefficient.native_ball_sphere_coefficient_le_log
      omega0 tau he hlog Cstar upsilon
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

end Boltzmann.Molecule.OriginalCrossBottomActualLogMarginalGain
