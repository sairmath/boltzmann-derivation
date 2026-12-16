module

public import Boltzmann.Molecule.Definition93OriginalCrossBottomNativeDensityGain
public import Boltzmann.Molecule.Definition93OriginalCrossBottomBoundaryDensity

/-!
# Original cross-bottom marginal domination from actual support


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed pages
80--81, (9.23) and (9.35)--(9.40). The actual original weighted regular
joint measure is pushed through its literal ALL-fixed reader, retaining
F.top0/G.bottom1. The native density bound is derived from the SAME
original supported test, then the proved marginal law gives native-volume
AE RN control and domination of the normalized original marginal.

The original epsilon factor is converted by its proved exact formula.
Both signed windows, the native perpendicular ball and native height
sphere (including dimension two), and the alpha cutoff remain explicit.
No source law, density bound, absolute continuity, finite B, transformed
support, or every-prescribed physical conditional-fiber law is assumed.
This is not full Proposition 9.3 or an unrestricted Delta conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossBottomActualMarginalGain

open MeasureTheory OriginalCrossBottomNativeBoundaryProfile
open scoped ENNReal

noncomputable section

/-- The SAME actual supported original source has native-volume AE RN
control and measure domination with the original Case 2 epsilon gain. -/
theorem normalized_rnDeriv_le_and_marginal_le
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
    (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon) (hsmall : epsilon ≤ 1 / 64)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
    (tau : PositiveLayerWidth) (R : ℝ) (B : ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) (bound : ∀ state, Q state ≤ B)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G| ∧
      (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
        edge ≠ edge' →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ upsilon ≤ ‖(originalState.1 edge).2 - (originalState.1 edge').2‖))
    (omega0 : HardSphere.CollisionNormal d) :
    let marginal :=
      ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity Q).map
        (fun state => definition73RestrictFixedPhase d data.incidence state.1)
    let nativeVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
    let factor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon)
    let V := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
      (Metric.closedBall 0 (2 * R))
    let S := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ
    let K := ENNReal.ofReal (epsilon ^ upsilon) * B * V * S *
      ENNReal.ofReal (2 * R) ^ 2 * ENNReal.ofReal (tau.1 : ℝ) ^ 2
    (∀ᵐ fixed ∂nativeVolume, factor * marginal.rnDeriv nativeVolume fixed ≤ K) ∧
      factor • marginal ≤ K • nativeVolume := by
  let marginal :=
    ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity Q).map
      (fun state => definition73RestrictFixedPhase d data.incidence state.1)
  let nativeVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
  let factor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon)
  let V := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
    (Metric.closedBall 0 (2 * R))
  let S := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ
  let K := ENNReal.ofReal (epsilon ^ upsilon) * B * V * S *
    ENNReal.ofReal (2 * R) ^ 2 * ENNReal.ofReal (tau.1 : ℝ) ^ 2
  let density := nativeBoundaryDensity data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond fixed_shape noEmpty schedule epsilon omega0 Q
  have actual := OriginalCrossBottomBoundaryDensity.measurable_map_withDensity_and_rnDeriv_eq_native_density
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule hCF hCG hd he omega0 hQ
  change Measurable density ∧ marginal = nativeVolume.withDensity density ∧
    marginal.rnDeriv nativeVolume =ᵐ[nativeVolume] density at actual
  have normalization : factor = (ENNReal.ofReal (epsilon ^ (d - 1)))⁻¹ := by
    dsimp only [factor]
    rw [IncomingOMixedNormalization.associatedEpsilonFactor_eq_inv_pow
      d data wellFormed F G different exhaustive presentations bond bondForm
      uniqueBond fixed_shape noEmpty epsilon]
    exact ENNReal.ofReal_inv_of_pos (pow_pos he _)
  have densityBound (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
      factor * density fixed ≤ K := by
    rw [normalization]
    exact OriginalCrossBottomNativeDensityGain.normalized_nativeBoundaryDensity_le_power
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hd he hsmall upsilon hupsilon
      tau R B Q bound support omega0 fixed
  change (∀ᵐ fixed ∂nativeVolume, factor * marginal.rnDeriv nativeVolume fixed ≤ K) ∧
    factor • marginal ≤ K • nativeVolume
  constructor
  · filter_upwards [actual.2.2] with fixed equal
    rw [equal]
    exact densityBound fixed
  · rw [actual.2.1, ← withDensity_smul factor actual.1, ← withDensity_const]
    apply withDensity_mono
    exact Filter.Eventually.of_forall densityBound

end

end Boltzmann.Molecule.OriginalCrossBottomActualMarginalGain
