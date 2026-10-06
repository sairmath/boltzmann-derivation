module

public import Boltzmann.Molecule.Definition93OriginalCrossTopActualDensityGain
public import Boltzmann.Estimates.OriginalCrossBottomNativeLogCoefficient

/-!
# The original reflected Case 2 logarithmic native density bound


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed pages
80--81, (9.23) and (9.35)--(9.40), with the fixed-constant convention
on printed page 14. This applies the actual reflected density gain to
the SAME original ENNReal test with bound one and radius |log epsilon|^Cstar.
The original ALL-fixed reader, F.top0/G.bottom1 flags, signed clocks and
original time-domain support are retained. The two complete-joint reversals
remain inside the already defined density; no graph-reflection or source
covariance identity is assumed here.

The existing scalar coefficient theorem is independent of the bottom-case
geometry. Its native perpendicular ball and native perpendicular sphere
mass absorb into one additional real logarithmic power, including d=2
and arbitrary real Cstar. The explicit minimum threshold precedes upsilon,
Cstar and Q. Its two inequalities are used separately: epsilon <= 1/64
for the actual density gain, and the exponential bound for the coefficient.

This is a pointwise bound on the explicitly defined native density, with
the original associated normalization and coefficient one. It does not
assert a marginal equality, RN identification or physical fixed-fiber law.
No measurability, finite-mass or global-integrability premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossTopNativeLogDensity

open MeasureTheory
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal

noncomputable section

/-- The SAME original unit-bounded supported test has the coefficient-one
logarithmic bound for its actual normalized reflected native density. -/
theorem normalized_nativeBoundaryDensity_le_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations swapped : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (swappedSecondBond : (swapped G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 1 = bond)
    (sameFirst : swapped F = presentations F)
    (exchanged : SimultaneouslySwapped (presentations G) (swapped G))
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
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (bound : ∀ originalState, Q originalState ≤ 1)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G| ∧
      (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
        edge ≠ edge' →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ upsilon ≤ ‖(originalState.1 edge).2 - (originalState.1 edge').2‖))
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      OriginalCrossTopActualDensityGain.nativeBoundaryDensity data wellFormed F G different
        exhaustive presentations swapped bond bondForm uniqueBond swappedSecondBond
        fixed_shape noEmpty schedule epsilon omega0 Q fixed ≤
      ENNReal.ofReal (epsilon ^ upsilon *
        |Real.log epsilon| ^ ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1)) := by
  let unitVolume :=
    (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
      (Metric.closedBall 0 1)
  let S :=
    (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ
  let K : ℝ := (2 : ℝ) ^ (d - 1) * unitVolume.toReal * S.toReal * 4 * (tau.1 : ℝ) ^ 2
  have heSixtyFour : epsilon ≤ 1 / 64 := hsmall.trans (min_le_left _ _)
  have hlog : epsilon ≤ Real.exp (-(max 1 K)) := hsmall.trans (min_le_right _ _)
  have actual := OriginalCrossTopActualDensityGain.normalized_nativeBoundaryDensity_le_power
    data wellFormed F G different exhaustive presentations swapped bond bondForm uniqueBond
    swappedSecondBond fixed_shape noEmpty schedule firstBond secondBond sameFirst exchanged
    hd he heSixtyFour upsilon hupsilon tau (|Real.log epsilon| ^ Cstar) 1 Q bound support
    omega0 fixed
  have coefficient :=
    OriginalCrossBottomNativeLogCoefficient.native_ball_sphere_coefficient_le_log
      omega0 tau he hlog Cstar upsilon
  refine le_trans ?_ coefficient
  simpa only [mul_one] using actual

end

end Boltzmann.Molecule.OriginalCrossTopNativeLogDensity
