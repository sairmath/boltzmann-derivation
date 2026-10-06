module

public import Boltzmann.Molecule.OriginalFreeUpsilonBoundarySourceGain
public import Boltzmann.Estimates.OriginalNonserialCCNativeLogCoefficient

/-!
# Original whole-source logarithmic gain for every printed exponent


Locked Proposition9.3(2), printed78--82, (9.23),(9.44)--(9.45),
and the constant convention printed14. The actual whole original joint
source is paired with the SAME measurable nonnegative ALL-fixed test,
which may be infinite. Its original raw Q and original support remain.
The geometric dimension-only threshold is intersected with the explicit
native-reference-sphere/layer-width logarithmic threshold BEFORE the
free real upsilon, original geometry, real Cstar and tests.
The actual coefficient eight and scalar fourth power are absorbed into
one additional REAL logarithmic power, with no rounding, sign restriction
on Cstar, fixed-end erasure or extra source/finite-mass hypothesis.
The existing scalar logarithmic theorem already accepts arbitrary upsilon.
This is a native boundary-pairing estimate, not an every-fixed physical
trace, arbitrary-measurable-input profile limit or full P9.3/Section6 result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalFreeUpsilonLogBoundarySourceGain

open MeasureTheory HardSphere
open scoped ENNReal

noncomputable section

/-- A scale fixed before the original geometry and tests gives the
coefficient-one logarithmic bound for the SAME normalized whole source. -/
theorem exists_positive_scale_log_boundary_source_le
    (d : ℕ) (hd : 2 ≤ d) (n0 : CollisionNormal d) (tau : PositiveLayerWidth) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)) →
      ∀ (data : MoleculeData) (_wellFormed : data.WellFormed)
        (F G : data.incidence.Atom) (_different : F ≠ G)
        (_exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (bond : data.incidence.Edge)
        (_bondForm : data.incidence.edgeForm bond = .bond)
        (_uniqueBond : ∀ edge : data.incidence.Edge,
          data.incidence.edgeForm edge = .bond → edge = bond)
        (_firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
        (_secondBond : (presentations G).topEdgeAtSlot 0 = bond)
        (_fixed_shape : ∀ edge : data.incidence.Edge,
          edge ∈ data.incidence.fixedEndEdges ↔
            edge = (presentations F).topEdgeAtSlot 0 ∨
            edge = (presentations G).bottomEdgeAtSlot 1)
        (_noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
        (schedule : data.incidence.Definition73AtomLinearization)
        (_hCF : data.incidence.atomKind F = .C) (_hCG : data.incidence.atomKind G = .C)
        (Cstar : ℝ)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
        (_hQ : Measurable Q) (_bound : ∀ originalState, Q originalState ≤ 1)
        (_support : ∀ originalState, Q originalState ≠ 0 →
          originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          (∀ edge : data.incidence.Edge,
            ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
          epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G| ∧
          (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
            edge ≠ edge' →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
            epsilon ^ upsilon ≤
              ‖(originalState.1 edge).2 - (originalState.1 edge').2‖))
        (H : Definition73FixedPhaseConfiguration d data.incidence → ℝ≥0∞)
        (_hH : Measurable H),
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          (∫⁻ raw, Q raw * H (definition73RestrictFixedPhase d data.incidence raw.1)
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ≤
          ENNReal.ofReal (epsilon ^ upsilon *
            |Real.log epsilon| ^ (4 * Cstar + 1)) *
            ∫⁻ fixed, H fixed
              ∂(volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
  obtain ⟨geometricScale, positive, atMostOne, sourceGain⟩ :=
    OriginalFreeUpsilonBoundarySourceGain.exists_positive_scale_boundary_source_le d hd
  let S := (volume : Measure (Submodule.span ℝ {(n0 : Velocity d)})ᗮ).toSphere Set.univ
  let K : ℝ := 128 * S.toReal ^ 2 * (tau.1 : ℝ) ^ 2
  let logarithmicScale := Real.exp (-(max 1 K))
  refine ⟨min geometricScale logarithmicScale,
    lt_min positive (Real.exp_pos _), (min_le_left _ _).trans atMostOne, ?_⟩
  intro epsilon he small upsilon hupsilon data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule hCF hCG
    Cstar Q hQ bound support H hH
  have geometricSmall : epsilon ≤ geometricScale := small.trans (min_le_left _ _)
  have logarithmicSmall : epsilon ≤ Real.exp (-(max 1 K)) :=
    small.trans (min_le_right _ _)
  have scalarSmall : epsilon ≤
      Real.exp (-(max 1 (128 * S.toReal * S.toReal * (tau.1 : ℝ) ^ 2))) := by
    simpa only [K, pow_two, mul_assoc] using logarithmicSmall
  have actual := sourceGain epsilon he geometricSmall upsilon hupsilon data wellFormed F G different
    exhaustive presentations bond bondForm uniqueBond firstBond secondBond fixed_shape
    noEmpty schedule hCF hCG tau (|Real.log epsilon| ^ Cstar) Q hQ bound support H hH n0
  have scalar := OriginalNonserialCCNativeLogCoefficient.native_two_sphere_coefficient_le_log
    n0 n0 tau he scalarSmall Cstar (upsilon)
  have coefficient :
      8 * ENNReal.ofReal (epsilon ^ upsilon) * S ^ 2 *
        ENNReal.ofReal (2 * |Real.log epsilon| ^ Cstar) ^ 4 *
        ENNReal.ofReal (tau.1 : ℝ) ^ 2 ≤
      ENNReal.ofReal (epsilon ^ upsilon *
        |Real.log epsilon| ^ (4 * Cstar + 1)) := by
    simpa only [pow_two, mul_assoc] using scalar
  exact actual.trans (mul_le_mul' coefficient le_rfl)

end

end Boltzmann.Molecule.OriginalFreeUpsilonLogBoundarySourceGain
