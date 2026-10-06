module

public import Boltzmann.Molecule.OriginalNonserialCCBoundarySourceGain
public import Boltzmann.Estimates.OriginalNonserialCCNativeLogCoefficient

/-!
# The original nonserial C/C logarithmic boundary-source gain


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 78--82, (9.23), (9.44)--(9.45), and the constant convention on
page 14. The actual whole normalized scheduled source is paired with
the SAME measurable nonnegative ALL-fixed test. The original raw Q is
bounded by one and retains its original time domain, all-edge velocity
cutoff and distinct-incident-edge separations.

The dimension-only geometric scale is intersected with the explicit
logarithmic scale from the fixed native reference sphere and layer width.
Both scales precede all original geometry, the real cutoff exponent and
the tests. The literal coefficient eight is absorbed into one additional
logarithmic power, with no rounding of Cstar or change to actual upsilon.

The boundary test and its integral may be infinite. No branch bound,
source identity, transformed support, L1 or finite-mass premise is added.
This is a native boundary-pairing estimate, not a physical fixed-fiber
identity or the full arbitrary-input assertion of Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCLogBoundarySourceGain

open MeasureTheory HardSphere
open scoped ENNReal

noncomputable section

/-- A scale fixed before the original geometry and tests gives the
coefficient-one logarithmic bound for the SAME normalized whole source. -/
theorem exists_positive_scale_log_boundary_source_le
    (d : ℕ) (hd : 2 ≤ d) (n0 : CollisionNormal d) (tau : PositiveLayerWidth) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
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
          epsilon ^ RawIncidence.upsilon d ≤ |originalState.2 F - originalState.2 G| ∧
          (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
            edge ≠ edge' →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
            epsilon ^ RawIncidence.upsilon d ≤
              ‖(originalState.1 edge).2 - (originalState.1 edge').2‖))
        (H : Definition73FixedPhaseConfiguration d data.incidence → ℝ≥0∞)
        (_hH : Measurable H),
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          (∫⁻ raw, Q raw * H (definition73RestrictFixedPhase d data.incidence raw.1)
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ≤
          ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
            |Real.log epsilon| ^ (4 * Cstar + 1)) *
            ∫⁻ fixed, H fixed
              ∂(volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
  obtain ⟨geometricScale, positive, atMostOne, sourceGain⟩ :=
    OriginalNonserialCCBoundarySourceGain.exists_positive_scale_boundary_source_le d hd
  let S := (volume : Measure (Submodule.span ℝ {(n0 : Velocity d)})ᗮ).toSphere Set.univ
  let K : ℝ := 128 * S.toReal ^ 2 * (tau.1 : ℝ) ^ 2
  let logarithmicScale := Real.exp (-(max 1 K))
  refine ⟨min geometricScale logarithmicScale,
    lt_min positive (Real.exp_pos _), (min_le_left _ _).trans atMostOne, ?_⟩
  intro epsilon he small data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule hCF hCG
    Cstar Q hQ bound support H hH
  have geometricSmall : epsilon ≤ geometricScale := small.trans (min_le_left _ _)
  have logarithmicSmall : epsilon ≤ Real.exp (-(max 1 K)) :=
    small.trans (min_le_right _ _)
  have scalarSmall : epsilon ≤
      Real.exp (-(max 1 (128 * S.toReal * S.toReal * (tau.1 : ℝ) ^ 2))) := by
    simpa only [K, pow_two, mul_assoc] using logarithmicSmall
  have actual := sourceGain epsilon he geometricSmall data wellFormed F G different
    exhaustive presentations bond bondForm uniqueBond firstBond secondBond fixed_shape
    noEmpty schedule hCF hCG tau (|Real.log epsilon| ^ Cstar) Q hQ bound support H hH n0
  have scalar := OriginalNonserialCCNativeLogCoefficient.native_two_sphere_coefficient_le_log
    n0 n0 tau he scalarSmall Cstar (RawIncidence.upsilon d)
  have coefficient :
      8 * ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d) * S ^ 2 *
        ENNReal.ofReal (2 * |Real.log epsilon| ^ Cstar) ^ 4 *
        ENNReal.ofReal (tau.1 : ℝ) ^ 2 ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ (4 * Cstar + 1)) := by
    simpa only [pow_two, mul_assoc] using scalar
  exact actual.trans (mul_le_mul' coefficient le_rfl)

end

end Boltzmann.Molecule.OriginalNonserialCCLogBoundarySourceGain
