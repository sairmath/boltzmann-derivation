module

public import Boltzmann.Molecule.OriginalNonserialCCBoundedNativeDensity
public import Boltzmann.Estimates.OriginalNonserialCCNativeLogCoefficient

/-!
# A coefficient-one logarithmic bound for the actual original native density


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed pages 78--82,
(9.23) and Case 3, (9.42)--(9.45), with the constant convention on page 14.
The representative used here is the explicit four-inverse native density
of the actual associated-epsilon normalized original marginal. Its exact
measure and RN laws are inherited from the genuine bounded-density theorem,
not supplied as premises and not inferred from a numerical RN inequality.

The dimension-only density scale is intersected with the existing explicit
native two-sphere logarithmic scale. Reference normal and layer width are
fixed before this threshold; original geometry, real Cstar and the SAME
measurable unit-bounded raw Q come afterwards. The actual epsilon exponent
RawIncidence.upsilon d is unchanged and Cstar is not rounded.

The native representative is bounded at every fixed coordinate, while its
RN identification is native-volume AE. No physical prescribed-fiber law,
ambient essential-input transfer or full Proposition 9.3 claim is made.
No global L1, finite mass or additional source-law premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCLogNativeDensity

open MeasureTheory HardSphere
open OriginalNonserialCCBoundedNativeDensity
open scoped ENNReal

noncomputable section

/-- A scale chosen before the original geometry and cutoff exponent gives
an actual normalized native density with the coefficient-one printed log gain. -/
theorem exists_positive_scale_log_native_density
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
        (_hQ : Measurable Q) (_bound : ∀ state, Q state ≤ 1)
        (_support : ∀ state, Q state ≠ 0 →
          state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
          epsilon ^ RawIncidence.upsilon d ≤ |state.2 F - state.2 G| ∧
          (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
            edge ≠ edge' →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
            epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖)),
        let normalizedMarginal :=
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
            Measure.map
              (fun state => definition73RestrictFixedPhase d data.incidence state.1)
              ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity Q)
        let boundaryVolume :=
          (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
        ∃ rho : Definition73FixedPhaseConfiguration d data.incidence → ℝ≥0∞,
          Measurable rho ∧ normalizedMarginal = boundaryVolume.withDensity rho ∧
          normalizedMarginal.rnDeriv boundaryVolume =ᵐ[boundaryVolume] rho ∧
          ∀ fixed, rho fixed ≤ ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
            |Real.log epsilon| ^ (4 * Cstar + 1)) := by
  obtain ⟨_delta, _deltaPositive, _deltaSmall, densityScale, positive, atMostOne,
      density⟩ := exists_positive_scale_bounded_native_density d hd
  let S := (volume : Measure (Submodule.span ℝ {(n0 : Velocity d)})ᗮ).toSphere Set.univ
  let K : ℝ := 128 * S.toReal ^ 2 * (tau.1 : ℝ) ^ 2
  let logarithmicScale := Real.exp (-(max 1 K))
  refine ⟨min densityScale logarithmicScale,
    lt_min positive (Real.exp_pos _), (min_le_left _ _).trans atMostOne, ?_⟩
  intro epsilon he small data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule hCF hCG
    Cstar Q hQ bound support
  have densitySmall : epsilon ≤ densityScale := small.trans (min_le_left _ _)
  have logarithmicSmall : epsilon ≤ Real.exp (-(max 1 K)) :=
    small.trans (min_le_right _ _)
  have scalarSmall : epsilon ≤
      Real.exp (-(max 1 (128 * S.toReal * S.toReal * (tau.1 : ℝ) ^ 2))) := by
    simpa only [K, pow_two, mul_assoc] using logarithmicSmall
  obtain ⟨_inverse, _inverseReads, facts⟩ := density epsilon he densitySmall data
    wellFormed F G different exhaustive presentations bond bondForm uniqueBond firstBond
    secondBond fixed_shape noEmpty schedule hCF hCG (|Real.log epsilon| ^ Cstar) tau
    Q hQ bound support n0
  have scalar := OriginalNonserialCCNativeLogCoefficient.native_two_sphere_coefficient_le_log
    n0 n0 tau he scalarSmall Cstar (RawIncidence.upsilon d)
  have coefficient :
      8 * ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d) * S ^ 2 *
        ENNReal.ofReal (2 * |Real.log epsilon| ^ Cstar) ^ 4 *
        ENNReal.ofReal (tau.1 : ℝ) ^ 2 ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ (4 * Cstar + 1)) := by
    simpa only [pow_two, mul_assoc] using scalar
  refine ⟨_, facts.2.1, facts.2.2.1, facts.2.2.2.1, ?_⟩
  intro fixed
  exact (facts.2.2.2.2 fixed).trans coefficient

end

end Boltzmann.Molecule.OriginalNonserialCCLogNativeDensity
