module

public import Boltzmann.Molecule.OriginalNonserialCCJointWeightWindowBound
public import Boltzmann.Molecule.OriginalNonserialCCJointWeightJacobianBound
public import Boltzmann.Molecule.OriginalNonserialCCJointWeightClockGap
public import Boltzmann.Molecule.NativeWeightedTerminalPositionGain

/-!
# The normalized actual nonserial joint density has a pointwise window bound


The existing uniform_native_coefficient_le theorem is reused through its
public name. Its statement and proof are unchanged; the dependency's
only source change is private-to-public visibility, recorded separately.

Locked arXiv:2408.07818v3, Proposition 9.3(2), printed pages 78--82,
(9.23) and (9.45). The epsilon threshold comes from the actual residual
Jacobian bound before all original geometry, tests and native parameters.
The SAME raw test supplies the two original clock windows, scalar flux
cutoffs, speed gaps and original clock separation.

The bound is universal in the inverse selection and image set: neither
an inverse law nor measurability of those choices is assumed. Outside
the chosen image or at zero actual weight the density is zero, even if
an inverse scalar factor is infinite. Otherwise the actual Jacobian
bound gives two and the existing exact paper-exponent coefficient absorbs
the native clock and speed factors. Both original signed clocks and the
strict-positive/nonpositive raw branch are retained. This is a pointwise
estimate, not a source law or an every-prescribed physical-fiber claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCPointwiseDensityBound

open MeasureTheory HardSphere FixedTopContactSurface
open HardSphere.NativePositionResidualDerivative
open NativeTerminalPositionJointInverse OpposedCCJointPairSource
open OriginalNonserialCCRawHemispherePartition OriginalNonserialCCJointParameterSource
open OriginalNonserialCCJointWeightWindowBound OriginalNonserialCCJointWeightClockGap
open OriginalNonserialCCJointWeightJacobianBound
open scoped ENNReal

noncomputable section

/-- At a dimension-only positive scale, every chosen-image expression
of the actual joint density has the original clock-window gain. The
inverse selection and image set are arbitrary, with no supplied laws. -/
theorem exists_positive_scale_pointwise_density_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (data : MoleculeData) (wellFormed : data.WellFormed)
        (F G : data.incidence.Atom) (different : F ≠ G)
        (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (bond : data.incidence.Edge)
        (bondForm : data.incidence.edgeForm bond = .bond)
        (uniqueBond : ∀ edge : data.incidence.Edge,
          data.incidence.edgeForm edge = .bond → edge = bond)
        (_firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
        (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
        (_fixed_shape : ∀ edge : data.incidence.Edge,
          edge ∈ data.incidence.fixedEndEdges ↔
            edge = (presentations F).topEdgeAtSlot 0 ∨
            edge = (presentations G).bottomEdgeAtSlot 1)
        (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
        (schedule : data.incidence.Definition73AtomLinearization)
        (R : ℝ) (tau : PositiveLayerWidth)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
        (_bound : ∀ state, Q state ≤ 1)
        (_support : ∀ state, Q state ≠ 0 →
          state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ R) ∧
          epsilon ^ RawIncidence.upsilon d ≤ |state.2 F - state.2 G| ∧
          (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
            edge ≠ edge' →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
            epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖))
        (n0 : CollisionNormal d) (choice : Bool × Bool),
        let refF := if choice.1 then collisionNormalNeg n0 else n0
        let refG := if choice.2 then collisionNormalNeg n0 else n0
        let J := fun joints : ContactJoint d × ContactJoint d =>
          (rawHemisphereBranch data F G presentations bond n0 choice).indicator Q
            (terminalPairDecoder data wellFormed F G different exhaustive presentations
              bond bondForm uniqueBond secondBond noEmpty schedule joints)
        let W := parameterWeight epsilon n0 refF refG J
        let f := fun p : Parameters refF refG =>
          nativeResidualMap n0 refF refG epsilon p.2.1.1 p.2.1.2 p.1 (0, p.2.2.1)
            ((p.2.2.2.1 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
            ((p.2.2.2.2 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
        let gamma := epsilon ^ RawIncidence.upsilon d
        let c := ENNReal.ofReal (epsilon ^ (d - 1))
        let clockWindow : Set (ℝ × ℝ) := {times |
          times.1 ∈ Set.Icc
            ((((data.layers.atomLayer F).1 : ℝ) - 1) * (tau.1 : ℝ))
            (((data.layers.atomLayer F).1 : ℝ) * (tau.1 : ℝ)) ∧
          times.2 ∈ Set.Icc
            ((((data.layers.atomLayer G).1 : ℝ) - 1) * (tau.1 : ℝ))
            (((data.layers.atomLayer G).1 : ℝ) * (tau.1 : ℝ))}
        ∀ (I : Parameters refF refG × Position d → Velocity d)
          (B : Set (Parameters refF refG × Position d))
          (q : Parameters refF refG × Position d),
          c * B.indicator (fun r =>
            (ENNReal.ofReal (|r.1.2.1.2 - r.1.2.1.1| ^ d))⁻¹ *
              (ENNReal.ofReal |(fderiv ℝ (f r.1) (I r)).det|)⁻¹ * W (r.1, I r)) q ≤
            clockWindow.indicator (fun _ =>
              2 * ENNReal.ofReal gamma * ENNReal.ofReal (2 * R) ^ 4) q.1.2.1 := by
  classical
  obtain ⟨_, _, _, epsilon0, positive, atMostOne, jacobianBound⟩ :=
    exists_positive_scale_parameterWeight_jacobian_bound d
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule R tau
    Q bound support n0 choice
  let refF := if choice.1 then collisionNormalNeg n0 else n0
  let refG := if choice.2 then collisionNormalNeg n0 else n0
  let J := fun joints : ContactJoint d × ContactJoint d =>
    (rawHemisphereBranch data F G presentations bond n0 choice).indicator Q
      (terminalPairDecoder data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty schedule joints)
  let W := parameterWeight epsilon n0 refF refG J
  let f := fun p : Parameters refF refG =>
    nativeResidualMap n0 refF refG epsilon p.2.1.1 p.2.1.2 p.1 (0, p.2.2.1)
      ((p.2.2.2.1 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
      ((p.2.2.2.2 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
  let gamma := epsilon ^ RawIncidence.upsilon d
  let c := ENNReal.ofReal (epsilon ^ (d - 1))
  let clockWindow : Set (ℝ × ℝ) := {times |
    times.1 ∈ Set.Icc
      ((((data.layers.atomLayer F).1 : ℝ) - 1) * (tau.1 : ℝ))
      (((data.layers.atomLayer F).1 : ℝ) * (tau.1 : ℝ)) ∧
    times.2 ∈ Set.Icc
      ((((data.layers.atomLayer G).1 : ℝ) - 1) * (tau.1 : ℝ))
      (((data.layers.atomLayer G).1 : ℝ) * (tau.1 : ℝ))}
  change ∀ (I : Parameters refF refG × Position d → Velocity d)
    (B : Set (Parameters refF refG × Position d))
    (q : Parameters refF refG × Position d),
    c * B.indicator (fun r =>
      (ENNReal.ofReal (|r.1.2.1.2 - r.1.2.1.1| ^ d))⁻¹ *
        (ENNReal.ofReal |(fderiv ℝ (f r.1) (I r)).det|)⁻¹ * W (r.1, I r)) q ≤
      clockWindow.indicator (fun _ =>
        2 * ENNReal.ofReal gamma * ENNReal.ofReal (2 * R) ^ 4) q.1.2.1
  intro I B q
  by_cases inImage : q ∈ B
  · rw [Set.indicator_of_mem inImage]
    by_cases zeroWeight : W (q.1, I q) = 0
    · rw [zeroWeight, mul_zero, mul_zero]
      exact bot_le
    · have windowBound := parameterWeight_le_original_clock_window
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule he R tau Q bound support
        n0 choice q.1 (I q)
      change W (q.1, I q) ≤ clockWindow.indicator (fun _ =>
        ENNReal.ofReal (gamma⁻¹) ^ 2 * ENNReal.ofReal (2 * R) ^ 4) q.1.2.1 at windowBound
      have inWindow : q.1.2.1 ∈ clockWindow := by
        by_contra outside
        rw [Set.indicator_of_notMem outside] at windowBound
        exact zeroWeight (le_antisymm windowBound bot_le)
      rw [Set.indicator_of_mem inWindow] at windowBound ⊢
      have clockGap := parameterWeight_ne_zero_implies_original_clock_gap
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond noEmpty schedule epsilon Q
        (fun state h => (support state h).2.2.1) n0 choice q.1 (I q) zeroWeight
      have jacobian := jacobianBound epsilon he small data wellFormed F G different
        exhaustive presentations bond bondForm uniqueBond firstBond secondBond fixed_shape
        noEmpty schedule Q (fun state h => (support state h).2.2) n0 choice q.1 (I q) zeroWeight
      have inverseJacobian : (ENNReal.ofReal |(fderiv ℝ (f q.1) (I q)).det|)⁻¹ ≤ 2 :=
        jacobian.2
      let gapWeight := (ENNReal.ofReal (|q.1.2.1.2 - q.1.2.1.1| ^ d))⁻¹
      have scalar :=
        Boltzmann.Molecule.NativeWeightedTerminalPositionGain.uniform_native_coefficient_le
          hd he (small.trans atMostOne) q.1.2.1.1 q.1.2.1.2 clockGap
      have coefficient : c * (gapWeight * ENNReal.ofReal (gamma⁻¹) ^ 2) ≤
          ENNReal.ofReal gamma := by
        rw [pow_two]
        exact scalar
      calc
        c * (gapWeight * (ENNReal.ofReal |(fderiv ℝ (f q.1) (I q)).det|)⁻¹ * W (q.1, I q)) ≤
            c * (gapWeight * 2 *
              (ENNReal.ofReal (gamma⁻¹) ^ 2 * ENNReal.ofReal (2 * R) ^ 4)) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl inverseJacobian) windowBound)
        _ = 2 * (c * (gapWeight * ENNReal.ofReal (gamma⁻¹) ^ 2)) *
            ENNReal.ofReal (2 * R) ^ 4 := by ac_rfl
        _ ≤ 2 * ENNReal.ofReal gamma * ENNReal.ofReal (2 * R) ^ 4 :=
          mul_le_mul' (mul_le_mul' le_rfl coefficient) le_rfl
  · rw [Set.indicator_of_notMem inImage, mul_zero]
    exact bot_le

end

end Boltzmann.Molecule.OriginalNonserialCCPointwiseDensityBound
