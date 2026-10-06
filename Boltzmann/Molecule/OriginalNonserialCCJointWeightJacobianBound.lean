module

public import Boltzmann.Molecule.OriginalNonserialCCJointWeightRestriction
public import Boltzmann.HardSphere.NativePositionResidualJacobian

/-!
# Actual residual Jacobian control on the nonzero original joint weight


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, the Jacobian step following (9.45), with the original
lower gaps in (9.23). The actual determinant tolerance is chosen from
the proved native residual estimate. The epsilon scale is then chosen
by the original weight-restriction theorem at that EXACT tolerance.
It is not identified with the separate joint-density tolerance.

Nonzero scalar-flux-integrated weight implies membership in the literal
separated domain by the pointwise indicator identity. No inference from
a nonzero integral to a chosen integrand, nor any ambient AE restriction,
is used. Original support supplies the two speed gaps and the selected
hemispheres; native sphere parameters supply the unit reference vectors.

The SAME complete raw test, both signed clocks and actual partial residual
Jacobian are retained. No measurability, unit bound, finite weight, supplied
transformed gap or source law is assumed. The inverse-Jacobian factor two
is explicit, not silently absorbed into a gain or normalization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCJointWeightJacobianBound

open HardSphere NativeEquatorHemispherePartition FixedTopContactSurface
open HardSphere.NativePositionResidualDerivative HardSphere.NativePositionResidualJacobian
open NativeTerminalPositionJointInverse OpposedCCJointPairSource
open OriginalNonserialCCRawHemispherePartition OriginalNonserialCCJointParameterSource
open OriginalNonserialCCJointWeightRestriction
open scoped ENNReal

noncomputable section

/-- At one dimension-only epsilon scale, every nonzero actual original
joint weight has absolute residual determinant at least one half and
inverse ENNReal Jacobian at most two. The tolerance is the actual
Jacobian provider's tolerance, used unchanged in the support restriction. -/
theorem exists_positive_scale_parameterWeight_jacobian_bound (d : ℕ) :
    ∃ deltaJ : ℝ, 0 < deltaJ ∧ deltaJ ≤ 1 / 2 ∧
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
          (noEmpty : ∀ edge : data.incidence.Edge,
            data.incidence.edgeForm edge ≠ .emptyEnd)
          (schedule : data.incidence.Definition73AtomLinearization)
          (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
          (_support : ∀ originalState, Q originalState ≠ 0 →
            epsilon ^ RawIncidence.upsilon d ≤ |originalState.2 F - originalState.2 G| ∧
            (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
              edge ≠ edge' →
              (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
              (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
              epsilon ^ RawIncidence.upsilon d ≤
                ‖(originalState.1 edge).2 - (originalState.1 edge').2‖))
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
          ∀ (p : Parameters refF refG) (v : Velocity d), W (p, v) ≠ 0 →
            (1 / 2 : ℝ) ≤ |(fderiv ℝ (f p) v).det| ∧
              (ENNReal.ofReal |(fderiv ℝ (f p) v).det|)⁻¹ ≤ 2 := by
  classical
  obtain ⟨deltaJ, deltaPositive, deltaSmall, jacobianBound⟩ :=
    exists_positive_threshold_abs_det_nativeResidualMap_ge_half d
  obtain ⟨epsilon0, epsilonPositive, epsilonSmall, restriction⟩ :=
    exists_positive_scale_parameterWeight_eq_indicator d deltaJ deltaPositive
  refine ⟨deltaJ, deltaPositive, deltaSmall, epsilon0, epsilonPositive, epsilonSmall, ?_⟩
  intro epsilon he small data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule Q support n0 choice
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
  let A := separatedDomain epsilon gamma deltaJ refF refG
  have indicatorEq : W = A.indicator W :=
    (restriction epsilon he small data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule Q support
      n0 choice).1
  change ∀ (p : Parameters refF refG) (v : Velocity d), W (p, v) ≠ 0 →
    (1 / 2 : ℝ) ≤ |(fderiv ℝ (f p) v).det| ∧
      (ENNReal.ofReal |(fderiv ℝ (f p) v).det|)⁻¹ ≤ 2
  intro p v nonzero
  have member : (p, v) ∈ A := by
    by_contra outside
    have zero : W (p, v) = 0 :=
      (congrFun indicatorEq (p, v)).trans (Set.indicator_of_notMem outside W)
    exact nonzero zero
  change p.2.1.2 - p.2.1.1 ≠ 0 ∧
    |epsilon / (p.2.1.2 - p.2.1.1)| * (16 / gamma + 16 / gamma) ≤ deltaJ ∧
    gamma ≤ ‖v - p.1.2‖ ∧ gamma ≤ ‖p.2.2.1 - v‖ ∧
    inner ℝ (refF : Velocity d) (v - p.1.2) ≤ 0 ∧
    inner ℝ (refG : Velocity d) (p.2.2.1 - v) ≤ 0 at member
  rcases member with ⟨_, coarseBound, firstGap, secondGap, hemF, hemG⟩
  have gammaPositive : 0 < gamma := Real.rpow_pos_of_pos he _
  have firstNonzero : v - p.1.2 ≠ 0 := norm_pos_iff.mp (gammaPositive.trans_le firstGap)
  have secondNonzero : p.2.2.1 - v ≠ 0 := norm_pos_iff.mp (gammaPositive.trans_le secondGap)
  have firstReciprocal : 16 / ‖v - p.1.2‖ ≤ 16 / gamma :=
    div_le_div_of_nonneg_left (by norm_num) gammaPositive firstGap
  have secondReciprocal : 16 / ‖p.2.2.1 - v‖ ≤ 16 / gamma :=
    div_le_div_of_nonneg_left (by norm_num) gammaPositive secondGap
  have coefficientSmall : |epsilon / (p.2.1.2 - p.2.1.1)| *
      (16 / ‖v - p.1.2‖ + 16 / ‖p.2.2.1 - v‖) ≤ deltaJ :=
    (mul_le_mul_of_nonneg_left (add_le_add firstReciprocal secondReciprocal)
      (abs_nonneg _)).trans coarseBound
  have lower : (1 / 2 : ℝ) ≤ |(fderiv ℝ (f p) v).det| :=
    jacobianBound n0 refF refG epsilon p.2.1.1 p.2.1.2 p.1 (0, p.2.2.1)
      p.2.2.2.1 p.2.2.2.2 v firstNonzero secondNonzero hemF hemG coefficientSmall
  refine ⟨lower, ?_⟩
  calc
    (ENNReal.ofReal |(fderiv ℝ (f p) v).det|)⁻¹ ≤
        (ENNReal.ofReal (1 / 2 : ℝ))⁻¹ :=
      ENNReal.inv_le_inv' (ENNReal.ofReal_le_ofReal lower)
    _ = ENNReal.ofReal ((1 / 2 : ℝ)⁻¹) :=
      (ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).symm
    _ = 2 := by norm_num

end

end Boltzmann.Molecule.OriginalNonserialCCJointWeightJacobianBound
