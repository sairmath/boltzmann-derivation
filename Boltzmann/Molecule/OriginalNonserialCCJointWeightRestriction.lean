module

public import Boltzmann.Molecule.OriginalNonserialCCJointParameterSource
public import Boltzmann.Molecule.OriginalNonserialCCJointDomainSupport
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Exact separated-domain restriction of the original nonserial joint weight


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, (9.42)--(9.45), using the original lower gaps in (9.23).
The epsilon threshold precedes all original geometry and tests. The SAME
original raw branch, complete terminal decoder and two scalar fluxes are
retained in the actual parameterWeight of the original source packing.

Outside the literal separated domain, every scalar-flux instance of the
raw branch test is zero by the proved original-support membership theorem.
Only then are the two flux integrals evaluated. Thus this is a pointwise
identity, including zero or infinite weights, not a restriction of an
ambient almost-everywhere assertion to a singular carrier.

The weighted-measure equality holds for any measure on the actual joint
parameter/shared-velocity carrier. No measurability, unit bound or finite
mass of Q is required. No density formula or physical prescribed-fiber
claim is made, and the native dimension-two sphere carriers are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCJointWeightRestriction

open MeasureTheory HardSphere NativeEquatorHemispherePartition FixedTopContactSurface
open NativeTerminalPositionJointInverse NativeTwoPartnerFixedFrameSource
open OpposedCCJointPairSource OriginalNonserialCCRawHemispherePartition
open OriginalNonserialCCJointParameterSource OriginalNonserialCCJointDomainSupport
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 800000 in
/-- The actual original scalar-flux-integrated weight is unchanged by the
joint separated-domain indicator, hence also by restriction of any base
measure to that domain. Only original lower-gap support is assumed. -/
theorem exists_positive_scale_parameterWeight_eq_indicator
    (d : ℕ) (delta : ℝ) (hdelta : 0 < delta) :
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
            (terminalPairDecoder data wellFormed F G different exhaustive
              presentations bond bondForm uniqueBond secondBond noEmpty schedule joints)
        let W := parameterWeight epsilon n0 refF refG J
        let A := separatedDomain epsilon (epsilon ^ RawIncidence.upsilon d)
          delta refF refG
        W = A.indicator W ∧
          ∀ μ : Measure (Parameters refF refG × Velocity d),
            μ.withDensity W = (μ.restrict A).withDensity W := by
  classical
  obtain ⟨epsilon0, positive, atMostOne, supportMembership⟩ :=
    exists_positive_scale_raw_branch_mem_separatedDomain d delta hdelta
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule Q support
    n0 choice
  let refF := if choice.1 then collisionNormalNeg n0 else n0
  let refG := if choice.2 then collisionNormalNeg n0 else n0
  let J := fun joints : ContactJoint d × ContactJoint d =>
    (rawHemisphereBranch data F G presentations bond n0 choice).indicator Q
      (terminalPairDecoder data wellFormed F G different exhaustive
        presentations bond bondForm uniqueBond secondBond noEmpty schedule joints)
  let W := parameterWeight epsilon n0 refF refG J
  let A := separatedDomain epsilon (epsilon ^ RawIncidence.upsilon d) delta refF refG
  change W = A.indicator W ∧
    ∀ μ : Measure (Parameters refF refG × Velocity d),
      μ.withDensity W = (μ.restrict A).withDensity W
  have offDomain (q : Parameters refF refG × Velocity d) (outside : q ∉ A) :
      W q = 0 := by
    have zeroTest (a b : ℝ) :
        J (fixedFrameJoints epsilon n0 refF refG
          (q.1.1, q.1.2.1, (q.2 - q.1.1.2, q.1.2.2.1 - q.2),
            q.1.2.2.2, (a, b))) = 0 := by
      by_contra nonzero
      have member := supportMembership epsilon he small data wellFormed F G different
        exhaustive presentations bond bondForm uniqueBond firstBond secondBond fixed_shape
        noEmpty schedule Q support n0 choice q.1.1 q.1.2.1.1 q.1.2.1.2 q.2
        q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 a b nonzero
      exact outside member
    change ENNReal.ofReal (‖q.2 - q.1.1.2‖⁻¹) *
      ENNReal.ofReal (‖q.1.2.2.1 - q.2‖⁻¹) *
        (∫⁻ a : ℝ, ∫⁻ b : ℝ, ENNReal.ofReal a * ENNReal.ofReal b *
          J (fixedFrameJoints epsilon n0 refF refG
            (q.1.1, q.1.2.1, (q.2 - q.1.1.2, q.1.2.2.1 - q.2),
              q.1.2.2.2, (a, b))) ∂(volume : Measure ℝ) ∂(volume : Measure ℝ)) = 0
    simp only [zeroTest, mul_zero, lintegral_zero]
  have indicatorEq : W = A.indicator W := by
    funext q
    by_cases member : q ∈ A
    · exact (Set.indicator_of_mem member W).symm
    · rw [Set.indicator_of_notMem member W, offDomain q member]
  refine ⟨indicatorEq, ?_⟩
  intro μ
  calc
    μ.withDensity W = μ.withDensity (A.indicator W) :=
      congrArg (fun f => μ.withDensity f) indicatorEq
    _ = (μ.restrict A).withDensity W :=
      withDensity_indicator
        (measurableSet_separatedDomain epsilon (epsilon ^ RawIncidence.upsilon d)
          delta refF refG) W

end

end Boltzmann.Molecule.OriginalNonserialCCJointWeightRestriction
