module

public import Boltzmann.HardSphere.AlexanderMatchingCandidate
public import Boltzmann.HardSphere.AlexanderOneCollisionRawSmooth
public import Boltzmann.HardSphere.AlexanderOneCollisionSymmetries

/-!
# The ordinary matching backward-anchor test domain

The source carrier is the literal ordinary nonoverlap subtype. Every
distinct unselected pair must be strictly separated. At each selected
edge the actual speed square and discriminant must be positive, and one
of two strict-sign tests holds: incoming radial scalar with raw forward
root below the fixed offset, or outgoing scalar with raw reversed root
below that offset. There is deliberately no positive-root test; genuine
nondegenerate zero-root contact states remain eligible.

The backward anchor is an actual coordinate assembly. A selected label
on the incoming side has one backward free transport; on the outgoing
side it uses its edge's existing oneCollisionInverse coordinate. Unused
labels are transported once. The same map is defined on ordinary states
outside the test domain, without claiming physical meaning there.

Strict scalar signs select locally constant branches. Actual raw inverse
smoothness and reversal invariance of the speed square and discriminant
give continuity on the relatively open test domain. No physical-range,
gluing-invariance, reconstruction, quotient-image or homeomorphism result
is assumed or concluded. These analytic statements treat the fixed real
parameters explicitly; later physical uses must retain their positive
diameter and positive-offset hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped Topology

/-- The actual one-edge backward test, including zero roots. The
incoming and outgoing alternatives use the same radial scalar but the
literal forward and velocity-reversed smaller roots respectively. -/
def matchingBackwardAnchorEdgeDomain {d N : ℕ} (ε δ : ℝ) (i j : Fin N) :
    Set (Boltzmann.Configuration d N) :=
  {Z | 0 < ‖oneCollisionRelativeVelocity i j Z‖ ^ 2 ∧
    0 < affineCollisionDiscriminant ε (oneCollisionRelativePosition i j Z)
      (oneCollisionRelativeVelocity i j Z) ∧
    ((contactNormalVelocityScalar Z i j < 0 ∧ oneCollisionTime ε i j Z < δ) ∨
      (0 < contactNormalVelocityScalar Z i j ∧
        oneCollisionTime ε i j (reverseConfigurationVelocities Z) < δ))}

/-- The exact one-edge test is open, including its nondegenerate
zero-root points. Root continuity uses only its actual positive speed
square and discriminant, not membership in a positive-root domain. -/
theorem isOpen_matchingBackwardAnchorEdgeDomain {d N : ℕ}
    (ε δ : ℝ) (i j : Fin N) :
    IsOpen (matchingBackwardAnchorEdgeDomain (d := d) ε δ i j) := by
  have speed : Continuous (fun Z : Boltzmann.Configuration d N =>
      ‖oneCollisionRelativeVelocity i j Z‖ ^ 2) := by
    unfold oneCollisionRelativeVelocity
    fun_prop
  have discriminant : Continuous (fun Z : Boltzmann.Configuration d N =>
      affineCollisionDiscriminant ε (oneCollisionRelativePosition i j Z)
        (oneCollisionRelativeVelocity i j Z)) := by
    unfold affineCollisionDiscriminant oneCollisionRelativePosition oneCollisionRelativeVelocity
    fun_prop
  have scalar := continuous_contactNormalVelocityScalar (d := d) i j
  apply isOpen_iff_mem_nhds.mpr
  intro Z member
  have time : ContinuousAt (oneCollisionTime ε i j) Z :=
    (contDiffAt_oneCollisionTime ε i j Z member.1.ne' member.2.1.ne').continuousAt
  have reversedSpeed : ‖oneCollisionRelativeVelocity i j
      (reverseConfigurationVelocities Z)‖ ^ 2 ≠ 0 := by
    rw [oneCollisionRelativeSpeed_sq_reverse Z i j]
    exact member.1.ne'
  have reversedDiscriminant : affineCollisionDiscriminant ε
      (oneCollisionRelativePosition i j (reverseConfigurationVelocities Z))
      (oneCollisionRelativeVelocity i j (reverseConfigurationVelocities Z)) ≠ 0 := by
    rw [oneCollisionDiscriminant_reverse ε Z i j]
    exact member.2.1.ne'
  have reversedTime : ContinuousAt (fun W : Boltzmann.Configuration d N =>
      oneCollisionTime ε i j (reverseConfigurationVelocities W)) Z :=
    ((contDiffAt_oneCollisionTime ε i j (reverseConfigurationVelocities Z)
      reversedSpeed reversedDiscriminant).continuousAt).comp (x := Z)
        (contDiff_reverseConfigurationVelocities d N).continuous.continuousAt
  rcases member.2.2 with incoming | outgoing
  · filter_upwards [speed.continuousAt.eventually_const_lt member.1,
      discriminant.continuousAt.eventually_const_lt member.2.1,
      scalar.continuousAt.eventually_lt_const incoming.1,
      time.eventually_lt_const incoming.2] with W hspeed hdisc hscalar htime
    exact ⟨hspeed, hdisc, Or.inl ⟨hscalar, htime⟩⟩
  · filter_upwards [speed.continuousAt.eventually_const_lt member.1,
      discriminant.continuousAt.eventually_const_lt member.2.1,
      scalar.continuousAt.eventually_const_lt outgoing.1,
      reversedTime.eventually_lt_const outgoing.2] with W hspeed hdisc hscalar htime
    exact ⟨hspeed, hdisc, Or.inr ⟨hscalar, htime⟩⟩

/-- The literal ordinary backward-anchor test carrier `U0`: every
unselected distinct pair is strictly separated, and every selected edge
passes the actual two-sided raw-root test. Neither selected contact nor
a zero computed root is excluded. -/
def matchingBackwardAnchorTestDomain {d N m : ℕ} (ε δ : ℝ)
    (M : CollisionLabelMatching N m) : Set (AlexanderOrdinaryConfiguration d N ε) :=
  {z | (∀ i j : Fin N, i ≠ j → ¬ M.Selected i j →
      ε < dist (z.1.1 i).1 (z.1.1 j).1) ∧
    ∀ e, z.1.1 ∈ matchingBackwardAnchorEdgeDomain ε δ (M.left e) (M.right e)}

private theorem continuous_ordinaryAmbient {d N : ℕ} (ε : ℝ) :
    Continuous (fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1) :=
  continuous_subtype_val.comp continuous_subtype_val

private theorem continuous_ordinaryFreeTransport {d N : ℕ} (ε t : ℝ) :
    Continuous (fun z : AlexanderOrdinaryConfiguration d N ε =>
      configurationFreeTransport t z.1.1) := by
  have ambient : Continuous (configurationFreeTransport (d := d) (N := N) t) := by
    unfold configurationFreeTransport freeTransport
    fun_prop
  exact ambient.comp (continuous_ordinaryAmbient ε)

/-- `U0` is open relative to the actual ordinary configuration carrier,
including every admitted incoming or outgoing contact boundary point.
There is no quotient topology or open-image assertion in this theorem. -/
theorem isOpen_matchingBackwardAnchorTestDomain {d N m : ℕ}
    (ε δ : ℝ) (M : CollisionLabelMatching N m) :
    IsOpen (matchingBackwardAnchorTestDomain (d := d) ε δ M) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z member
  have allEdges : ∀ᶠ w : AlexanderOrdinaryConfiguration d N ε in 𝓝 z,
      ∀ e, w.1.1 ∈ matchingBackwardAnchorEdgeDomain ε δ (M.left e) (M.right e) := by
    apply Filter.eventually_all.mpr
    intro e
    exact ((isOpen_matchingBackwardAnchorEdgeDomain ε δ (M.left e) (M.right e)).preimage
      (continuous_ordinaryAmbient ε)).mem_nhds (member.2 e)
  have onePair : ∀ i j : Fin N,
      ∀ᶠ w : AlexanderOrdinaryConfiguration d N ε in 𝓝 z,
        i ≠ j → ¬ M.Selected i j → ε < dist (w.1.1 i).1 (w.1.1 j).1 := by
    intro i j
    by_cases distinct : i ≠ j
    · by_cases other : ¬ M.Selected i j
      · have distance : Continuous (fun w : AlexanderOrdinaryConfiguration d N ε =>
            dist (w.1.1 i).1 (w.1.1 j).1) := by
          have ambient : Continuous (fun Z : Boltzmann.Configuration d N =>
              dist (Z i).1 (Z j).1) := by fun_prop
          exact ambient.comp (continuous_ordinaryAmbient ε)
        exact (distance.continuousAt.eventually_const_lt (member.1 i j distinct other)).mono
          (fun _ separated _ _ => separated)
      · exact Filter.Eventually.of_forall fun _ _ notSelected => (other notSelected).elim
    · exact Filter.Eventually.of_forall fun _ notEqual _ => (distinct notEqual).elim
  have allOtherPairs : ∀ᶠ w : AlexanderOrdinaryConfiguration d N ε in 𝓝 z,
      ∀ i j : Fin N, i ≠ j → ¬ M.Selected i j →
        ε < dist (w.1.1 i).1 (w.1.1 j).1 :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (onePair i)
  filter_upwards [allOtherPairs, allEdges] with w separated edges
  exact ⟨separated, edges⟩

/-- The literal matching backward anchor `Hδ`. Each label selects at
most one true edge by endpoint injectivity. On the incoming side it is
freely transported backward; otherwise its coordinate is taken from
the existing raw one-collision inverse. Unused labels drift only once. -/
def matchingBackwardAnchor {d N m : ℕ} (ε δ : ℝ) (M : CollisionLabelMatching N m)
    (z : AlexanderOrdinaryConfiguration d N ε) : Boltzmann.Configuration d N := by
  classical
  exact fun k => if hasEdge : ∃ e, M.Contains e k then
      (if contactNormalVelocityScalar z.1.1 (M.left (Classical.choose hasEdge))
            (M.right (Classical.choose hasEdge)) < 0 then
        configurationFreeTransport (-δ) z.1.1
      else oneCollisionInverse ε δ (M.left (Classical.choose hasEdge))
        (M.right (Classical.choose hasEdge)) z.1.1) k
    else configurationFreeTransport (-δ) z.1.1 k

/-- A selected label uses exactly its own edge's sign-selected raw
backward branch. No ordering of edges or collision roots is introduced. -/
theorem matchingBackwardAnchor_apply_of_contains {d N m : ℕ}
    (ε δ : ℝ) (M : CollisionLabelMatching N m)
    (z : AlexanderOrdinaryConfiguration d N ε)
    (e : Fin m) (k : Fin N) (contains : M.Contains e k) :
    matchingBackwardAnchor ε δ M z k =
      (if contactNormalVelocityScalar z.1.1 (M.left e) (M.right e) < 0 then
        configurationFreeTransport (-δ) z.1.1
      else oneCollisionInverse ε δ (M.left e) (M.right e) z.1.1) k := by
  classical
  have hasEdge : ∃ f, M.Contains f k := ⟨e, contains⟩
  unfold matchingBackwardAnchor
  rw [dite_eq_left hasEdge]
  have same : Classical.choose hasEdge = e :=
    M.contains_unique (Classical.choose_spec hasEdge) contains
  rw [same]

/-- An unused particle has one backward free flight on the same clock. -/
theorem matchingBackwardAnchor_apply_unused {d N m : ℕ}
    (ε δ : ℝ) (M : CollisionLabelMatching N m)
    (z : AlexanderOrdinaryConfiguration d N ε)
    (k : Fin N) (unused : ∀ e, ¬ M.Contains e k) :
    matchingBackwardAnchor ε δ M z k = configurationFreeTransport (-δ) z.1.1 k := by
  classical
  have noEdge : ¬ ∃ e, M.Contains e k := not_exists.mpr unused
  simp only [matchingBackwardAnchor, dite_eq_right noEdge]

/-- Empty matching gives the actual single free backward transport;
its test domain still retains all distinct-pair strict separation. -/
theorem matchingBackwardAnchor_empty {d N : ℕ}
    (ε δ : ℝ) (M : CollisionLabelMatching N 0)
    (z : AlexanderOrdinaryConfiguration d N ε) :
    matchingBackwardAnchor ε δ M z = configurationFreeTransport (-δ) z.1.1 := by
  funext k
  apply matchingBackwardAnchor_apply_unused
  intro e
  exact Fin.elim0 e

private theorem continuousAt_backwardAnchorEdge
    {d N : ℕ} {ε δ : ℝ} (i j : Fin N)
    (z : AlexanderOrdinaryConfiguration d N ε)
    (member : z.1.1 ∈ matchingBackwardAnchorEdgeDomain ε δ i j) :
    ContinuousAt (fun w : AlexanderOrdinaryConfiguration d N ε =>
      if contactNormalVelocityScalar w.1.1 i j < 0 then
        configurationFreeTransport (-δ) w.1.1
      else oneCollisionInverse ε δ i j w.1.1) z := by
  have scalar : Continuous (fun w : AlexanderOrdinaryConfiguration d N ε =>
      contactNormalVelocityScalar w.1.1 i j) :=
    (continuous_contactNormalVelocityScalar i j).comp (continuous_ordinaryAmbient ε)
  rcases member.2.2 with incoming | outgoing
  · have free : Continuous (fun w : AlexanderOrdinaryConfiguration d N ε =>
        configurationFreeTransport (-δ) w.1.1) := continuous_ordinaryFreeTransport ε (-δ)
    apply free.continuousAt.congr_of_eventuallyEq
    filter_upwards [scalar.continuousAt.eventually_lt_const incoming.1] with w negative
    exact ite_eq_left negative
  · have reversedSpeed : ‖oneCollisionRelativeVelocity i j
        (reverseConfigurationVelocities z.1.1)‖ ^ 2 ≠ 0 := by
      rw [oneCollisionRelativeSpeed_sq_reverse z.1.1 i j]
      exact member.1.ne'
    have reversedDiscriminant : affineCollisionDiscriminant ε
        (oneCollisionRelativePosition i j (reverseConfigurationVelocities z.1.1))
        (oneCollisionRelativeVelocity i j (reverseConfigurationVelocities z.1.1)) ≠ 0 := by
      rw [oneCollisionDiscriminant_reverse ε z.1.1 i j]
      exact member.2.1.ne'
    have inverse : ContinuousAt (fun w : AlexanderOrdinaryConfiguration d N ε =>
        oneCollisionInverse ε δ i j w.1.1) z :=
      ((contDiffAt_oneCollisionInverse ε δ i j z.1.1 reversedSpeed
        reversedDiscriminant).continuousAt).comp (x := z)
          (f := fun w : AlexanderOrdinaryConfiguration d N ε => w.1.1)
          (g := oneCollisionInverse ε δ i j)
          (continuous_ordinaryAmbient ε).continuousAt
    apply inverse.congr_of_eventuallyEq
    filter_upwards [scalar.continuousAt.eventually_const_lt outgoing.1] with w positive
    exact ite_eq_right (not_lt_of_ge positive.le)

/-- The actual coordinate backward anchor is continuous at every point
of `U0`, in the ordinary representative topology. Strict scalar signs
make each chosen branch locally constant; zero roots cause no exception
to the proved raw inverse continuity. -/
theorem continuousAt_matchingBackwardAnchor_of_mem
    {d N m : ℕ} {ε δ : ℝ} (M : CollisionLabelMatching N m)
    (z : AlexanderOrdinaryConfiguration d N ε)
    (member : z ∈ matchingBackwardAnchorTestDomain ε δ M) :
    ContinuousAt (matchingBackwardAnchor ε δ M) z := by
  apply continuousAt_pi.mpr
  intro k
  by_cases hasEdge : ∃ e, M.Contains e k
  · obtain ⟨e, contains⟩ := hasEdge
    have formula : (fun w : AlexanderOrdinaryConfiguration d N ε =>
        matchingBackwardAnchor ε δ M w k) =
        (fun w => (if contactNormalVelocityScalar w.1.1 (M.left e) (M.right e) < 0 then
          configurationFreeTransport (-δ) w.1.1
        else oneCollisionInverse ε δ (M.left e) (M.right e) w.1.1) k) := by
      funext w
      exact matchingBackwardAnchor_apply_of_contains ε δ M w e k contains
    rw [formula]
    exact (continuous_apply k).continuousAt.comp (x := z)
      (continuousAt_backwardAnchorEdge (M.left e) (M.right e) z (member.2 e))
  · have unused := not_exists.mp hasEdge
    have formula : (fun w : AlexanderOrdinaryConfiguration d N ε =>
        matchingBackwardAnchor ε δ M w k) =
        (fun w => configurationFreeTransport (-δ) w.1.1 k) := by
      funext w
      exact matchingBackwardAnchor_apply_unused ε δ M w k unused
    rw [formula]
    exact ((continuous_apply k).comp (continuous_ordinaryFreeTransport ε (-δ))).continuousAt

/-- Continuity of the literal backward anchor on its exact relatively
open test domain. No physical range or quotient-invariance field is used. -/
theorem continuousOn_matchingBackwardAnchor {d N m : ℕ}
    (ε δ : ℝ) (M : CollisionLabelMatching N m) :
    ContinuousOn (matchingBackwardAnchor (d := d) ε δ M)
      (matchingBackwardAnchorTestDomain ε δ M) := by
  intro z member
  exact (continuousAt_matchingBackwardAnchor_of_mem M z member).continuousWithinAt

end Boltzmann.HardSphere
