module

public import Boltzmann.HardSphere.AlexanderOriginalJacobianComposition
public import Boltzmann.HardSphere.AlexanderOriginalZeroChart
public import Boltzmann.HardSphere.AlexanderOriginalZeroRecognition
public import Boltzmann.HardSphere.AlexanderOriginalOneCollisionDerivative
public import Boltzmann.HardSphere.AlexanderOriginalChronologyRecognition

/-!
# Unit Jacobian along an actual nonsimultaneous original trajectory

Actual zero-collision and isolated one-collision intervals provide local
derivatives on the invariant exact original-existence domain. A supremum
argument composes these derivatives through the entire finite horizon.
At a collision supremum the argument crosses a genuine one-collision
cell; it never assumes that differentiability is closed under time limits.
Only the two observation endpoints are required to be contact-free.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

private def originalUnitJacobianAt {d N : ℕ} (ε : ℝ) (t : ℝ≥0)
    (Z : Boltzmann.Configuration d N) : Prop :=
  ∃ L : Boltzmann.Configuration d N →L[ℝ] Boltzmann.Configuration d N,
    HasFDerivWithinAt (alexanderOriginalFlow ε t) L
      {Y | OriginalDynamicsExistsAt ε Y} Z ∧ L.det = 1

private theorem reach_horizon_of_local_steps (P : ℝ≥0 → Prop) (T : ℝ≥0)
    (zero : P 0)
    (start : 0 < T → ∃ c : ℝ≥0, 0 < c ∧ c ≤ T ∧ P c)
    (cross : ∀ a : ℝ≥0, 0 < a → a ≤ T →
      ∃ b c : ℝ≥0, b < a ∧ a ≤ c ∧ c ≤ T ∧
        (a < T → a < c) ∧ ∀ s : ℝ≥0, b < s → s ≤ a → P s → P c) : P T := by
  by_cases hT : T = 0
  · simpa only [hT] using zero
  have positiveT : 0 < T := pos_iff_ne_zero.mpr hT
  let S : Set ℝ≥0 := {s | s ≤ T ∧ P s}
  have nonempty : S.Nonempty := ⟨0, zero_le, zero⟩
  have bounded : BddAbove S := ⟨T, fun _ hs => hs.1⟩
  let a : ℝ≥0 := sSup S
  have atMost : a ≤ T := csSup_le nonempty (fun _ hs => hs.1)
  have positive : 0 < a := by
    obtain ⟨c, hc, hcT, reached⟩ := start positiveT
    exact hc.trans_le (le_csSup bounded (show c ∈ S from ⟨hcT, reached⟩))
  obtain ⟨b, c, hba, hac, hcT, advance, transfer⟩ := cross a positive atMost
  obtain ⟨s, hs, hbs⟩ := exists_lt_of_lt_csSup nonempty hba
  have reached : P c := transfer s hbs (le_csSup bounded hs) hs.2
  have hca : c ≤ a := le_csSup bounded (show c ∈ S from ⟨hcT, reached⟩)
  have terminal : a = T := by
    apply le_antisymm atMost
    by_contra not_le
    exact (not_le_of_gt (advance (lt_of_not_ge not_le))) hca
  have equal : c = T := le_antisymm hcT (by simpa only [terminal] using hac)
  simpa only [equal] using reached

private theorem original_noCollision_of_dist_ne
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {a : ℝ≥0}
    (hε : 0 < ε) (noContact : ∀ i j : Fin N, dist (γ a i).1 (γ a j).1 ≠ ε) :
    ¬ OriginalCollisionAt ε γ a := by
  rintro ⟨i, j, ω, collision⟩
  exact noContact i j (contactAtNormal_dist hε.le collision.contact)

private theorem original_gap_of_noCollision
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {a b : ℝ≥0}
    (hab : a < b) (free : ∀ t ∈ Ioo a b, ¬ OriginalCollisionAt ε γ t) :
    OriginalCollisionFreeInterval ε γ a b :=
  ⟨hab, Set.disjoint_left.mpr fun t ht => free t ht⟩

private theorem unitJacobian_zero_step
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {a b : ℝ≥0} (gap : OriginalCollisionFreeInterval ε γ a b)
    (leftFree : ¬ OriginalCollisionAt ε γ a) (rightFree : ¬ OriginalCollisionAt ε γ b) :
    originalUnitJacobianAt ε (b - a) (γ a) := by
  have existsPath : OriginalDynamicsExistsAt ε (γ a) :=
    ⟨alexanderRawTrajectoryTimeShift γ a, original.timeShift a⟩
  have cell := original.mem_zeroChronologyDomain_of_collisionFree hε gap leftFree rightFree
  have derivative := alexanderOriginalFlow_zeroChronology_derivative_and_det hε existsPath cell
  exact ⟨_, derivative.1, derivative.2⟩

private theorem unitJacobian_one_step
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (noSimultaneous : NoSimultaneousCollisions ε γ)
    {a c b : ℝ≥0} (leftGap : OriginalCollisionFreeInterval ε γ a c)
    (rightGap : OriginalCollisionFreeInterval ε γ c b)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : OriginalCollisionAtPair ε γ c i j ω)
    (leftFree : ¬ OriginalCollisionAt ε γ a) (rightFree : ¬ OriginalCollisionAt ε γ b) :
    originalUnitJacobianAt ε (b - a) (γ a) := by
  have existsPath : OriginalDynamicsExistsAt ε (γ a) :=
    ⟨alexanderRawTrajectoryTimeShift γ a, original.timeShift a⟩
  have cell := original.mem_oneCollisionChronologyDomain_of_isolated_collision hε
    leftGap rightGap collision leftFree rightFree
    (fun _ _ _ other => noSimultaneous other collision)
  have derivative := alexanderOriginalFlow_oneCollision_derivative_data cell existsPath
  rw [← NNReal.coe_sub (leftGap.1.le.trans rightGap.1.le), Real.toNNReal_coe] at derivative
  exact ⟨_, derivative.1, derivative.2⟩

private theorem unitJacobian_advance
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {s c : ℝ≥0} (hsc : s ≤ c)
    (first : originalUnitJacobianAt ε s Z)
    (step : originalUnitJacobianAt ε (c - s) (γ s)) :
    originalUnitJacobianAt ε c Z := by
  have state : γ s = alexanderOriginalFlow ε s Z :=
    congrFun (original.eq_alexanderOriginalTrajectory hε) s
  rw [state] at step
  have composed := exists_unitJacobian_alexanderOriginalFlow_add hε s (c - s) Z first step
  simpa only [originalUnitJacobianAt, add_tsub_cancel_of_le hsc] using composed

/-- Every actual nonsimultaneous original trajectory has a unit-Jacobian
finite-time map on the exact original-existence source, provided the two
observation endpoints are collision-free. The collision cells, local
finiteness and all flow derivatives are proved, not supplied as premises.
No dimension restriction is needed for this conditional physical-path
statement; the AE existence theorem separately retains `2 ≤ d`. -/
theorem OriginalHardSphereTrajectory.exists_unitJacobian_originalFlow
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (noSimultaneous : NoSimultaneousCollisions ε γ) (T : ℝ≥0)
    (initialFree : ¬ OriginalCollisionAt ε γ 0)
    (terminalFree : ¬ OriginalCollisionAt ε γ T) :
    ∃ L : Boltzmann.Configuration d N →L[ℝ] Boltzmann.Configuration d N,
      HasFDerivWithinAt (alexanderOriginalFlow ε T) L
        {Y | OriginalDynamicsExistsAt ε Y} Z ∧ L.det = 1 := by
  let P : ℝ≥0 → Prop := fun s =>
    ¬ OriginalCollisionAt ε γ s ∧ originalUnitJacobianAt ε s Z
  have zero : P 0 := ⟨initialFree, exists_unitJacobian_alexanderOriginalFlow_zero ε Z⟩
  have start : 0 < T → ∃ c : ℝ≥0, 0 < c ∧ c ≤ T ∧ P c := by
    intro hT
    obtain ⟨b, hb, gap⟩ := original.exists_contactFree_right_interval hε 0
    obtain ⟨c, hc, hcUpper⟩ := exists_between (lt_min hT hb)
    have hcT : c ≤ T := (hcUpper.trans_le (min_le_left _ _)).le
    have hcb : c < b := hcUpper.trans_le (min_le_right _ _)
    have freeC := original_noCollision_of_dist_ne hε (gap c ⟨hc, hcb.le⟩)
    have actualGap : OriginalCollisionFreeInterval ε γ 0 c :=
      original_gap_of_noCollision hc (fun t ht => original_noCollision_of_dist_ne hε
        (gap t ⟨ht.1, ht.2.le.trans hcb.le⟩))
    refine ⟨c, hc, hcT, freeC, ?_⟩
    simpa only [tsub_zero, original.initial] using
      unitJacobian_zero_step original hε actualGap initialFree freeC
  have cross : ∀ a : ℝ≥0, 0 < a → a ≤ T →
      ∃ b c : ℝ≥0, b < a ∧ a ≤ c ∧ c ≤ T ∧
        (a < T → a < c) ∧ ∀ s : ℝ≥0, b < s → s ≤ a → P s → P c := by
    intro a ha haT
    obtain ⟨b, hba, left⟩ := original.exists_contactFree_left_interval hε ha
    obtain ⟨r, har, right⟩ := original.exists_contactFree_right_interval hε a
    by_cases collision : OriginalCollisionAt ε γ a
    · have haT' : a < T := lt_of_le_of_ne haT (by
        intro equal
        exact terminalFree (equal ▸ collision))
      obtain ⟨c, hac, hcUpper⟩ := exists_between (lt_min haT' har)
      have hcT : c ≤ T := (hcUpper.trans_le (min_le_left _ _)).le
      have hcr : c < r := hcUpper.trans_le (min_le_right _ _)
      have freeC := original_noCollision_of_dist_ne hε (right c ⟨hac, hcr.le⟩)
      refine ⟨b, c, hba, hac.le, hcT, fun _ => hac, ?_⟩
      intro s hbs hsa reached
      have hsa' : s < a := lt_of_le_of_ne hsa (by
        intro equal
        exact reached.1 (equal.symm ▸ collision))
      have leftGap : OriginalCollisionFreeInterval ε γ s a :=
        original_gap_of_noCollision hsa' (fun t ht => original_noCollision_of_dist_ne hε
          (left t ⟨hbs.trans ht.1, ht.2⟩))
      have rightGap : OriginalCollisionFreeInterval ε γ a c :=
        original_gap_of_noCollision hac (fun t ht => original_noCollision_of_dist_ne hε
          (right t ⟨ht.1, ht.2.le.trans hcr.le⟩))
      obtain ⟨i, j, ω, actual⟩ := collision
      exact ⟨freeC, unitJacobian_advance original hε (hsa.trans hac.le) reached.2
        (unitJacobian_one_step original hε noSimultaneous leftGap rightGap actual reached.1 freeC)⟩
    · have endChoice : ∃ c : ℝ≥0, a ≤ c ∧ c ≤ T ∧ c < r ∧
          (a < T → a < c) := by
        rcases lt_or_eq_of_le haT with before | rfl
        · obtain ⟨c, hac, hcUpper⟩ := exists_between (lt_min before har)
          exact ⟨c, hac.le, (hcUpper.trans_le (min_le_left _ _)).le,
            hcUpper.trans_le (min_le_right _ _), fun _ => hac⟩
        · exact ⟨a, le_rfl, le_rfl, har, fun impossible => (lt_irrefl _ impossible).elim⟩
      obtain ⟨c, hac, hcT, hcr, advance⟩ := endChoice
      have freeC : ¬ OriginalCollisionAt ε γ c := by
        rcases eq_or_lt_of_le hac with equal | after
        · simpa only [← equal] using collision
        · exact original_noCollision_of_dist_ne hε (right c ⟨after, hcr.le⟩)
      refine ⟨b, c, hba, hac, hcT, advance, ?_⟩
      intro s hbs hsa reached
      have hsc : s ≤ c := hsa.trans hac
      rcases lt_or_eq_of_le hsc with before | equal
      · have gap : OriginalCollisionFreeInterval ε γ s c := by
          apply original_gap_of_noCollision before
          intro t ht
          rcases lt_trichotomy t a with earlier | rfl | later
          · exact original_noCollision_of_dist_ne hε (left t ⟨hbs.trans ht.1, earlier⟩)
          · exact collision
          · exact original_noCollision_of_dist_ne hε (right t ⟨later, ht.2.le.trans hcr.le⟩)
        exact ⟨freeC, unitJacobian_advance original hε hsc reached.2
          (unitJacobian_zero_step original hε gap reached.1 freeC)⟩
      · simpa only [← equal] using reached
  exact (reach_horizon_of_local_steps P T zero start cross).2

end Boltzmann.HardSphere
