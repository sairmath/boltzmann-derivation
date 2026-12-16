module

public import Boltzmann.HardSphere.BFKSubsystemFlight
public import Boltzmann.HardSphere.BFKSignedCollisionChain

/-!
# Physical extraction from an isolated finite-window subsystem

The only finiteness input is the actual internal event carrier, not a bound
or a restricted physical certificate. Subsequent consumers derive this
finiteness from the original trajectory's physical laws. Windows are order
connected, so closed, open and either half-open interval are covered without
changing endpoint conventions. Only cross-boundary collisions IN the chosen
window are excluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- Extract exactly the internal events, retaining absolute-time enumeration,
all incoming restricted phase states, physical labels, oriented normals and
an exact SIGNED real clock offset for the artificial affine extensions. -/
theorem exists_subsystemPhysicalPath {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (admissible : AdmissibleTrajectory ε γ) (free : FreeFlightTrajectory ε γ)
    (S : Finset (Fin N)) (W : Set ℝ≥0) (connected : OrdConnected W)
    (isolated : NoCrossBoundaryCollisions ε γ S W)
    (finite : (subsystemCollisionTimes ε γ S W).Finite)
    (nonempty : (subsystemCollisionTimes ε γ S W).Nonempty) :
    ∃ p : BFK.PhysicalFiniteTrajectory S.card d ε,
      p.collisionCount = (subsystemCollisionTimes ε γ S W).ncard ∧
      ∃ e : Fin p.collisionCount ≃ subsystemCollisionTimes ε γ S W,
        StrictMono (fun k => (e k).1) ∧
        ∃ offset : ℝ, ∀ k : Fin p.collisionCount,
          offset + (p.eventTime k : ℝ) = ((e k).1 : ℝ) ∧
          (∀ i, p.rawTrajectory (p.eventTime k) i = γ (e k).1 (subsystemLabel S i)) ∧
          CollisionAtPair ε γ (e k).1 (subsystemLabel S (p.first k))
            (subsystemLabel S (p.second k)) (p.normal k) := by
  classical
  let s := finite.toFinset
  have mem (t : ℝ≥0) : t ∈ s ↔ t ∈ subsystemCollisionTimes ε γ S W := finite.mem_toFinset
  have positive : 0 < s.card := by
    obtain ⟨t, event⟩ := nonempty
    exact Finset.card_pos.mpr ⟨t, (mem t).mpr event⟩
  let order : Fin s.card ↪o ℝ≥0 := s.orderEmbOfFin rfl
  let time : ℕ → ℝ≥0 := fun k => if hk : k < s.card then order ⟨k, hk⟩ else order ⟨0, positive⟩
  have time_eq (k : ℕ) (hk : k < s.card) : time k = order ⟨k, hk⟩ := by simp [time, hk]
  have member (k : ℕ) : time k ∈ subsystemCollisionTimes ε γ S W := by
    apply (mem _).mp
    by_cases hk : k < s.card
    · rw [time_eq k hk]
      exact s.orderEmbOfFin_mem rfl ⟨k, hk⟩
    · simp only [time, dite_eq_right hk]
      exact s.orderEmbOfFin_mem rfl ⟨0, positive⟩
  choose first second normal collision using fun k => (member k).2
  have gap (k : ℕ) (hk : k + 1 < s.card) (i : Fin S.card) :
      ParticleCollisionFreeInterval ε γ (subsystemLabel S i) (time k) (time (k + 1)) := by
    have hk0 : k < s.card := by omega
    have before : time k < time (k + 1) := by
      rw [time_eq k hk0, time_eq (k + 1) hk]
      exact order.strictMono (show (⟨k, hk0⟩ : Fin s.card) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
    refine ⟨before, Set.disjoint_left.mpr ?_⟩
    rintro t between ⟨j, ω, event⟩
    have inside : t ∈ W := connected.out (member k).1 (member (k + 1)).1
      ⟨between.1.le, between.2.le⟩
    have partner : j ∈ S := (isolated t inside _ _ _ event).mp (subsystemLabel_mem S i)
    obtain ⟨j', rfl⟩ := (mem_iff_exists_subsystemLabel S j).mp partner
    have internal : t ∈ s := (mem t).mpr ⟨inside, i, j', ω, event⟩
    have inRange : t ∈ Set.range order := by
      rw [show Set.range order = (s : Set ℝ≥0) from s.range_orderEmbOfFin rfl]
      exact internal
    obtain ⟨r, equal⟩ := inRange
    have left : (⟨k, hk0⟩ : Fin s.card) < r := by
      apply order.lt_iff_lt.mp
      rw [equal, ← time_eq k hk0]
      exact between.1
    have right : r < (⟨k + 1, hk⟩ : Fin s.card) := by
      apply order.lt_iff_lt.mp
      rw [equal, ← time_eq (k + 1) hk]
      exact between.2
    have : k < r.val := left
    have : r.val < k + 1 := right
    omega
  obtain ⟨p, count, data⟩ := BFK.exists_physicalCollisionChain_with_clock s.card positive
    (fun k => BFK.rawPositionVector (subsystemTrajectory S γ) (time k))
    (fun k => BFK.rawVelocityVector (subsystemTrajectory S γ) (time k))
    first second normal (fun k => (time k : ℝ))
    (fun k => (time (k + 1) : ℝ) - time k) (fun _ _ => rfl)
    (fun k hk => sub_pos.mpr (by exact_mod_cast (gap k hk (first k)).1))
    (fun k hk => subsystem_position_gap admissible free S (gap k hk))
    (fun k hk => subsystem_velocity_gap admissible free S (gap k hk) (collision k))
    (fun k _ equal => (collision k).precollisional.1 (congrArg (subsystemLabel S) equal))
    (fun k _ => (collision k).precollisional.2.1.2)
    (fun k _ => (collision k).precollisional.2.1.1)
    (fun k _ => (collision k).precollisional.2.2)
    (fun k _ => subsystem_collision_update_ne admissible S (collision k))
  let enumeration : Fin s.card ≃ subsystemCollisionTimes ε γ S W :=
    Equiv.ofBijective (fun k => ⟨order k, (mem _).mp (s.orderEmbOfFin_mem rfl k)⟩) ⟨by
      intro a b equal
      have values : order a = order b :=
        congrArg (fun t : subsystemCollisionTimes ε γ S W => (t : ℝ≥0)) equal
      exact order.injective values, by
      rintro ⟨t, event⟩
      have inRange : t ∈ Set.range order := by
        rw [show Set.range order = (s : Set ℝ≥0) from s.range_orderEmbOfFin rfl]
        exact (mem t).mpr event
      obtain ⟨k, equal⟩ := inRange
      exact ⟨k, Subtype.ext equal⟩⟩
  let e := (finCongr count).trans enumeration
  have e_time (k : Fin p.collisionCount) : (e k).1 = time k := by
    change order ⟨k.val, _⟩ = time k
    exact (time_eq k (by simpa only [← count] using k.isLt)).symm
  refine ⟨p, count.trans (Set.ncard_eq_toFinset_card _ finite).symm, e, ?_,
    (time 0 : ℝ) - 1, ?_⟩
  · intro a b before
    change order ((finCongr count) a) < order ((finCongr count) b)
    exact order.strictMono before
  · intro k
    have hk : (k : ℕ) < s.card := by simpa only [← count] using k.isLt
    obtain ⟨position, velocity, firstEq, secondEq, normalEq, clock⟩ := data k hk
    rw [e_time k]
    refine ⟨clock, ?_, ?_⟩
    · intro i
      rw [p.rawTrajectory_at_event, position, velocity]
      rfl
    · rw [firstEq, secondEq, normalEq]
      exact collision k

end Boltzmann.HardSphere
