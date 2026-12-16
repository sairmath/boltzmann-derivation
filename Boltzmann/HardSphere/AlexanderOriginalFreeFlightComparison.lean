module

public import Boltzmann.HardSphere.AlexanderOriginalFinitePrefix
public import Boltzmann.HardSphere.BFKOriginalLocalFiniteness

/-!
# Contact-free comparison with an actual finite original prefix

A geometric affine prescription is compared with the given actual original
trajectory by minimizing its source-proved-finite actual collision carrier.
No freely continued comparison path is certified as a global original.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped NNReal Topology

/-- A contact-free affine prescription with actual outgoing data determines
the actual original path on a finite prefix. The hypotheses about the
prescription are only geometric; actual collision-freeness is the result,
proved by minimizing the source-proved-finite actual event carrier.
The right endpoint may itself be an event and is retained as incoming. -/
theorem OriginalHardSphereTrajectory.collisionFree_and_affine_of_geometric_freeFlight
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {a b : ℝ≥0} (hab : a < b) (v : Fin N → Boltzmann.Velocity d)
    (outgoing : ∀ i, HasOutgoingVelocityAt γ i a (v i))
    (noContact : ∀ t ∈ Ioo a b, ∀ i j : Fin N, i ≠ j →
      dist (configurationFreeTransport ((t : ℝ) - a)
          (fun k => ((γ a k).1, v k)) i).1
        (configurationFreeTransport ((t : ℝ) - a)
          (fun k => ((γ a k).1, v k)) j).1 ≠ ε) :
    OriginalCollisionFreeInterval ε γ a b ∧
      ∀ t ∈ Ioc a b, γ t = configurationFreeTransport ((t : ℝ) - a)
        (fun k => ((γ a k).1, v k)) := by
  classical
  have finite : (originalCollisionTimes ε γ ∩ Ioo a b).Finite :=
    (original.finite_originalCollisionTimes_inter_Iic hε b).subset
      (fun _ ht => ⟨ht.1, ht.2.2.le⟩)
  have gap : OriginalCollisionFreeInterval ε γ a b := by
    refine ⟨hab, Set.disjoint_left.mpr ?_⟩
    intro t ht collision
    let events := finite.toFinset
    have mem_events (s : ℝ≥0) : s ∈ events ↔
        s ∈ originalCollisionTimes ε γ ∧ s ∈ Ioo a b := by
      simp only [events, Set.Finite.mem_toFinset, Set.mem_inter_iff]
    have nonempty : events.Nonempty := ⟨t, (mem_events t).mpr ⟨collision, ht⟩⟩
    let m := events.min' nonempty
    have hm := (mem_events m).mp (events.min'_mem nonempty)
    have firstGap : OriginalCollisionFreeInterval ε γ a m := by
      refine ⟨hm.2.1, Set.disjoint_left.mpr ?_⟩
      intro s hs event
      have member : s ∈ events := (mem_events s).mpr
        ⟨event, hs.1, hs.2.trans hm.2.2⟩
      exact (not_le_of_gt hs.2) (events.min'_le s member)
    have state := original.configurationAffine_on_Ioc_of_collisionFree firstGap v outgoing
      m ⟨hm.2.1, le_rfl⟩
    obtain ⟨i, j, ω, actual⟩ := hm.1
    have distance := contactAtNormal_dist hε.le actual.contact
    rw [state] at distance
    exact noContact m hm.2 i j actual.distinct distance
  exact ⟨gap, original.configurationAffine_on_Ioc_of_collisionFree gap v outgoing⟩

end Boltzmann.HardSphere
