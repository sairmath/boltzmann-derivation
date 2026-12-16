module

public import Boltzmann.HardSphere.AlexanderOriginalFreeFlightComparison

/-!
# Actual zero-collision chronology on a compact horizon

The displayed geometric domain checks strict separation of every distinct
particle pair throughout the whole compact free-transport interval `[0,T]`.
It is open by compact time projection. For an arbitrary actual original
trajectory from such an initial state, a first alleged collision would be
reached by genuine free flight, including its incoming endpoint value, and
would contradict the displayed strict separation.

No collision-free premise is supplied for the actual path. No freely
continued comparison path is assumed to be an original trajectory. Time
zero and the degenerate horizon `T = 0` are retained explicitly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic
open scoped NNReal Topology

/-- The actual zero-collision geometric cell: every distinct unordered
particle pair is strictly separated under free transport at every time
of the closed nonnegative horizon. Ordered labels represent both sides
without adding an orientation-dependent contact test. -/
def originalZeroCollisionChronologyDomain (d N : ℕ) (ε : ℝ) (T : ℝ≥0) :
    Set (Boltzmann.Configuration d N) :=
  {Z | ∀ t ∈ Icc (0 : ℝ≥0) T, ∀ i j : Fin N, i ≠ j →
    ε < dist (configurationFreeTransport (t : ℝ) Z i).1
      (configurationFreeTransport (t : ℝ) Z j).1}

/-- At the degenerate horizon the cell is exactly strict separation of
the initial configuration. The closed endpoint has not been discarded. -/
theorem mem_originalZeroCollisionChronologyDomain_zero_iff
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} :
    Z ∈ originalZeroCollisionChronologyDomain d N ε 0 ↔
      ∀ i j : Fin N, i ≠ j → ε < dist (Z i).1 (Z j).1 := by
  constructor
  · intro separated i j distinct
    simpa only [NNReal.coe_zero, configurationFreeTransport, freeTransport_zero]
      using separated 0 ⟨le_rfl, le_rfl⟩ i j distinct
  · intro separated t ht i j distinct
    have zero : t = 0 := le_antisymm ht.2 zero_le
    subst t
    simpa only [NNReal.coe_zero, configurationFreeTransport, freeTransport_zero]
      using separated i j distinct

/-- Strict separation on an entire compact horizon is an open condition
on the actual Euclidean initial configuration. This is proved by compact
projection of the closed bad-contact inequality, not by replacing the
continuum of times with an unchecked finite sample. -/
theorem isOpen_originalZeroCollisionChronologyDomain
    (d N : ℕ) (ε : ℝ) (T : ℝ≥0) :
    IsOpen (originalZeroCollisionChronologyDomain d N ε T) := by
  let bad : Fin N → Fin N → Set (Boltzmann.Configuration d N) := fun i j =>
    {Z | ∃ t : Icc (0 : ℝ≥0) T,
      dist (configurationFreeTransport ((t : ℝ≥0) : ℝ) Z i).1
        (configurationFreeTransport ((t : ℝ≥0) : ℝ) Z j).1 ≤ ε}
  have closed (i j : Fin N) : IsClosed (bad i j) := by
    let relation : Set (Boltzmann.Configuration d N × Icc (0 : ℝ≥0) T) :=
      {p | dist (configurationFreeTransport ((p.2 : ℝ≥0) : ℝ) p.1 i).1
        (configurationFreeTransport ((p.2 : ℝ≥0) : ℝ) p.1 j).1 ≤ ε}
    have relationClosed : IsClosed relation := by
      apply isClosed_le _ continuous_const
      unfold configurationFreeTransport freeTransport
      fun_prop
    have image : bad i j = Prod.fst '' relation := by
      ext Z
      constructor
      · rintro ⟨t, ht⟩
        exact ⟨(Z, t), ht, rfl⟩
      · rintro ⟨⟨Z, t⟩, ht, rfl⟩
        exact ⟨t, ht⟩
    rw [image]
    exact isClosedMap_fst_of_compactSpace relation relationClosed
  have carrier : originalZeroCollisionChronologyDomain d N ε T =
      ⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_distinct : i ≠ j), (bad i j)ᶜ := by
    ext Z
    simp only [originalZeroCollisionChronologyDomain, Set.mem_ofPred_eq,
      Set.mem_iInter, Set.mem_compl_iff, bad, not_exists, not_le]
    constructor
    · intro separated i j distinct t
      exact separated t t.property i j distinct
    · intro separated t ht i j distinct
      exact separated i j distinct ⟨t, ht⟩
  rw [carrier]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro _distinct
  exact (closed i j).isOpen_compl

/-- Every actual original trajectory starting in the zero-collision cell
has no original collision anywhere in the closed horizon. The actual
finite collision carrier supplies a first alleged event; the incoming
state at that event is recovered before obtaining the contradiction. -/
theorem OriginalHardSphereTrajectory.noCollision_on_Icc_of_zeroChronology
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {T : ℝ≥0} (separated : Z ∈ originalZeroCollisionChronologyDomain d N ε T) :
    ∀ t ∈ Icc (0 : ℝ≥0) T, ¬ OriginalCollisionAt ε γ t := by
  have noZero : ¬ OriginalCollisionAt ε γ 0 := by
    rintro ⟨i, j, ω, collision⟩
    have strict := separated 0 ⟨le_rfl, zero_le⟩ i j collision.distinct
    have contact := contactAtNormal_dist hε.le collision.contact
    rw [original.initial] at contact
    have strict' : ε < dist (Z i).1 (Z j).1 := by
      simpa only [NNReal.coe_zero, configurationFreeTransport, freeTransport_zero] using strict
    exact (ne_of_gt strict') contact
  intro t ht collision
  by_cases timeZero : t = 0
  · exact noZero (timeZero ▸ collision)
  have positive : 0 < t := pos_iff_ne_zero.mpr timeZero
  have outgoing : ∀ i, HasOutgoingVelocityAt γ i 0 (γ 0 i).2 := by
    intro i
    have continuous : VelocityContinuousAt γ i 0 := by
      by_contra discontinuous
      obtain ⟨j, ω, actual⟩ :=
        (original.particleCollision_iff_velocityDiscontinuous i 0).mpr discontinuous
      exact noZero ⟨i, j, ω, actual⟩
    exact continuous.tendsto.mono_left nhdsWithin_le_nhds
  have initial : (fun k : Fin N => ((γ 0 k).1, (γ 0 k).2)) = Z := by
    simpa only [Prod.eta] using original.initial
  have geometric : ∀ s ∈ Ioo (0 : ℝ≥0) t, ∀ i j : Fin N, i ≠ j →
      dist (configurationFreeTransport ((s : ℝ) - 0)
        (fun k => ((γ 0 k).1, (γ 0 k).2)) i).1
        (configurationFreeTransport ((s : ℝ) - 0)
          (fun k => ((γ 0 k).1, (γ 0 k).2)) j).1 ≠ ε := by
    intro s hs i j distinct
    have strict := separated s ⟨hs.1.le, hs.2.le.trans ht.2⟩ i j distinct
    simpa only [sub_zero, initial] using ne_of_gt strict
  have affine := (original.collisionFree_and_affine_of_geometric_freeFlight hε positive
    (fun i => (γ 0 i).2) outgoing geometric).2 t ⟨positive, le_rfl⟩
  have phase : γ t = configurationFreeTransport (t : ℝ) Z := by
    simpa only [NNReal.coe_zero, sub_zero, initial] using affine
  obtain ⟨i, j, ω, actual⟩ := collision
  have strict := separated t ht i j actual.distinct
  rw [← phase] at strict
  exact (ne_of_gt strict) (contactAtNormal_dist hε.le actual.contact)

/-- The actual original path on a zero-collision geometric cell agrees
with genuine free transport throughout the closed horizon. This compares
an arbitrary original path, not a separately certified free extension.
The zero horizon is handled by the initial condition alone. -/
theorem OriginalHardSphereTrajectory.eq_freeTransport_on_Icc_of_zeroChronology
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {T : ℝ≥0} (separated : Z ∈ originalZeroCollisionChronologyDomain d N ε T) :
    ∀ t ∈ Icc (0 : ℝ≥0) T, γ t = configurationFreeTransport (t : ℝ) Z := by
  by_cases zero : T = 0
  · subst T
    intro t ht
    have timeZero : t = 0 := le_antisymm ht.2 zero_le
    subst t
    rw [original.initial]
    funext i
    simp [configurationFreeTransport, freeTransport]
  · have positive : 0 < T := pos_iff_ne_zero.mpr zero
    have noCollision := original.noCollision_on_Icc_of_zeroChronology hε separated
    have gap : OriginalCollisionFreeInterval ε γ 0 T := by
      refine ⟨positive, Set.disjoint_left.mpr ?_⟩
      intro s hs actual
      exact noCollision s ⟨hs.1.le, hs.2.le⟩ actual
    have noZero := noCollision 0 ⟨le_rfl, zero_le⟩
    intro t ht
    simpa only [NNReal.coe_zero, sub_zero, original.initial] using
      original.configurationAffine_on_Icc_of_collisionFree gap noZero t ht

end Boltzmann.HardSphere
