module

public import Boltzmann.HardSphere.AlexanderRegularAppend
public import Boltzmann.HardSphere.AlexanderInitialSeed
public import Boltzmann.HardSphere.AlexanderFiniteTrajectoryPointwise
public import Boltzmann.HardSphere.BFKRawCollisionBound

/-!
# Actual global modified trajectories outside the explicit null set

A contact-free rational seed is extended at the least genuinely enabled
contact. The proved rational-branch null-set invariant is preserved by
each actual extension. The geometric BFK bound makes these extensions
terminate, and the terminal finite physical path supplies a global
Definition 3.15 certificate. The construction retains all-contact
nongrazing, needed to compare the result with arbitrary other certificates.

No governing-rule measurability, collision-count bound, trajectory
realization or existence premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory

open MeasureTheory
open scoped NNReal

variable {N d : ℕ} {ε : ℝ}

/-- Actual contact-free seed data establish the full regular-checkpoint
invariant, including every contact's nongrazing condition. -/
theorem exists_initial_regularCheckpoint (hε : 0 < ε) (default : Fin N)
    (Pro : ModifiedGoverningProperty d N ε) (Z : Boltzmann.Configuration d N)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N ε) :
    ∃ p : PhysicalFiniteTrajectory N d ε,
      p.rawTrajectory 0 = Z ∧ p.HasRegularCheckpoint Pro := by
  obtain ⟨a, ha, p, _, hsample, hinitial, correct, noContact, endpoint⟩ :=
    exists_regular_initialSeed hε default Pro Z regular
  have htime : Real.toNNReal (a : ℝ) = ⟨(a : ℝ), ha.le⟩ :=
    Subtype.ext (Real.coe_toNNReal _ ha.le)
  refine ⟨p, hinitial, a, ha, hsample, ?_, ?_, ?_, ?_⟩
  · simpa only [htime] using endpoint
  · rw [htime]
    exact correct
  · rw [htime]
    intro t ht i j _ ω contact
    exact False.elim (noContact t ht i j (contactAtNormal_dist hε.le contact))
  · rw [htime]
    intro t ht i j _ _ _ _ contact _
    exact False.elim (noContact t ht i j contact)

/-- The exact phase initial condition is preserved through any finite
chain of actual physical collision extensions. -/
theorem collisionExtensionReach_rawTrajectory_zero
    {p q : PhysicalFiniteTrajectory N d ε}
    (reach : Relation.ReflTransGen IsCollisionExtension p q) :
    q.rawTrajectory 0 = p.rawTrajectory 0 := by
  have h := collisionExtensionReach_initial reach
  funext i
  rw [q.rawTrajectory_zero i, p.rawTrajectory_zero i, h.1, h.2]

/-- BFK termination applied to the constructed invariant produces an
actual finite path with the full governing collision iff on its entire
infinite-time reconstruction. Its exact initial phase point is preserved. -/
theorem exists_terminal_regularPhysicalTrajectory
    (hε : 0 < ε) (Pro : ModifiedGoverningProperty d N ε)
    (p : PhysicalFiniteTrajectory N d ε) (checkpoint : p.HasRegularCheckpoint Pro) :
    ∃ q : PhysicalFiniteTrajectory N d ε,
      q.rawTrajectory 0 = p.rawTrajectory 0 ∧ q.HasRegularCheckpoint Pro ∧
      ∀ t : ℝ≥0, ∀ pair : DistinctParticlePair N,
        ParticlePairCollisionAt ε q.rawTrajectory t pair ↔
          ModifiedCollisionEnabledAt Pro q.rawTrajectory q.rawTrajectory_admissible t pair := by
  obtain ⟨q, hq, reach, terminal⟩ := exists_terminal_invariant hε
    (fun q => q.HasRegularCheckpoint Pro) p checkpoint
  have reach' : Relation.ReflTransGen IsCollisionExtension p q :=
    Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ reach
  refine ⟨q, collisionExtensionReach_rawTrajectory_zero reach', hq, ?_⟩
  rcases HasRegularCheckpoint.globalGate_or_extension hε hq with done | extend
  · exact done
  · obtain ⟨r, hr, hregular⟩ := extend
    exact False.elim (terminal r hr hregular)

/-- Assemble Definition 3.15 from the actually reconstructed physical path
and its established global governing iff. The pointwise free-flight law
is proved from its real ramps, not supplied as a certificate field. -/
def modifiedDynamicsCertificateOfGlobalGate
    (p : PhysicalFiniteTrajectory N d ε) (hd : 2 ≤ d) (hε : 0 < ε)
    (Pro : ModifiedGoverningProperty d N ε) (Z : Boltzmann.Configuration d N)
    (initial : p.rawTrajectory 0 = Z)
    (gate : ∀ t : ℝ≥0, ∀ pair : DistinctParticlePair N,
      ParticlePairCollisionAt ε p.rawTrajectory t pair ↔
        ModifiedCollisionEnabledAt Pro p.rawTrajectory p.rawTrajectory_admissible t pair) :
    ModifiedDynamicsCertificate ε Pro Z where
  dimension_at_least_two := hd
  diameter_positive := hε
  trajectory := p.rawTrajectory
  admissible := p.rawTrajectory_admissible
  initial := initial
  collision_iff_enabled := gate
  freeFlight i t none := by
    apply p.rawTrajectory_modifiedFreeFlightAt i t
    rintro ⟨j, ω, collision⟩
    apply none
    refine ⟨j, collision.precollisional.1, ?_⟩
    apply (gate t (distinctParticlePair i j collision.precollisional.1)).mp
    exact ⟨i, j, ω, rfl, collision⟩

end Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory

namespace Boltzmann.HardSphere

open MeasureTheory
open BFK.PhysicalFiniteTrajectory
open scoped NNReal

/-- Actual global modified dynamics exist outside the single explicitly
proved-null rational-word exceptional set, for every governing property.
The resulting path has no grazing contacts, even at disabled overlaps.
The empty particle system is constructed separately and asks for no label. -/
theorem exists_modifiedDynamicsCertificate_contactRegular_of_notMem_dynamicalExceptionalSet
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (Pro : ModifiedGoverningProperty d N ε) (Z : Boltzmann.Configuration d N)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N ε) :
    ∃ certificate : ModifiedDynamicsCertificate ε Pro Z,
      (∀ t : ℝ≥0, HasNoGrazingContact ε (certificate.trajectory t)) ∧
      (∀ t : ℝ≥0, HasUniqueContactPair ε (certificate.trajectory t)) ∧
      SatisfiesBFKCollisionBound ε certificate.trajectory := by
  cases N with
  | zero =>
      let c := emptyParticleModifiedDynamicsCertificate hd hε Pro Z
      have htimes : collisionTimes ε c.trajectory = ∅ := by
        ext t
        constructor
        · rintro ⟨i, _, _, _⟩
          exact Fin.elim0 i
        · exact fun h => False.elim h
      refine ⟨c, ?_, ?_, c.admissible, ?_, ?_⟩
      · intro t i
        exact Fin.elim0 i
      · intro t i
        exact Fin.elim0 i
      · rw [htimes]
        exact Set.finite_empty
      · rw [htimes, Set.ncard_empty, Nat.cast_zero]
        exact bFKCollisionBound_nonneg 0
  | succ n =>
      obtain ⟨p, initial, checkpoint⟩ := exists_initial_regularCheckpoint hε
        ⟨0, Nat.zero_lt_succ n⟩ Pro Z regular
      obtain ⟨q, hzero, hq, gate⟩ := exists_terminal_regularPhysicalTrajectory hε Pro p checkpoint
      refine ⟨q.modifiedDynamicsCertificateOfGlobalGate hd hε Pro Z (hzero.trans initial) gate,
        fun t => HasRegularCheckpoint.noGrazingContact hε hq t,
        fun t => HasRegularCheckpoint.uniqueContactPair hε hq t, ?_⟩
      exact satisfiesBFKCollisionBound_of_freeFlight_regular hε q.rawTrajectory_freeFlight
        q.rawTrajectory_regularTrajectoryOn

/-- The original nongrazing existence interface follows by forgetting
only the additional proved geometric contact-uniqueness conclusion. -/
theorem exists_modifiedDynamicsCertificate_of_notMem_dynamicalExceptionalSet
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (Pro : ModifiedGoverningProperty d N ε) (Z : Boltzmann.Configuration d N)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N ε) :
    ∃ certificate : ModifiedDynamicsCertificate ε Pro Z,
      (∀ t : ℝ≥0, HasNoGrazingContact ε (certificate.trajectory t)) ∧
      SatisfiesBFKCollisionBound ε certificate.trajectory := by
  obtain ⟨certificate, nongrazing, _, bound⟩ :=
    exists_modifiedDynamicsCertificate_contactRegular_of_notMem_dynamicalExceptionalSet
      hd hε Pro Z regular
  exact ⟨certificate, nongrazing, bound⟩

/-- One explicit conull set produces a global actual trajectory with
unique geometric contact pairs, nongrazing contacts, and the BFK bound for
every governing property, without a contact-regularity source premise. -/
theorem ae_exists_modifiedDynamicsCertificate_contactRegular
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (Pro : ModifiedGoverningProperty d N ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume,
      ∃ certificate : ModifiedDynamicsCertificate ε Pro Z,
        (∀ t : ℝ≥0, HasNoGrazingContact ε (certificate.trajectory t)) ∧
        (∀ t : ℝ≥0, HasUniqueContactPair ε (certificate.trajectory t)) ∧
        SatisfiesBFKCollisionBound ε certificate.trajectory := by
  have he : ∀ᵐ Z : Boltzmann.Configuration d N ∂volume,
      Z ∉ alexanderDynamicalExceptionalSet d N ε := by
    rw [ae_iff]
    simpa using volume_alexanderDynamicalExceptionalSet hε
  exact he.mono (fun Z hZ =>
    exists_modifiedDynamicsCertificate_contactRegular_of_notMem_dynamicalExceptionalSet
      hd hε Pro Z hZ)

/-- Almost every initial phase point has an actual global modified
trajectory with no grazing contacts, with a single exceptional set that
works for every history-dependent governing property. -/
theorem ae_exists_modifiedDynamicsCertificate_nongrazing
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (Pro : ModifiedGoverningProperty d N ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume,
      ∃ certificate : ModifiedDynamicsCertificate ε Pro Z,
        (∀ t : ℝ≥0, HasNoGrazingContact ε (certificate.trajectory t)) ∧
        SatisfiesBFKCollisionBound ε certificate.trajectory := by
  have he : ∀ᵐ Z : Boltzmann.Configuration d N ∂volume,
      Z ∉ alexanderDynamicalExceptionalSet d N ε := by
    rw [ae_iff]
    simpa using volume_alexanderDynamicalExceptionalSet hε
  exact he.mono (fun Z hZ =>
    exists_modifiedDynamicsCertificate_of_notMem_dynamicalExceptionalSet hd hε Pro Z hZ)

end Boltzmann.HardSphere
