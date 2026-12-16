module

public import Boltzmann.HardSphere.AlexanderExtendedChronologyCover
public import Boltzmann.HardSphere.AlexanderExtendedChronologyWordVolume
public import Boltzmann.HardSphere.AlexanderFixedTimeNullity
public import Mathlib.Topology.Compactness.Lindelof

/-!
# A countable conull chronology cover and actual E-flow measurability

The physical construction proves geometric contact uniqueness almost
everywhere. Fixed-time collision nullity discharges both endpoint exclusions
for each fixed observation time. Hence the genuine open chronology domains
cover almost every initial state. Second countability supplies a countable
subcover, without selecting an arbitrary nonmeasurable governing rule.

The final measurability theorem concerns the SAME invariant E representative
as the signed semigroup and local image-measure laws. No fiber identity is
deduced from AE equality of two independently null-modified raw maps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

/-- The actual fixed-horizon E chronology carrier is the union of
genuine recursive word sources with exactly that total duration. -/
def extendedChronologyWindowDomain {d N : ℕ} (ε : ℝ) (T : ℝ≥0) :
    Set (Boltzmann.Configuration d N) :=
  ⋃ word : {w : List (ExtendedChronologyBlock N) // extendedChronologyWordDuration w = T},
    extendedChronologyWordDomain ε word.1

/-- Every fixed-horizon E chronology carrier is open in full Euclidean
configuration space, including configurations with overlaps. -/
theorem isOpen_extendedChronologyWindowDomain {d N : ℕ} (ε : ℝ) (T : ℝ≥0) :
    IsOpen (extendedChronologyWindowDomain (d := d) (N := N) ε T) :=
  isOpen_iUnion (fun word => isOpen_extendedChronologyWordDomain ε word.1)

/-- Actual construction, genuine geometric contact uniqueness and
fixed-time event nullity prove that the open word carrier is conull.
There is no collision-word or cover hypothesis in this conclusion. -/
theorem ae_mem_extendedChronologyWindowDomain
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume,
      Z ∈ extendedChronologyWindowDomain ε T := by
  let Pro := extendedGoverningProperty d N ε
  let realization := alexanderModifiedDynamicsRegularRealization hd hε Pro
  have regular : ∀ᵐ Z : Boltzmann.Configuration d N ∂volume, Z ∉ realization.exceptional :=
    measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null
  have initialFree := measure_eq_zero_iff_ae_notMem.mp
    (volume_alexanderModifiedCollisionAtFixedTime hd hε Pro 0)
  have terminalFree := measure_eq_zero_iff_ae_notMem.mp
    (volume_alexanderModifiedCollisionAtFixedTime hd hε Pro T)
  filter_upwards [regular, initialFree, terminalFree] with Z good noZero noEnd
  obtain ⟨constructed, _nongrazing, pairs, _⟩ :=
    exists_modifiedDynamicsCertificate_contactRegular_of_notMem_dynamicalExceptionalSet
      hd hε Pro Z good
  let certificate : ExtendedDynamicsCertificate ε Z := constructed
  have same : realization.trajectory Z = certificate.trajectory := by
    change realization.extendTrajectory (fun initial _ => initial) Z = certificate.trajectory
    rw [realization.extendTrajectory_eq_certificate _ good]
    exact (realization.trajectory_unique Z good constructed).symm
  change ¬ CollisionAt ε (realization.trajectory Z) 0 at noZero
  change ¬ CollisionAt ε (realization.trajectory Z) T at noEnd
  rw [same] at noZero noEnd
  obtain ⟨word, duration, domain⟩ :=
    certificate.exists_chronologyWord_of_free_endpoints T noZero noEnd pairs
  exact Set.mem_iUnion.mpr ⟨⟨word, duration⟩, domain⟩

/-- A genuinely countable family of fixed-horizon physical word domains
covers almost every configuration. The selected sets are open; disjoint
measurable refinement is a later operation, not a false claim that an
arbitrary open cover already consists of disjoint open sets. -/
theorem exists_countable_extendedChronologyWord_cover
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    ∃ words : ℕ → {w : List (ExtendedChronologyBlock N) // extendedChronologyWordDuration w = T},
      ∀ᵐ Z : Boltzmann.Configuration d N ∂volume,
        Z ∈ ⋃ n : ℕ, extendedChronologyWordDomain ε (words n).1 := by
  letI : Nonempty {w : List (ExtendedChronologyBlock N) // extendedChronologyWordDuration w = T} :=
    ⟨⟨[.freeFlight T], by simp [extendedChronologyWordDuration, ExtendedChronologyBlock.duration]⟩⟩
  obtain ⟨words, cover⟩ := eq_open_union_nat
    (fun word : {w : List (ExtendedChronologyBlock N) // extendedChronologyWordDuration w = T} =>
      extendedChronologyWordDomain (d := d) ε word.1)
    (fun word => isOpen_extendedChronologyWordDomain ε word.1)
  refine ⟨words, ?_⟩
  rw [cover]
  exact ae_mem_extendedChronologyWindowDomain hd hε T

/-- The actual invariant E-flow is globally AE measurable for every
fixed nonnegative time. Local physical recognition and a proved countable
conull open cover discharge the branch-selection obligation. -/
theorem aemeasurable_alexanderExtendedInvariantFlowMap
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    AEMeasurable ((alexanderExtendedInvariantRegularRealization (N := N) hd hε).flowMap T) volume := by
  obtain ⟨words, cover⟩ := exists_countable_extendedChronologyWord_cover (N := N) hd hε T
  have patches : ∀ n : ℕ,
      AEMeasurable ((alexanderExtendedInvariantRegularRealization (N := N) hd hε).flowMap T)
        (volume.restrict (extendedChronologyWordDomain ε (words n).1)) := by
    intro n
    simpa only [(words n).2] using
      (aemeasurable_map_alexanderExtendedInvariantFlowMap_chronologyWordDomain hd hε (words n).1).1
  have combined := AEMeasurable.iUnion patches
  rwa [Measure.restrict_eq_self_of_ae_mem cover] at combined

end Boltzmann.HardSphere
