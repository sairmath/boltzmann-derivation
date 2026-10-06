module

public import Boltzmann.HardSphere.AlexanderTruncatedChronologyCover
public import Boltzmann.HardSphere.AlexanderTruncatedChronologyDifferential
public import Boltzmann.HardSphere.AlexanderFixedTimeNullity
public import Mathlib.Topology.Compactness.Lindelof

/-!
# Countable conull physical sources for the actual truncated flow

The history-sensitive finite chronologies cover the constructed trajectories
with free endpoints and unique geometric contact pairs. Those restrictions
hold almost everywhere by the existing physical construction and fixed-time
event nullity. Second countability then gives a countable open cover.
Every raw-map comparison is for the SAME concrete history-rule realization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

/-- Fixed-horizon carrier formed from literal history-sensitive sources,
starting with the actual empty incoming history at time zero. -/
def alexanderTruncatedChronologyWindowDomain {d N : ℕ} (ε : ℝ) (Λ Γ : ℕ) (T : ℝ≥0) :
    Set (Boltzmann.Configuration d N) :=
  ⋃ blocks : {w : List (AlexanderTruncatedChronologyBlock N) // alexanderTruncatedChronologyDuration w = T},
    alexanderTruncatedChronologyDomain ε Λ Γ blocks.1 []

/-- The fixed-horizon source carrier is open on the full ambient space. -/
theorem isOpen_alexanderTruncatedChronologyWindowDomain {d N : ℕ} (ε : ℝ) (Λ Γ : ℕ) (T : ℝ≥0) :
    IsOpen (alexanderTruncatedChronologyWindowDomain (d := d) (N := N) ε Λ Γ T) :=
  isOpen_iUnion (fun blocks => isOpen_alexanderTruncatedChronologyDomain ε Λ Γ blocks.1 [])

/-- Physical construction and fixed-time event nullity make the exact
history-sensitive source carrier conull. No cover hypothesis is supplied. -/
theorem ae_mem_alexanderTruncatedChronologyWindowDomain
    {d N Λ Γ : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (hΛ : 1 ≤ Λ) (T : ℝ≥0) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume,
      Z ∈ alexanderTruncatedChronologyWindowDomain ε Λ Γ T := by
  let Pro : ModifiedGoverningProperty d N ε := alexanderTruncatedHistoryGoverningProperty Λ Γ
  let realization := alexanderTruncatedHistoryRegularRealization (N := N) hd hε Λ Γ
  have regular : ∀ᵐ Z : Boltzmann.Configuration d N ∂volume, Z ∉ realization.exceptional :=
    measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null
  have initialFree := measure_eq_zero_iff_ae_notMem.mp (volume_alexanderModifiedCollisionAtFixedTime hd hε Pro 0)
  have terminalFree := measure_eq_zero_iff_ae_notMem.mp (volume_alexanderModifiedCollisionAtFixedTime hd hε Pro T)
  filter_upwards [regular, initialFree, terminalFree] with Z good noZero noEnd
  obtain ⟨certificate, _nongrazing, pairs, _⟩ :=
    exists_modifiedDynamicsCertificate_contactRegular_of_notMem_dynamicalExceptionalSet hd hε Pro Z good
  have same : realization.trajectory Z = certificate.trajectory := by
    change realization.extendTrajectory (fun initial _ => initial) Z = certificate.trajectory
    rw [realization.extendTrajectory_eq_certificate _ good]
    exact (realization.trajectory_unique Z good certificate).symm
  change ¬ CollisionAt ε (realization.trajectory Z) 0 at noZero
  change ¬ CollisionAt ε (realization.trajectory Z) T at noEnd
  rw [same] at noZero noEnd
  have actual : ActualBackwardCollisionWord ε certificate.trajectory 0 [] :=
    .nil (fun _ before => False.elim (not_lt_of_ge zero_le before))
  obtain ⟨blocks, duration, domain⟩ := certificate.exists_truncatedChronology_of_free_endpoints
    hΛ actual (show (0 : ℝ≥0) ≤ T from zero_le) noZero noEnd pairs
  rw [tsub_zero] at duration
  rw [certificate.initial] at domain
  exact Set.mem_iUnion.mpr ⟨⟨blocks, duration⟩, domain⟩

/-- A countable family of the genuine fixed-time sources covers almost
every configuration. Disjoint measurable refinement is a separate step. -/
theorem exists_countable_alexanderTruncatedChronology_cover
    {d N Λ Γ : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (hΛ : 1 ≤ Λ) (T : ℝ≥0) :
    ∃ words : ℕ → {w : List (AlexanderTruncatedChronologyBlock N) // alexanderTruncatedChronologyDuration w = T},
      ∀ᵐ Z : Boltzmann.Configuration d N ∂volume,
        Z ∈ ⋃ n : ℕ, alexanderTruncatedChronologyDomain ε Λ Γ (words n).1 [] := by
  letI : Nonempty {w : List (AlexanderTruncatedChronologyBlock N) // alexanderTruncatedChronologyDuration w = T} :=
    ⟨⟨[.freeFlight T], by simp [alexanderTruncatedChronologyDuration, AlexanderTruncatedChronologyBlock.duration]⟩⟩
  obtain ⟨words, cover⟩ := eq_open_union_nat
    (fun word : {w : List (AlexanderTruncatedChronologyBlock N) // alexanderTruncatedChronologyDuration w = T} =>
      alexanderTruncatedChronologyDomain (d := d) ε Λ Γ word.1 [])
    (fun word => isOpen_alexanderTruncatedChronologyDomain ε Λ Γ word.1 [])
  refine ⟨words, ?_⟩
  rw [cover]
  exact ae_mem_alexanderTruncatedChronologyWindowDomain hd hε hΛ T

/-- Starting at the true empty history, the finite geometric endpoint is
the given physical certificate's actual observation, not an assumed branch. -/
theorem alexanderTruncatedChronologyEndpoint_eq_trajectory
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (blocks : List (AlexanderTruncatedChronologyBlock N))
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) (domain : Z ∈ alexanderTruncatedChronologyDomain ε Λ Γ blocks []) :
    alexanderTruncatedChronologyEndpoint ε blocks Z =
      certificate.trajectory (alexanderTruncatedChronologyDuration blocks) := by
  have actual : ActualBackwardCollisionWord ε certificate.trajectory 0 [] :=
    .nil (fun _ before => False.elim (not_lt_of_ge zero_le before))
  have recognized := alexanderTruncatedChronology_recognizes_window blocks certificate hΛ actual
    (by simpa only [certificate.initial] using domain)
  simpa only [certificate.initial, zero_add] using recognized.2

/-- Exact pointwise identification of the SAME regular raw representative
on each source, outside its fixed physical exceptional set. -/
theorem alexanderTruncatedHistoryFlowMap_eq_chronology_on_domain
    {d N Λ Γ : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (hΛ : 1 ≤ Λ)
    (blocks : List (AlexanderTruncatedChronologyBlock N)) {Z : Boltzmann.Configuration d N}
    (domain : Z ∈ alexanderTruncatedChronologyDomain ε Λ Γ blocks [])
    (regular : Z ∉ (alexanderTruncatedHistoryRegularRealization hd hε Λ Γ).exceptional) :
    (alexanderTruncatedHistoryRegularRealization hd hε Λ Γ).flowMap
        (alexanderTruncatedChronologyDuration blocks) Z = alexanderTruncatedChronologyEndpoint ε blocks Z := by
  let realization := alexanderTruncatedHistoryRegularRealization (N := N) hd hε Λ Γ
  let certificate := realization.certificate Z regular
  change realization.extendTrajectory (fun initial _ => initial) Z _ = _
  rw [realization.extendTrajectory_eq_certificate _ regular]
  exact (alexanderTruncatedChronologyEndpoint_eq_trajectory blocks certificate hΛ domain).symm

/-- The concrete history-dependent flow is AE measurable at every fixed
time, by the proved physical cover and actual local branch equality. -/
theorem aemeasurable_alexanderTruncatedHistoryFlowMap
    {d N Λ Γ : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (hΛ : 1 ≤ Λ) (T : ℝ≥0) :
    AEMeasurable ((alexanderTruncatedHistoryRegularRealization (N := N) hd hε Λ Γ).flowMap T) volume := by
  let realization := alexanderTruncatedHistoryRegularRealization (N := N) hd hε Λ Γ
  obtain ⟨words, cover⟩ := exists_countable_alexanderTruncatedChronology_cover (N := N) (Γ := Γ) hd hε hΛ T
  have patches : ∀ n : ℕ, AEMeasurable (realization.flowMap T)
      (volume.restrict (alexanderTruncatedChronologyDomain ε Λ Γ (words n).1 [])) := by
    intro n
    have measurable := (isOpen_alexanderTruncatedChronologyDomain (d := d) ε Λ Γ (words n).1 []).measurableSet
    have geometric := (continuousOn_alexanderTruncatedChronologyEndpoint (d := d) ε Λ Γ
      (words n).1 []).aemeasurable (μ := volume) measurable
    apply geometric.congr
    have regular : ∀ᵐ Z : Boltzmann.Configuration d N
        ∂volume.restrict (alexanderTruncatedChronologyDomain ε Λ Γ (words n).1 []), Z ∉ realization.exceptional :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null)
    filter_upwards [regular, ae_restrict_mem measurable] with Z good domain
    have recognized := alexanderTruncatedHistoryFlowMap_eq_chronology_on_domain hd hε hΛ (words n).1 domain good
    rw [(words n).2] at recognized
    exact recognized.symm
  have combined := AEMeasurable.iUnion patches
  rwa [Measure.restrict_eq_self_of_ae_mem cover] at combined

end Boltzmann.HardSphere
