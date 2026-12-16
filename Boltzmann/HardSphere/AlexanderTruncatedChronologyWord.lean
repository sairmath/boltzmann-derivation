module

public import Boltzmann.HardSphere.AlexanderTruncatedOneRecognition
public import Boltzmann.HardSphere.AlexanderOriginalZeroChart
public import Boltzmann.HardSphere.AlexanderRegularFibers

/-!
# Finite physical truncated chronologies with explicit evolving history

A primitive is a free flight or one canonical unordered-pair collision.
Recursive sources test the phase AND the updated complete earlier word.
Physical recognition advances an absolute clock in the same certificate;
there is no time-shifted truncated certificate or semigroup assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- A geometric primitive with an actual duration and, for one event,
the canonical representative of its unordered physical pair. -/
inductive AlexanderTruncatedChronologyBlock (N : ℕ) where
  | freeFlight (T : ℝ≥0)
  | oneCollision (T : ℝ≥0) (p : AlexanderBackwardPair N)

/-- The exact nonnegative duration, allowing a zero-length free flight. -/
def AlexanderTruncatedChronologyBlock.duration {N : ℕ} : AlexanderTruncatedChronologyBlock N → ℝ≥0
  | .freeFlight T => T
  | .oneCollision T _ => T

/-- The full earlier word is retained; only the actual new event is added. -/
def AlexanderTruncatedChronologyBlock.updateHistory {N : ℕ} :
    AlexanderTruncatedChronologyBlock N → List (AlexanderBackwardPair N) → List (AlexanderBackwardPair N)
  | .freeFlight _, word => word
  | .oneCollision _ p, word => p :: word

/-- The primitive source tests enabled contacts for the supplied physical
earlier word, including the updated outgoing gate in the one-event case. -/
def AlexanderTruncatedChronologyBlock.domain {d N : ℕ} (ε : ℝ) (Λ Γ : ℕ)
    (word : List (AlexanderBackwardPair N)) :
    AlexanderTruncatedChronologyBlock N → Set (Boltzmann.Configuration d N)
  | .freeFlight T => alexanderTruncatedFreeFlightDomain ε Λ Γ word T
  | .oneCollision T p => alexanderTruncatedOneCollisionDomain ε (T : ℝ) Λ Γ word p

/-- The actual analytic primitive; history affects its source, not the
elastic reflection or the free-flight formula. -/
def AlexanderTruncatedChronologyBlock.endpoint {d N : ℕ} (ε : ℝ) :
    AlexanderTruncatedChronologyBlock N → Boltzmann.Configuration d N → Boltzmann.Configuration d N
  | .freeFlight T => configurationFreeTransport (T : ℝ)
  | .oneCollision T p => oneCollisionBranch ε (T : ℝ) p.1.1 p.1.2

/-- Each exact history-dependent primitive source is open. -/
theorem AlexanderTruncatedChronologyBlock.isOpen_domain {d N : ℕ}
    (ε : ℝ) (Λ Γ : ℕ) (word : List (AlexanderBackwardPair N))
    (block : AlexanderTruncatedChronologyBlock N) :
    IsOpen (block.domain (d := d) ε Λ Γ word) := by
  cases block with
  | freeFlight T => exact isOpen_alexanderTruncatedFreeFlightDomain ε Λ Γ word T
  | oneCollision T p => exact isOpen_alexanderTruncatedOneCollisionDomain ε (T : ℝ) Λ Γ word p

/-- Continuity is for the literal primitive on its history-tested source. -/
theorem AlexanderTruncatedChronologyBlock.continuousOn_endpoint {d N : ℕ}
    (ε : ℝ) (Λ Γ : ℕ) (word : List (AlexanderBackwardPair N))
    (block : AlexanderTruncatedChronologyBlock N) :
    ContinuousOn (block.endpoint (d := d) ε) (block.domain ε Λ Γ word) := by
  cases block with
  | freeFlight T =>
      exact (configurationFreeTransportContinuousLinearMap d N (T : ℝ)).continuous.continuousOn
  | oneCollision T p =>
      exact (continuousOn_oneCollisionBranch ε (T : ℝ) p.1.1 p.1.2).mono (fun _ domain => domain.2.2.1)

/-- The actual primitive has an ambient derivative at every source point. -/
theorem AlexanderTruncatedChronologyBlock.differentiableAt_endpoint
    {d N Λ Γ : ℕ} {ε : ℝ} {word : List (AlexanderBackwardPair N)}
    (block : AlexanderTruncatedChronologyBlock N) {Z : Boltzmann.Configuration d N}
    (domain : Z ∈ block.domain ε Λ Γ word) : DifferentiableAt ℝ (block.endpoint ε) Z := by
  cases block with
  | freeFlight T => exact (hasFDerivAt_configurationFreeTransport (T : ℝ) Z).differentiableAt
  | oneCollision T p => exact (alexanderTruncatedOneCollisionDomain_analytic ε (T : ℝ) Λ Γ word p).2 Z domain |>.1

/-- Unit absolute Jacobian of the SAME primitive, not a supplied analytic
certificate or a conclusion about the global many-to-one flow. -/
theorem AlexanderTruncatedChronologyBlock.abs_det_fderiv_endpoint
    {d N Λ Γ : ℕ} {ε : ℝ} {word : List (AlexanderBackwardPair N)}
    (block : AlexanderTruncatedChronologyBlock N) {Z : Boltzmann.Configuration d N}
    (domain : Z ∈ block.domain ε Λ Γ word) : |(fderiv ℝ (block.endpoint ε) Z).det| = 1 := by
  cases block with
  | freeFlight T =>
      change |(fderiv ℝ (configurationFreeTransport (T : ℝ)) Z).det| = 1
      rw [(hasFDerivAt_configurationFreeTransport (T : ℝ) Z).fderiv]
      change |LinearMap.det (configurationFreeTransportContinuousLinearMap d N (T : ℝ)).toLinearMap| = 1
      rw [det_configurationFreeTransportContinuousLinearMap]
      norm_num
  | oneCollision T p => exact (alexanderTruncatedOneCollisionDomain_analytic ε (T : ℝ) Λ Γ word p).2 Z domain |>.2

/-- The primitive map is injective on its literal geometric source. -/
theorem AlexanderTruncatedChronologyBlock.injOn_endpoint {d N : ℕ}
    (ε : ℝ) (Λ Γ : ℕ) (word : List (AlexanderBackwardPair N))
    (block : AlexanderTruncatedChronologyBlock N) :
    InjOn (block.endpoint (d := d) ε) (block.domain ε Λ Γ word) := by
  cases block with
  | freeFlight T => exact (configurationFreeTransport_injective (T : ℝ)).injOn
  | oneCollision T p => exact (alexanderTruncatedOneCollisionDomain_analytic ε (T : ℝ) Λ Γ word p).1

/-- A primitive advances the SAME actual certificate and its full earlier
word. Its absolute starting time is arbitrary and is not erased. -/
theorem AlexanderTruncatedChronologyBlock.recognizes_window
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (block : AlexanderTruncatedChronologyBlock N)
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) {a : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε certificate.trajectory a word)
    (domain : certificate.trajectory a ∈ block.domain ε Λ Γ word) :
    ActualBackwardCollisionWord ε certificate.trajectory (a + block.duration) (block.updateHistory word) ∧
      block.endpoint ε (certificate.trajectory a) = certificate.trajectory (a + block.duration) := by
  cases block with
  | freeFlight T =>
      have data := certificate.truncated_freeFlightDomain_recognizes_window hΛ actual
        (show a ≤ a + T from le_self_add)
        (by simpa only [AlexanderTruncatedChronologyBlock.domain, add_tsub_cancel_left] using domain)
      refine ⟨data.2.1, ?_⟩
      simpa only [AlexanderTruncatedChronologyBlock.endpoint, AlexanderTruncatedChronologyBlock.duration,
        NNReal.coe_add, add_sub_cancel_left] using data.2.2.symm
  | oneCollision T p =>
      have data := certificate.truncated_oneCollisionDomain_recognizes_window hΛ actual p
        (b := a + T) (by simpa only [AlexanderTruncatedChronologyBlock.domain,
          NNReal.coe_add, add_sub_cancel_left] using domain)
      exact ⟨data.1, by simpa only [AlexanderTruncatedChronologyBlock.endpoint,
        AlexanderTruncatedChronologyBlock.duration, NNReal.coe_add, add_sub_cancel_left] using data.2.2.symm⟩

/-- Total physical duration of a finite chronological block list. -/
def alexanderTruncatedChronologyDuration {N : ℕ} : List (AlexanderTruncatedChronologyBlock N) → ℝ≥0
  | [] => 0
  | block :: blocks => block.duration + alexanderTruncatedChronologyDuration blocks

/-- Accumulate actual event identities while retaining the entire prior history. -/
def alexanderTruncatedChronologyHistory {N : ℕ} :
    List (AlexanderTruncatedChronologyBlock N) → List (AlexanderBackwardPair N) → List (AlexanderBackwardPair N)
  | [], word => word
  | block :: blocks, word => alexanderTruncatedChronologyHistory blocks (block.updateHistory word)

/-- Execute the geometric primitives in chronological, not reverse-word, order. -/
def alexanderTruncatedChronologyEndpoint {d N : ℕ} (ε : ℝ) :
    List (AlexanderTruncatedChronologyBlock N) → Boltzmann.Configuration d N → Boltzmann.Configuration d N
  | [] => id
  | block :: blocks => fun Z => alexanderTruncatedChronologyEndpoint ε blocks (block.endpoint ε Z)

/-- Recursive source: both the next phase and its updated full word are
passed forward. This is not a domain that tests every block at time zero. -/
def alexanderTruncatedChronologyDomain {d N : ℕ} (ε : ℝ) (Λ Γ : ℕ) :
    List (AlexanderTruncatedChronologyBlock N) → List (AlexanderBackwardPair N) → Set (Boltzmann.Configuration d N)
  | [], _ => univ
  | block :: blocks, word => block.domain ε Λ Γ word ∩ block.endpoint ε ⁻¹'
      alexanderTruncatedChronologyDomain ε Λ Γ blocks (block.updateHistory word)

/-- The recursively history-tested finite source is open. -/
theorem isOpen_alexanderTruncatedChronologyDomain {d N : ℕ} (ε : ℝ) (Λ Γ : ℕ)
    (blocks : List (AlexanderTruncatedChronologyBlock N)) (word : List (AlexanderBackwardPair N)) :
    IsOpen (alexanderTruncatedChronologyDomain (d := d) ε Λ Γ blocks word) := by
  induction blocks generalizing word with
  | nil => exact isOpen_univ
  | cons block blocks ih =>
      exact (block.continuousOn_endpoint (d := d) ε Λ Γ word).isOpen_inter_preimage
        (block.isOpen_domain ε Λ Γ word) (ih _)

/-- The finite geometric endpoint is continuous on its actual recursive source. -/
theorem continuousOn_alexanderTruncatedChronologyEndpoint {d N : ℕ} (ε : ℝ) (Λ Γ : ℕ)
    (blocks : List (AlexanderTruncatedChronologyBlock N)) (word : List (AlexanderBackwardPair N)) :
    ContinuousOn (alexanderTruncatedChronologyEndpoint (d := d) ε blocks)
      (alexanderTruncatedChronologyDomain ε Λ Γ blocks word) := by
  induction blocks generalizing word with
  | nil => exact continuous_id.continuousOn
  | cons block blocks ih =>
      exact (ih _).comp ((block.continuousOn_endpoint ε Λ Γ word).mono inter_subset_left)
        (fun _ member => member.2)

/-- Every finite chronology recognizes the actual endpoint and exact
updated history in the SAME physical certificate at the advanced clock. -/
theorem alexanderTruncatedChronology_recognizes_window
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (blocks : List (AlexanderTruncatedChronologyBlock N))
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) {a : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε certificate.trajectory a word)
    (domain : certificate.trajectory a ∈ alexanderTruncatedChronologyDomain ε Λ Γ blocks word) :
    ActualBackwardCollisionWord ε certificate.trajectory (a + alexanderTruncatedChronologyDuration blocks)
        (alexanderTruncatedChronologyHistory blocks word) ∧
      alexanderTruncatedChronologyEndpoint ε blocks (certificate.trajectory a) =
        certificate.trajectory (a + alexanderTruncatedChronologyDuration blocks) := by
  induction blocks generalizing a word with
  | nil =>
      simp only [alexanderTruncatedChronologyDuration, alexanderTruncatedChronologyHistory,
        alexanderTruncatedChronologyEndpoint, id_eq, add_zero]
      exact ⟨actual, trivial⟩
  | cons block blocks ih =>
      have head := block.recognizes_window certificate hΛ actual domain.1
      have tail := ih head.1 (by simpa only [Set.mem_preimage, head.2] using domain.2)
      constructor
      · simpa only [alexanderTruncatedChronologyDuration, alexanderTruncatedChronologyHistory, add_assoc] using tail.1
      · change alexanderTruncatedChronologyEndpoint ε blocks (block.endpoint ε (certificate.trajectory a)) = _
        rw [head.2]
        simpa only [alexanderTruncatedChronologyDuration, add_assoc] using tail.2

end Boltzmann.HardSphere
