module

public import Boltzmann.HardSphere.AlexanderExtendedOneVolume

/-!
# Finite chronological words of genuine E collision charts

These domains test only enabled contacts and permit overlaps. Each later
domain is tested at the actual preceding endpoint, not at the initial
state. Physical recognition uses genuine E time translation and the proved
zero/one-collision recognition, not a supplied branch-realization premise.
No countable cover or measurable selection of words is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- A fixed-duration primitive for overlap-permitting E dynamics. A
one-collision domain retains both labels and the actual oriented normal. -/
inductive ExtendedChronologyBlock (N : ℕ) where
  | freeFlight (T : ℝ≥0)
  | oneCollision (T : ℝ≥0) (i j : Fin N)

/-- The literal nonnegative time duration of an E chronology block. -/
def ExtendedChronologyBlock.duration {N : ℕ} : ExtendedChronologyBlock N → ℝ≥0
  | .freeFlight T => T
  | .oneCollision T _ _ => T

/-- The genuine zero/one E domain, retaining all compact-flight tests
and both orientations of the other-pair exclusion. -/
def ExtendedChronologyBlock.domain {d N : ℕ} (ε : ℝ) :
    ExtendedChronologyBlock N → Set (Boltzmann.Configuration d N)
  | .freeFlight T => extendedFreeFlightDomain ε T
  | .oneCollision T i j => extendedOneCollisionChronologyDomain ε (T : ℝ) i j

/-- The actual geometric endpoint: free shear or the selected-pair
variable-time, variable-normal elastic-update branch. -/
def ExtendedChronologyBlock.endpoint {d N : ℕ} (ε : ℝ) :
    ExtendedChronologyBlock N → Boltzmann.Configuration d N → Boltzmann.Configuration d N
  | .freeFlight T => configurationFreeTransport (T : ℝ)
  | .oneCollision T i j => oneCollisionBranch ε (T : ℝ) i j

/-- Every actual E primitive chronology has an open source. -/
theorem ExtendedChronologyBlock.isOpen_domain
    {d N : ℕ} (ε : ℝ) (block : ExtendedChronologyBlock N) :
    IsOpen (block.domain (d := d) ε) := by
  cases block with
  | freeFlight T => exact isOpen_extendedFreeFlightDomain ε T
  | oneCollision T i j => exact isOpen_extendedOneCollisionChronologyDomain ε (T : ℝ) i j

/-- Continuity of the actual primitive on its open E source. -/
theorem ExtendedChronologyBlock.continuousOn_endpoint
    {d N : ℕ} (ε : ℝ) (block : ExtendedChronologyBlock N) :
    ContinuousOn (block.endpoint (d := d) ε) (block.domain ε) := by
  cases block with
  | freeFlight T =>
      exact (configurationFreeTransportContinuousLinearMap d N (T : ℝ)).continuous.continuousOn
  | oneCollision T i j =>
      exact (continuousOn_oneCollisionBranch ε (T : ℝ) i j).mono (fun _ domain => domain.2.2.2.1)

/-- The actual primitive is differentiable at each point of its open
chronology. No independent smooth-branch premise is inserted. -/
theorem ExtendedChronologyBlock.differentiableAt_endpoint
    {d N : ℕ} {ε : ℝ} (block : ExtendedChronologyBlock N)
    {Z : Boltzmann.Configuration d N} (domain : Z ∈ block.domain ε) :
    DifferentiableAt ℝ (block.endpoint ε) Z := by
  cases block with
  | freeFlight T => exact (hasFDerivAt_configurationFreeTransport (T : ℝ) Z).differentiableAt
  | oneCollision T i j =>
      exact (((contDiffOn_oneCollisionBranch ε (T : ℝ) i j) Z domain.2.2.2.1).contDiffAt
        ((isOpen_oneCollisionDomain ε (T : ℝ) i j).mem_nhds domain.2.2.2.1)).differentiableAt
          (by simp)

/-- The literal primitive differential has unit absolute determinant. -/
theorem ExtendedChronologyBlock.abs_det_fderiv_endpoint
    {d N : ℕ} {ε : ℝ} (block : ExtendedChronologyBlock N)
    {Z : Boltzmann.Configuration d N} (domain : Z ∈ block.domain ε) :
    |(fderiv ℝ (block.endpoint ε) Z).det| = 1 := by
  cases block with
  | freeFlight T =>
      change |(fderiv ℝ (configurationFreeTransport (T : ℝ)) Z).det| = 1
      rw [(hasFDerivAt_configurationFreeTransport (T : ℝ) Z).fderiv]
      change |LinearMap.det
        (configurationFreeTransportContinuousLinearMap d N (T : ℝ)).toLinearMap| = 1
      rw [det_configurationFreeTransportContinuousLinearMap]
      norm_num
  | oneCollision T i j =>
      change |LinearMap.det (fderiv ℝ (oneCollisionBranch ε (T : ℝ) i j) Z).toLinearMap| = 1
      rw [det_fderiv_oneCollisionBranch domain.1 i j domain.2.1 Z domain.2.2.2.1]
      norm_num

/-- Primitive injectivity is proved for the actual map on its geometric
domain, not for the global E flow on all configurations. -/
theorem ExtendedChronologyBlock.injOn_endpoint
    {d N : ℕ} (ε : ℝ) (block : ExtendedChronologyBlock N) :
    InjOn (block.endpoint (d := d) ε) (block.domain ε) := by
  cases block with
  | freeFlight T => exact (configurationFreeTransport_injective (T : ℝ)).injOn
  | oneCollision T i j =>
      intro Z domain W other same
      exact oneCollisionBranch_injOn domain.1 i j domain.2.1
        domain.2.2.2.1 other.2.2.2.1 same

/-- Every given actual E certificate recognizes the primitive endpoint
on the displayed chronology, including its incoming observation value. -/
theorem ExtendedChronologyBlock.endpoint_eq_trajectory
    {d N : ℕ} {ε : ℝ} (block : ExtendedChronologyBlock N)
    {Z : Boltzmann.Configuration d N} (certificate : ExtendedDynamicsCertificate ε Z)
    (domain : Z ∈ block.domain ε) :
    block.endpoint ε Z = certificate.trajectory block.duration := by
  cases block with
  | freeFlight T => exact (certificate.eq_freeTransport_of_freeFlightDomain domain T le_rfl).symm
  | oneCollision T i j => exact (certificate.oneCollisionChronology_endpoint domain).symm

/-- Actual chronological block durations, including the empty word. -/
def extendedChronologyWordDuration {N : ℕ} : List (ExtendedChronologyBlock N) → ℝ≥0
  | [] => 0
  | block :: word => block.duration + extendedChronologyWordDuration word

/-- Execute the actual primitive maps in their chronological list order. -/
def extendedChronologyWordEndpoint {d N : ℕ} (ε : ℝ) :
    List (ExtendedChronologyBlock N) →
      Boltzmann.Configuration d N → Boltzmann.Configuration d N
  | [] => id
  | block :: word => fun Z => extendedChronologyWordEndpoint ε word (block.endpoint ε Z)

/-- Each next E chronology is tested at the endpoint actually produced
by the preceding map. The empty domain is the whole configuration space. -/
def extendedChronologyWordDomain {d N : ℕ} (ε : ℝ) :
    List (ExtendedChronologyBlock N) → Set (Boltzmann.Configuration d N)
  | [] => univ
  | block :: word => block.domain ε ∩ block.endpoint ε ⁻¹' extendedChronologyWordDomain ε word

/-- The actual recursive E word domain is open. -/
theorem isOpen_extendedChronologyWordDomain
    {d N : ℕ} (ε : ℝ) (word : List (ExtendedChronologyBlock N)) :
    IsOpen (extendedChronologyWordDomain (d := d) ε word) := by
  induction word with
  | nil => exact isOpen_univ
  | cons block word ih =>
      exact (block.continuousOn_endpoint (d := d) ε).isOpen_inter_preimage
        (block.isOpen_domain ε) ih

/-- The endpoint of every finite E chronology is continuous on its
actual recursive source. This is not measurable selection of a word. -/
theorem continuousOn_extendedChronologyWordEndpoint
    {d N : ℕ} (ε : ℝ) (word : List (ExtendedChronologyBlock N)) :
    ContinuousOn (extendedChronologyWordEndpoint (d := d) ε word)
      (extendedChronologyWordDomain ε word) := by
  induction word with
  | nil => exact continuous_id.continuousOn
  | cons block word ih =>
      exact ih.comp ((block.continuousOn_endpoint ε).mono inter_subset_left)
        (fun _ member => member.2)

/-- The whole finite E word recognizes every actual certificate on its
recursive source. Each intermediate certificate is obtained by genuine
E time translation, without any extra history-erasure assumption. -/
theorem extendedChronologyWordEndpoint_eq_trajectory
    {d N : ℕ} {ε : ℝ} (word : List (ExtendedChronologyBlock N))
    {Z : Boltzmann.Configuration d N} (certificate : ExtendedDynamicsCertificate ε Z)
    (domain : Z ∈ extendedChronologyWordDomain ε word) :
    extendedChronologyWordEndpoint ε word Z =
      certificate.trajectory (extendedChronologyWordDuration word) := by
  induction word generalizing Z with
  | nil => exact certificate.initial.symm
  | cons block word ih =>
      have head := block.endpoint_eq_trajectory certificate domain.1
      have tail := ih (certificate.timeShift block.duration)
        (by simpa only [Set.mem_preimage, head] using domain.2)
      change extendedChronologyWordEndpoint ε word (block.endpoint ε Z) =
        certificate.trajectory (block.duration + extendedChronologyWordDuration word)
      rw [head]
      exact tail

end Boltzmann.HardSphere
