module

public import Boltzmann.HardSphere.AlexanderOriginalZeroChart
public import Boltzmann.HardSphere.AlexanderOriginalOneCollisionDerivative

/-!
# Finite chronological words of actual zero- and one-collision charts

Every primitive below is a literal existing physical chart: either free
transport on the whole-horizon strict-separation domain, or the actual
variable-time, variable-normal one-collision branch on its full chronology
domain. A word is executed from left to right. Its recursive domain tests
each next physical chart at the endpoint actually produced by the previous
charts; it is not an intersection of unrelated initial-state domains.

The domain is open and the endpoint map is continuous on it. Physical
identification with the original flow is asserted only on the exact
OriginalDynamicsExistsAt source. Forward invariance of that existence
domain justifies every recursive comparison. In particular, no candidate
word is assumed to be a globally original trajectory, and openness of the
word domain is not promoted to original existence throughout that domain.

One-collision blocks retain 0 < tau < T and free endpoints. Their collision
value is the incoming value supplied by the existing actual chronology
proof; thus no terminal collision at T is moved across the half-open
[0,T) counting convention. Zero-duration free blocks and the empty word
are retained explicitly. No word-selection, cover, partition, or complete
finite-time openness theorem is claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- A fixed-duration actual chronology block. The one-collision constructor
keeps both ordered labels; its domain excludes equal labels and retains
the existing unordered-pair exclusion and oriented normal calculation. -/
inductive OriginalChronologyBlock (N : ℕ) where
  | freeFlight (T : ℝ≥0)
  | oneCollision (T : ℝ≥0) (i j : Fin N)

/-- The exact nonnegative duration of a physical chronology block. -/
def OriginalChronologyBlock.duration {N : ℕ} : OriginalChronologyBlock N → ℝ≥0
  | .freeFlight T => T
  | .oneCollision T _ _ => T

/-- The literal zero/one physical chronology domain, with all whole-flight
separation tests preserved. No generic continuity or realization field
is supplied in place of those actual geometric conditions. -/
def OriginalChronologyBlock.domain {d N : ℕ} (ε : ℝ) :
    OriginalChronologyBlock N → Set (Boltzmann.Configuration d N)
  | .freeFlight T => originalZeroCollisionChronologyDomain d N ε T
  | .oneCollision T i j => oneCollisionChronologyDomain ε (T : ℝ) i j

/-- The actual endpoint map of each physical primitive: free transport,
or the already defined variable-contact-time elastic collision branch. -/
def OriginalChronologyBlock.endpoint {d N : ℕ} (ε : ℝ) :
    OriginalChronologyBlock N → Boltzmann.Configuration d N → Boltzmann.Configuration d N
  | .freeFlight T => configurationFreeTransport (T : ℝ)
  | .oneCollision T i j => oneCollisionBranch ε (T : ℝ) i j

/-- A one-collision block has a genuinely interior strictly positive event
time. In particular its event belongs to [0,T), never to the terminal
endpoint, and its ordered labels are distinct. -/
theorem OriginalChronologyBlock.oneCollision_event_time
    {d N : ℕ} {ε : ℝ} {T : ℝ≥0} {i j : Fin N}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ (OriginalChronologyBlock.oneCollision T i j).domain ε) :
    0 < ε ∧ i ≠ j ∧ 0 < oneCollisionTime ε i j Z ∧
      oneCollisionTime ε i j Z < (T : ℝ) :=
  ⟨member.1, member.2.1, member.2.2.2.1.2.2.1, member.2.2.2.1.2.2.2⟩

/-- Every primitive physical chronology domain is open in the ambient
finite Euclidean configuration space. -/
theorem OriginalChronologyBlock.isOpen_domain
    {d N : ℕ} (ε : ℝ) (block : OriginalChronologyBlock N) :
    IsOpen (block.domain (d := d) ε) := by
  cases block with
  | freeFlight T => exact isOpen_originalZeroCollisionChronologyDomain d N ε T
  | oneCollision T i j => exact isOpen_oneCollisionChronologyDomain ε (T : ℝ) i j

/-- The primitive endpoint is continuous on its actual chronology domain.
The one-collision branch uses its proved smooth variable-time/normal map;
its continuity is not an input to this physical declaration. -/
theorem OriginalChronologyBlock.continuousOn_endpoint
    {d N : ℕ} (ε : ℝ) (block : OriginalChronologyBlock N) :
    ContinuousOn (block.endpoint (d := d) ε) (block.domain ε) := by
  cases block with
  | freeFlight T =>
      exact (configurationFreeTransportContinuousLinearMap d N (T : ℝ)).continuous.continuousOn
  | oneCollision T i j =>
      exact (continuousOn_oneCollisionBranch ε (T : ℝ) i j).mono
        (fun _ member => member.2.2.2.1)

/-- On the exact original existence source, each literal physical block
endpoint equals the true original phase at the same duration. No equality
is asserted for a raw stationary fallback outside that source. -/
theorem OriginalChronologyBlock.endpoint_eq_originalFlow
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (block : OriginalChronologyBlock N)
    {Z : Boltzmann.Configuration d N} (member : Z ∈ block.domain ε)
    (existsPath : OriginalDynamicsExistsAt ε Z) :
    block.endpoint ε Z = alexanderOriginalFlow ε block.duration Z := by
  cases block with
  | freeFlight T =>
      exact (alexanderOriginalFlow_eq_freeTransport_of_zeroChronology hε existsPath member).symm
  | oneCollision T i j =>
      have same := alexanderOriginalFlow_eq_oneCollisionBranch_of_chronology member existsPath
      simpa only [OriginalChronologyBlock.endpoint, OriginalChronologyBlock.duration,
        Real.toNNReal_coe] using same.symm

/-- The sum of the actual fixed block durations, in their chronological
list order. The empty word has duration zero. -/
def originalChronologyWordDuration {N : ℕ} : List (OriginalChronologyBlock N) → ℝ≥0
  | [] => 0
  | block :: word => block.duration + originalChronologyWordDuration word

/-- Execute each actual endpoint in chronological order. In a cons word,
the head is executed first and its actual output is fed to the tail. -/
def originalChronologyWordEndpoint {d N : ℕ} (ε : ℝ) :
    List (OriginalChronologyBlock N) →
      Boltzmann.Configuration d N → Boltzmann.Configuration d N
  | [] => id
  | block :: word => fun Z => originalChronologyWordEndpoint ε word (block.endpoint ε Z)

/-- The state-dependent physical word domain: the current state must lie
in the head's actual chronology domain, and the endpoint of that head must
lie in the recursively defined tail domain. -/
def originalChronologyWordDomain {d N : ℕ} (ε : ℝ) :
    List (OriginalChronologyBlock N) → Set (Boltzmann.Configuration d N)
  | [] => univ
  | block :: word => block.domain ε ∩
      block.endpoint ε ⁻¹' originalChronologyWordDomain ε word

/-- Finite chronological composition of the actual zero/one cells has an
open domain. This uses relative continuity on each actual head domain,
not unsupported ambient continuity of a singular collision branch. -/
theorem isOpen_originalChronologyWordDomain
    {d N : ℕ} (ε : ℝ) (word : List (OriginalChronologyBlock N)) :
    IsOpen (originalChronologyWordDomain (d := d) ε word) := by
  induction word with
  | nil => exact isOpen_univ
  | cons block word ih =>
      exact (block.continuousOn_endpoint (d := d) ε).isOpen_inter_preimage
        (block.isOpen_domain ε) ih

/-- The genuine finite-word endpoint is continuous on its recursive
physical domain. Every state-dependent next-domain test is retained in
the composition's MapsTo proof. -/
theorem continuousOn_originalChronologyWordEndpoint
    {d N : ℕ} (ε : ℝ) (word : List (OriginalChronologyBlock N)) :
    ContinuousOn (originalChronologyWordEndpoint (d := d) ε word)
      (originalChronologyWordDomain ε word) := by
  induction word with
  | nil => exact continuous_id.continuousOn
  | cons block word ih =>
      exact ih.comp ((block.continuousOn_endpoint ε).mono inter_subset_left)
        (fun _ member => member.2)

/-- On its recursive physical word domain intersected with the exact
original existence source, the finite chronological endpoint equals the
true original flow at the sum of block durations. Existence at each
intermediate state is proved by actual forward invariance, not inserted
as a separate word-realization premise. -/
theorem originalChronologyWordEndpoint_eq_originalFlow
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (word : List (OriginalChronologyBlock N))
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ originalChronologyWordDomain ε word)
    (existsPath : OriginalDynamicsExistsAt ε Z) :
    originalChronologyWordEndpoint ε word Z =
      alexanderOriginalFlow ε (originalChronologyWordDuration word) Z := by
  induction word generalizing Z with
  | nil =>
      exact (alexanderOriginalFlow_zero ε Z).symm
  | cons block word ih =>
      have head := block.endpoint_eq_originalFlow hε member.1 existsPath
      have nextExists : OriginalDynamicsExistsAt ε (block.endpoint ε Z) := by
        rw [head]
        exact existsPath.flow block.duration
      have tail := ih member.2 nextExists
      change originalChronologyWordEndpoint ε word (block.endpoint ε Z) =
        alexanderOriginalFlow ε (block.duration + originalChronologyWordDuration word) Z
      rw [tail, head, alexanderOriginalFlow_add hε]

end Boltzmann.HardSphere
