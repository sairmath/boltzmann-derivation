module

public import Boltzmann.HardSphere.AlexanderChronologyWordNonsimultaneity
public import Boltzmann.HardSphere.AlexanderScatteringQuotientRealization
public import Boltzmann.HardSphere.AlexanderScatteringTimeShift

/-!
# Open geometric scattering words with constructed nonsimultaneous originals

Intersect an actual finite chronology word with the reversed past tail and
the future tail of its literal endpoint. Relative endpoint continuity proves
openness of this geometric cell. The earlier endpoint is strictly free, so
the genuine singleton-fiber quotient image is open as well.

For positive sum duration, the already constructed word realization and its
new actual unordered-event theorem give a whole-real nonsimultaneous original
by explicit scattering completion. No global realization or nonsimultaneity
certificate is supplied. These are cells based at the earlier FREE cut;
covering arbitrary incoming observation classes is a separate step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic
open scoped NNReal

/-- Literal geometric tests at both actual ends of a finite physical
word. Its sum duration is not silently required positive by this definition. -/
def alexanderNonsimultaneousScatteringWordDomain
    {d N : ℕ} (ε : ℝ) (word : List (OriginalChronologyBlock N)) :
    Set (Boltzmann.Configuration d N) :=
  (reverseConfigurationVelocities ⁻¹' alexanderNondegenerateFreeTailDomain d N ε) ∩
    (originalChronologyWordDomain ε word ∩
      originalChronologyWordEndpoint ε word ⁻¹' alexanderNondegenerateFreeTailDomain d N ε)

/-- Actual word endpoint continuity and the geometric open tail cells
make the SAME raw word cell open in finite Euclidean phase space. -/
theorem isOpen_alexanderNonsimultaneousScatteringWordDomain
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) (word : List (OriginalChronologyBlock N)) :
    IsOpen (alexanderNonsimultaneousScatteringWordDomain (d := d) ε word) := by
  exact ((isOpen_alexanderNondegenerateFreeTailDomain d N positive.le).preimage
    (contDiff_reverseConfigurationVelocities d N).continuous).inter
      ((continuousOn_originalChronologyWordEndpoint ε word).isOpen_inter_preimage
        (isOpen_originalChronologyWordDomain ε word)
        (isOpen_alexanderNondegenerateFreeTailDomain d N positive.le))

/-- The earlier phase of every scattering word is strictly separated.
This is an actual geometric conclusion, not a chosen quotient section. -/
theorem alexanderNonsimultaneousScatteringWordDomain_subset_strictSeparation
    {d N : ℕ} {ε : ℝ} (word : List (OriginalChronologyBlock N)) :
    alexanderNonsimultaneousScatteringWordDomain (d := d) ε word ⊆
      originalZeroCollisionChronologyDomain d N ε 0 := by
  intro Z member
  apply mem_originalZeroCollisionChronologyDomain_zero_iff.mpr
  intro i j different
  simpa only [configurationFreeTransport, freeTransport_zero] using
    alexander_strictFree_of_reversedTail member.1 (show (0 : ℝ) ≤ 0 from le_rfl) i j different

/-- Geometric word and tail tests construct a genuine whole-real
nonsimultaneous original through the displayed phase. Positive duration is
explicit; no claim is made for the unrestricted empty-word source. -/
theorem exists_nonsimultaneous_original_of_scatteringWord
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) (word : List (OriginalChronologyBlock N))
    (positiveDuration : 0 < originalChronologyWordDuration word)
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ alexanderNonsimultaneousScatteringWordDomain ε word) :
    ∃ Γ : ℝ → Boltzmann.Configuration d N,
      RealTimeOriginalHardSphereTrajectory ε Γ ∧ RealTimeNoSimultaneousCollisions ε Γ ∧
      Γ 0 = Z ∧ Γ (originalChronologyWordDuration word : ℝ) =
        originalChronologyWordEndpoint ε word Z ∧
      Γ (originalChronologyWordDuration word : ℝ) ∈ alexanderNondegenerateFreeTailDomain d N ε ∧
      reverseConfigurationVelocities (Γ 0) ∈ alexanderNondegenerateFreeTailDomain d N ε := by
  have nonempty : word ≠ [] := by
    rintro rfl
    exact (lt_irrefl (0 : ℝ≥0)) positiveDuration
  obtain ⟨Γ, a, b, before, after, original, initial, terminal, _initialGerm, _terminalGerm,
    noSimultaneous⟩ := originalChronologyWord_nonsimultaneous_finiteWindowRealization
      positive word nonempty member.2.1
  have order : (0 : ℝ) < (originalChronologyWordDuration word : ℝ) := positiveDuration
  have past : reverseConfigurationVelocities (Γ 0) ∈
      alexanderNondegenerateFreeTailDomain d N ε := by rw [initial]; exact member.1
  have future : Γ (originalChronologyWordDuration word : ℝ) ∈
      alexanderNondegenerateFreeTailDomain d N ε := by rw [terminal]; exact member.2.2
  let completed := alexanderScatteringCompletion Γ 0 (originalChronologyWordDuration word : ℝ)
  have same := alexanderScatteringCompletion_eqOn Γ 0 (originalChronologyWordDuration word : ℝ)
  have initialSame : completed 0 = Γ 0 := same ⟨le_rfl, order.le⟩
  have terminalSame : completed (originalChronologyWordDuration word : ℝ) =
      Γ (originalChronologyWordDuration word : ℝ) := same ⟨order.le, le_rfl⟩
  refine ⟨completed, original.original_scatteringCompletion positive order
    ⟨before, order.trans after⟩ ⟨before.trans order, after⟩ past future, ?_,
    initialSame.trans initial, terminalSame.trans terminal, ?_, ?_⟩
  · apply noSimultaneousCollisions_scatteringCompletion positive order.le past future
    intro t time
    exact noSimultaneous t ⟨time.1.le, time.2.le⟩
  · rw [terminalSame]
    exact future
  · rw [initialSame]
    exact past

/-- The exact canonical quotient image of the earlier free word cell. -/
def alexanderNonsimultaneousScatteringWordQuotientDomain
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) (word : List (OriginalChronologyBlock N)) :
    Set (AlexanderCollisionQuotient d N ε positive) :=
  alexanderFreeQuotientImage positive (alexanderNonsimultaneousScatteringWordDomain ε word)

/-- Singleton free fibers prove openness in the FULL existing collision
quotient, not in a new or reduced quotient topology. -/
theorem isOpen_alexanderNonsimultaneousScatteringWordQuotientDomain
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) (word : List (OriginalChronologyBlock N)) :
    IsOpen (alexanderNonsimultaneousScatteringWordQuotientDomain (d := d) positive word) :=
  isOpen_alexanderFreeQuotientImage positive
    (alexanderNonsimultaneousScatteringWordDomain_subset_strictSeparation word)
    (isOpen_alexanderNonsimultaneousScatteringWordDomain positive word)

/-- Every member of the earlier-cut quotient cell has a CONSTRUCTED
global nonsimultaneous original through its actual representative and both
literal tail states. This is not an assumed trajectory certificate. -/
theorem exists_nonsimultaneousOriginal_of_mem_scatteringWordQuotientDomain
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) (word : List (OriginalChronologyBlock N))
    (positiveDuration : 0 < originalChronologyWordDuration word)
    {q : AlexanderCollisionQuotient d N ε positive}
    (member : q ∈ alexanderNonsimultaneousScatteringWordQuotientDomain positive word) :
    ∃ (Γ : ℝ → Boltzmann.Configuration d N),
      RealTimeOriginalHardSphereTrajectory ε Γ ∧ RealTimeNoSimultaneousCollisions ε Γ ∧
      ∃ z : AlexanderOrdinaryConfiguration d N ε,
        Γ 0 = z.1.1 ∧ alexanderCollisionQuotientMk positive z = q ∧
        Γ (originalChronologyWordDuration word : ℝ) ∈ alexanderNondegenerateFreeTailDomain d N ε ∧
        reverseConfigurationVelocities (Γ 0) ∈ alexanderNondegenerateFreeTailDomain d N ε := by
  obtain ⟨z, geometric, represents⟩ := member
  obtain ⟨Γ, original, unique, initial, _terminal, future, past⟩ :=
    exists_nonsimultaneous_original_of_scatteringWord positive word positiveDuration geometric
  exact ⟨Γ, original, unique, z, initial, represents, future, past⟩

/-- The newly constructed word originals place each positive-duration
cell INSIDE the same already proved open invariant scattering domain.
Integer cuts are derived by enlarging the actual geometric tails. -/
theorem scatteringWordQuotientDomain_subset_scatteringDomain
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε)
    (word : List (OriginalChronologyBlock N))
    (positiveDuration : 0 < originalChronologyWordDuration word) :
    alexanderNonsimultaneousScatteringWordQuotientDomain positive word ⊆
      alexanderScatteringQuotientDomain (N := N) dimension positive := by
  intro q member
  obtain ⟨Γ, original, _unique, z, initial, represents, future, past⟩ :=
    exists_nonsimultaneousOriginal_of_mem_scatteringWordQuotientDomain
      positive word positiveDuration member
  obtain ⟨n, bound⟩ := exists_nat_gt ((originalChronologyWordDuration word : ℝ) + 1)
  have order : (0 : ℝ) < (originalChronologyWordDuration word : ℝ) := positiveDuration
  have positiveN : (0 : ℝ) < n := by linarith
  have tails := original.scatteringTails_extend positive order past future
    (show -(n : ℝ) ≤ 0 by linarith) (show (originalChronologyWordDuration word : ℝ) ≤ n by linarith)
  rw [← represents]
  exact mem_scatteringQuotientDomain_of_realTimeOriginal dimension positive original z initial n
    (by exact_mod_cast positiveN) tails.1 tails.2

end Boltzmann.HardSphere
