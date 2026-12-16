module

public import Boltzmann.HardSphere.AlexanderFiniteChronologyWord
public import Boltzmann.HardSphere.AlexanderOriginalOneCollisionEndcaps

/-!
# Constructed primitive chronology solutions with genuine free endpoint germs

Membership in each literal zero/one chronology block constructs a real path
satisfying the original local laws on an open neighborhood of its whole
closed horizon. The initial and terminal phases are exact, and both endpoint
germs are the literal free flights of those phases. The physical local laws
are conclusions of the geometric block membership, not fields assumed for
an aggregate source theorem.

For a free block the compact nonnegative-time condition is first translated
exactly to the real interval. Strict separation at its two endpoints gives
genuine free neighborhoods, which extend the whole compact interval. This
also works at duration zero. The one-collision case consumes the actual
piecewise candidate, its proved free endcaps, and its incoming root value.

No arbitrary empty word is declared physically realizable. Finite-word
concatenation, matching simultaneous blocks, and global existence are not
asserted by this primitive construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped NNReal Topology

/-- The compact zero-collision condition uses exactly the same real times
whether expressed on the nonnegative subtype or on `[0,T]` in the real line.
The closed zero endpoint, including the case `T = 0`, is preserved. -/
theorem mem_originalZeroCollisionChronologyDomain_iff_realWindow
    {d N : ℕ} {ε : ℝ} {T : ℝ≥0} {Z : Boltzmann.Configuration d N} :
    Z ∈ originalZeroCollisionChronologyDomain d N ε T ↔
      Z ∈ originalZeroCollisionRealWindowDomain d N ε 0 (T : ℝ) := by
  constructor
  · intro separated s hs i j distinct
    let t : ℝ≥0 := ⟨s, hs.1⟩
    exact separated t ⟨zero_le, hs.2⟩ i j distinct
  · intro separated t ht i j distinct
    exact separated (t : ℝ) ⟨t.property, ht.2⟩ i j distinct

private theorem freeTransport_from_terminal_phase
    {d N : ℕ} (T s : ℝ) (Z : Boltzmann.Configuration d N) :
    configurationFreeTransport s Z =
      configurationFreeTransport (s - T) (configurationFreeTransport T Z) := by
  funext k
  change freeTransport s (Z k) = freeTransport (s - T) (freeTransport T (Z k))
  rw [← freeTransport_add, sub_add_cancel]

/-- Genuine compact strict separation extends past both free endpoints.
The extension is derived from finite-pair continuity at the actual initial
and terminal phases, and includes zero-duration blocks without an artificial
positive-time assumption. -/
theorem exists_extendedZeroCollisionRealWindow_of_zeroChronology
    {d N : ℕ} {ε : ℝ} {T : ℝ≥0} {Z : Boltzmann.Configuration d N}
    (separated : Z ∈ originalZeroCollisionChronologyDomain d N ε T) :
    ∃ r₀ r₁ : ℝ, 0 < r₀ ∧ 0 < r₁ ∧
      Z ∈ originalZeroCollisionRealWindowDomain d N ε (-r₀) ((T : ℝ) + r₁) := by
  have realWindow := mem_originalZeroCollisionChronologyDomain_iff_realWindow.mp separated
  have initialStrict : ∀ i j : Fin N, i ≠ j → ε < dist (Z i).1 (Z j).1 := by
    intro i j distinct
    simpa only [configurationFreeTransport, freeTransport_zero] using
      realWindow 0 ⟨le_rfl, T.property⟩ i j distinct
  have terminalStrict : ∀ i j : Fin N, i ≠ j →
      ε < dist (configurationFreeTransport (T : ℝ) Z i).1
        (configurationFreeTransport (T : ℝ) Z j).1 := by
    intro i j distinct
    exact realWindow (T : ℝ) ⟨T.property, le_rfl⟩ i j distinct
  obtain ⟨r₀, p₀, initialFree⟩ :=
    exists_zeroCollisionRealWindow_of_strictSeparation initialStrict
  obtain ⟨r₁, p₁, terminalFree⟩ :=
    exists_zeroCollisionRealWindow_of_strictSeparation terminalStrict
  refine ⟨r₀, r₁, p₀, p₁, ?_⟩
  intro s hs i j distinct
  by_cases beforeZero : s < 0
  · exact initialFree s ⟨hs.1, beforeZero.le.trans p₀.le⟩ i j distinct
  · by_cases beforeTerminal : s ≤ (T : ℝ)
    · exact realWindow s ⟨le_of_not_gt beforeZero, beforeTerminal⟩ i j distinct
    · have elapsed : s - (T : ℝ) ∈ Icc (-r₁) r₁ := by
        constructor <;> linarith only [p₁, hs.2, le_of_not_ge beforeTerminal]
      have strict := terminalFree (s - (T : ℝ)) elapsed i j distinct
      rw [← freeTransport_from_terminal_phase (T : ℝ) s Z] at strict
      exact strict

/-- Every genuine zero/one block has a constructed local physical
realization on an open real interval containing its closed horizon.
The endpoint phases and full two-sided free germs are literal equalities.
Only geometric block membership and positive diameter are inputs; no
original trajectory, finite-window realization or future regularity is
assumed. A zero-duration free block still uses its strict-separation domain. -/
theorem OriginalChronologyBlock.exists_localRealization
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (block : OriginalChronologyBlock N)
    {Z : Boltzmann.Configuration d N} (member : Z ∈ block.domain ε) :
    ∃ (Γ : ℝ → Boltzmann.Configuration d N) (a b : ℝ),
      a < 0 ∧ (block.duration : ℝ) < b ∧
      OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b ∧
      Γ 0 = Z ∧ Γ (block.duration : ℝ) = block.endpoint ε Z ∧
      Γ =ᶠ[𝓝 (0 : ℝ)] (fun s => configurationFreeTransport s Z) ∧
      Γ =ᶠ[𝓝 (block.duration : ℝ)]
        (fun s => configurationFreeTransport (s - (block.duration : ℝ))
          (block.endpoint ε Z)) := by
  cases block with
  | freeFlight T =>
      obtain ⟨r₀, r₁, p₀, p₁, extended⟩ :=
        exists_extendedZeroCollisionRealWindow_of_zeroChronology member
      have timeNonempty : -r₀ < (T : ℝ) + r₁ := by
        linarith only [p₀, p₁, T.property]
      refine ⟨fun s => configurationFreeTransport s Z, -r₀, (T : ℝ) + r₁,
        neg_neg_of_pos p₀, lt_add_of_pos_right (T : ℝ) p₁,
        originalOnOpenInterval_configurationFreeTransport_of_realWindow hε
          timeNonempty extended, ?_, rfl, Filter.EventuallyEq.rfl, ?_⟩
      · funext k
        exact freeTransport_zero (Z k)
      · exact Filter.Eventually.of_forall (fun s => freeTransport_from_terminal_phase (T : ℝ) s Z)
  | oneCollision T i j =>
      obtain ⟨a, b, before, after, _contains, original⟩ :=
        oneCollisionRealCandidate_original_neighborhood_closedHorizon member
      exact ⟨oneCollisionRealCandidate ε i j Z, a, b, before, after, original,
        oneCollisionRealCandidate_initial member,
        oneCollisionRealCandidate_terminal member,
        oneCollisionRealCandidate_eventuallyEq_initialFreeTransport member,
        oneCollisionRealCandidate_eventuallyEq_terminalFreeTransport member⟩

end Boltzmann.HardSphere
