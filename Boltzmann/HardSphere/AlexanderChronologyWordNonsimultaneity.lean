module

public import Boltzmann.HardSphere.AlexanderChronologyBlockNonsimultaneity
public import Boltzmann.HardSphere.AlexanderOriginalFiniteWordRealization

/-!
# Nonsimultaneity on actual finite chronological histories

Induction follows each literal block endpoint, not a word of guessed event
counts. Actual local original uniqueness identifies that endpoint with the
given path. Time translation then applies the tail's geometric tests to the
same physical history. Actual ordered collision witnesses retain their
labels, normals and incoming phases under this translation.

The theorem covers the CLOSED sum-duration interval, including every free
join and zero-duration blocks. Nonemptiness is explicit because the empty
word's domain is unrestricted and cannot certify a regular initial phase.
The final existence statement constructs its local original from geometric
word membership; no replacement realization or nonsimultaneity is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

/-- Every actual local original in a nonempty geometric chronology
word is nonsimultaneous throughout the CLOSED physical sum-duration window.
All intermediate states and actual unordered event pairs are identified. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.noSimultaneous_on_chronologyWord
    {d N : ℕ} {ε a b : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (positive : 0 < ε) (word : List (OriginalChronologyBlock N))
    (nonempty : word ≠ []) (before : a < 0)
    (after : (originalChronologyWordDuration word : ℝ) < b)
    (member : Γ 0 ∈ originalChronologyWordDomain ε word) :
    ∀ t ∈ Icc (0 : ℝ) (originalChronologyWordDuration word : ℝ),
      ∀ (i j k l : Fin N) (ω ω' : Boltzmann.Velocity d),
        RealTimeOriginalCollisionAtPair ε Γ t i j ω →
        RealTimeOriginalCollisionAtPair ε Γ t k l ω' →
          (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  induction word generalizing a b Γ with
  | nil => exact False.elim (nonempty rfl)
  | cons block tail ih =>
      have tailNonnegative := (originalChronologyWordDuration tail).property
      have headAfter : (block.duration : ℝ) < b := by
        change (block.duration : ℝ) + (originalChronologyWordDuration tail : ℝ) < b at after
        linarith
      obtain ⟨endpoint, headUnique⟩ :=
        block.endpoint_and_noSimultaneous_on_window original positive before headAfter member.1
      by_cases emptyTail : tail = []
      · subst tail
        simpa only [originalChronologyWordDuration, add_zero] using headUnique
      · have shiftedBefore : a - (block.duration : ℝ) < 0 := by
          linarith [block.duration.property]
        have shiftedAfter : (originalChronologyWordDuration tail : ℝ) <
            b - (block.duration : ℝ) := by
          change (block.duration : ℝ) + (originalChronologyWordDuration tail : ℝ) < b at after
          linarith
        have shiftedMember : Γ ((block.duration : ℝ) + 0) ∈
            originalChronologyWordDomain ε tail := by
          rw [add_zero, ← endpoint]
          exact member.2
        have tailUnique := ih (original.translateTime (block.duration : ℝ)) emptyTail
          shiftedBefore shiftedAfter shiftedMember
        intro t time i j k l ω ω' first second
        by_cases inHead : t ≤ (block.duration : ℝ)
        · exact headUnique t ⟨time.1, inHead⟩ i j k l ω ω' first second
        · have elapsed : t - (block.duration : ℝ) ∈
              Icc (0 : ℝ) (originalChronologyWordDuration tail : ℝ) := by
            change (0 ≤ t ∧ t ≤ (block.duration : ℝ) +
              (originalChronologyWordDuration tail : ℝ)) at time
            constructor <;> linarith
          have clock : (block.duration : ℝ) + (t - (block.duration : ℝ)) = t := by ring
          apply tailUnique (t - (block.duration : ℝ)) elapsed i j k l ω ω'
          · apply RealTimeOriginalCollisionAtPair.translateTime (block.duration : ℝ)
              (t - (block.duration : ℝ))
            simpa only [clock] using first
          · apply RealTimeOriginalCollisionAtPair.translateTime (block.duration : ℝ)
              (t - (block.duration : ℝ))
            simpa only [clock] using second

/-- A nonempty actual geometric word constructs local original laws,
both exact endpoint phases and free germs, and unordered nonsimultaneity
on its CLOSED physical horizon. No dynamical certificate is an input. -/
theorem originalChronologyWord_nonsimultaneous_finiteWindowRealization
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) (word : List (OriginalChronologyBlock N))
    (nonempty : word ≠ []) {Z : Boltzmann.Configuration d N}
    (member : Z ∈ originalChronologyWordDomain ε word) :
    ∃ (Γ : ℝ → Boltzmann.Configuration d N) (a b : ℝ),
      a < 0 ∧ (originalChronologyWordDuration word : ℝ) < b ∧
      OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b ∧
      Γ 0 = Z ∧ Γ (originalChronologyWordDuration word : ℝ) =
        originalChronologyWordEndpoint ε word Z ∧
      Γ =ᶠ[𝓝 (0 : ℝ)] (fun s => configurationFreeTransport s Z) ∧
      Γ =ᶠ[𝓝 (originalChronologyWordDuration word : ℝ)]
        (fun s => configurationFreeTransport (s - (originalChronologyWordDuration word : ℝ))
          (originalChronologyWordEndpoint ε word Z)) ∧
      ∀ t ∈ Icc (0 : ℝ) (originalChronologyWordDuration word : ℝ),
        ∀ (i j k l : Fin N) (ω ω' : Boltzmann.Velocity d),
          RealTimeOriginalCollisionAtPair ε Γ t i j ω →
          RealTimeOriginalCollisionAtPair ε Γ t k l ω' →
            (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  obtain ⟨Γ, a, b, before, after, original, initial, terminal, initialGerm, terminalGerm⟩ :=
    originalChronologyWord_finiteWindowRealization positive word nonempty member
  refine ⟨Γ, a, b, before, after, original, initial, terminal, initialGerm, terminalGerm, ?_⟩
  exact original.noSimultaneous_on_chronologyWord positive word nonempty before after
    (by simpa only [initial] using member)

end Boltzmann.HardSphere
