module

public import Boltzmann.HardSphere.AlexanderTruncatedChronologyWord

/-!
# Derivatives and injectivity of actual finite truncated chronologies

The chain rule follows the same phase and history-dependent source as
physical recognition. It does not assert global injectivity of the flow.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set

/-- The literal finite endpoint has an ambient derivative on its source. -/
theorem differentiableAt_alexanderTruncatedChronologyEndpoint
    {d N Λ Γ : ℕ} {ε : ℝ} (blocks : List (AlexanderTruncatedChronologyBlock N))
    {word : List (AlexanderBackwardPair N)} {Z : Boltzmann.Configuration d N}
    (domain : Z ∈ alexanderTruncatedChronologyDomain ε Λ Γ blocks word) :
    DifferentiableAt ℝ (alexanderTruncatedChronologyEndpoint ε blocks) Z := by
  induction blocks generalizing word Z with
  | nil => exact differentiableAt_id
  | cons block blocks ih => exact (ih domain.2).comp Z (block.differentiableAt_endpoint domain.1)

/-- Actual composition of the primitive derivatives has unit absolute
determinant, with no local-volume law supplied as a premise. -/
theorem abs_det_fderiv_alexanderTruncatedChronologyEndpoint
    {d N Λ Γ : ℕ} {ε : ℝ} (blocks : List (AlexanderTruncatedChronologyBlock N))
    {word : List (AlexanderBackwardPair N)} {Z : Boltzmann.Configuration d N}
    (domain : Z ∈ alexanderTruncatedChronologyDomain ε Λ Γ blocks word) :
    |(fderiv ℝ (alexanderTruncatedChronologyEndpoint ε blocks) Z).det| = 1 := by
  induction blocks generalizing word Z with
  | nil =>
      change |(fderiv ℝ id Z).det| = 1
      rw [fderiv_id]
      change |LinearMap.det (LinearMap.id : Boltzmann.Configuration d N →ₗ[ℝ]
        Boltzmann.Configuration d N)| = 1
      simp
  | cons block blocks ih =>
      change |(fderiv ℝ ((alexanderTruncatedChronologyEndpoint ε blocks) ∘ block.endpoint ε) Z).det| = 1
      rw [fderiv_comp Z (differentiableAt_alexanderTruncatedChronologyEndpoint blocks domain.2)
        (block.differentiableAt_endpoint domain.1)]
      change |LinearMap.det
        ((fderiv ℝ (alexanderTruncatedChronologyEndpoint ε blocks) (block.endpoint ε Z)).toLinearMap.comp
          (fderiv ℝ (block.endpoint ε) Z).toLinearMap)| = 1
      rw [LinearMap.det_comp, abs_mul]
      change |(fderiv ℝ (alexanderTruncatedChronologyEndpoint ε blocks) (block.endpoint ε Z)).det| *
        |(fderiv ℝ (block.endpoint ε) Z).det| = 1
      rw [ih domain.2, block.abs_det_fderiv_endpoint domain.1, mul_one]

/-- Injectivity belongs to a fixed physical branch on its recursive source,
not to the complete many-to-one truncated dynamics. -/
theorem injOn_alexanderTruncatedChronologyEndpoint {d N : ℕ} (ε : ℝ) (Λ Γ : ℕ)
    (blocks : List (AlexanderTruncatedChronologyBlock N)) (word : List (AlexanderBackwardPair N)) :
    InjOn (alexanderTruncatedChronologyEndpoint (d := d) ε blocks)
      (alexanderTruncatedChronologyDomain ε Λ Γ blocks word) := by
  induction blocks generalizing word with
  | nil => exact Function.injective_id.injOn
  | cons block blocks ih =>
      intro Z domain W other same
      exact block.injOn_endpoint ε Λ Γ word domain.1 other.1 (ih _ domain.2 other.2 same)

end Boltzmann.HardSphere
