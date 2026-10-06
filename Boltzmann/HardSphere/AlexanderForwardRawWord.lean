module

public import Boltzmann.HardSphere.AlexanderExtendedOutgoingRecognition
public import Boltzmann.HardSphere.AlexanderOneCollisionRawSmooth
public import Boltzmann.HardSphere.AlexanderOneCollisionBoundaryAlgebra

/-!
# Actual finite trajectories as smooth raw forward collision words

Each selected-pair branch has observation clock ZERO. It therefore returns
the virtual time-zero origin of the new outgoing affine line. Executing
these maps chronologically and then transporting to the actual observation
recovers that observation. The list is stored in reverse chronological
order, matching the genuine actual-collision carrier API.

Raw branch domains require nonzero speed and discriminant, not positive
root time. Thus actual collisions at time zero are included. No geometric
pair-uniqueness assumption or conull restriction is needed for the actual
representation theorem. This is a smooth covering formula, not a claim
that arbitrary raw branches satisfy the governing rule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic
open scoped NNReal

/-- Execute a reverse-stored physical pair word chronologically. A raw
zero-observation branch records each new affine line at virtual time zero. -/
def alexanderForwardRawWordOrigin {d N : ℕ} (ε : ℝ) :
    List (AlexanderBackwardPair N) → Boltzmann.Configuration d N → Boltzmann.Configuration d N
  | [] => id
  | p :: word => fun Z => oneCollisionBranch ε 0 p.1.1 p.1.2
      (alexanderForwardRawWordOrigin ε word Z)

/-- Every raw branch is tested at its actual preceding virtual origin.
Zero collision roots are allowed; only analytic degeneracies are excluded. -/
def alexanderForwardRawWordDomain {d N : ℕ} (ε : ℝ) :
    List (AlexanderBackwardPair N) → Set (Boltzmann.Configuration d N)
  | [] => univ
  | p :: word => alexanderForwardRawWordDomain ε word ∩
      alexanderForwardRawWordOrigin ε word ⁻¹' oneCollisionRawDomain ε p.1.1 p.1.2

/-- The actual raw forward word is differentiable on its recursive
analytic carrier. No physical word-selection measurability is assumed. -/
theorem differentiableOn_alexanderForwardRawWordOrigin
    {d N : ℕ} (ε : ℝ) (word : List (AlexanderBackwardPair N)) :
    DifferentiableOn ℝ (alexanderForwardRawWordOrigin (d := d) ε word)
      (alexanderForwardRawWordDomain ε word) := by
  induction word with
  | nil => exact differentiable_id.differentiableOn
  | cons p word ih =>
      exact ((contDiffOn_oneCollisionBranch_rawDomain ε 0 p.1.1 p.1.2).differentiableOn
        (by simp)).comp (ih.mono inter_subset_left) (fun _ domain => domain.2)

/-- The true finite event word is a smooth raw forward representation
of the actual incoming observation. A time-zero event is included when
strictly before the observation; an event at the observation is excluded. -/
theorem ActualBackwardCollisionWord.forward_origin
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (hε : 0 < ε) (admissible : AdmissibleTrajectory ε γ)
    (flight : FreeFlightTrajectory ε γ)
    {T : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε γ T word) :
    γ 0 ∈ alexanderForwardRawWordDomain ε word ∧
      alexanderForwardRawWordOrigin ε word (γ 0) =
        configurationFreeTransport (-(T : ℝ)) (γ T) := by
  induction actual with
  | nil none =>
      exact ⟨Set.mem_univ _, (backwardFreeTransport_eq_initial_of_noCollision admissible flight _ none).symm⟩
  | @cons T a word p ω gap collision _earlier ih =>
      let V := alexanderForwardRawWordOrigin ε word (γ 0)
      have atA : configurationFreeTransport (a : ℝ) V = γ a := by
        rw [show V = configurationFreeTransport (-(a : ℝ)) (γ a) from ih.2]
        funext k
        simp only [configurationFreeTransport, ← freeTransport_add, add_neg_cancel, freeTransport_zero]
      have contact : ContactAtNormal ε (freeTransport (a : ℝ) (V p.1.1)).1
          (freeTransport (a : ℝ) (V p.1.2)).1 ω := by
        change ContactAtNormal ε (configurationFreeTransport (a : ℝ) V p.1.1).1
          (configurationFreeTransport (a : ℝ) V p.1.2).1 ω
        rw [atA]
        exact collision.precollisional.2.1
      have incoming : collisionCoefficient (V p.1.1).2 (V p.1.2).2 ω < 0 := by
        change collisionCoefficient (configurationFreeTransport (a : ℝ) V p.1.1).2
          (configurationFreeTransport (a : ℝ) V p.1.2).2 ω < 0
        rw [atA]
        exact collisionCoefficient_lt_zero_of_collisionAtPair admissible collision
      have data := oneCollision_rawData_of_strictContact hε V p.1.1 p.1.2 ω contact incoming
      refine ⟨⟨ih.1, data.2.2.1.ne', data.2.2.2.ne'⟩, ?_⟩
      change oneCollisionBranch ε 0 p.1.1 p.1.2 V = _
      rw [oneCollisionBranch_raw_eq_of_strictContact hε V p.1.1 p.1.2 (ne_of_lt p.2)
        ω contact incoming, zero_sub, atA,
        forwardFreeTransport_eq_collisionUpdate_of_gap hε admissible flight gap collision]
      funext k
      change freeTransport (-(a : ℝ)) _ = freeTransport (-(T : ℝ))
        (freeTransport ((T : ℝ) - (a : ℝ)) _)
      rw [← freeTransport_add]
      congr 1
      ring

/-- Every actual E certificate admits one of these countably many
smooth raw forward formulas. Finiteness comes from the proved BFK result,
including certificates starting at incoming contacts or nongeneric states. -/
theorem ExtendedDynamicsCertificate.exists_forwardRawWord
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z) (T : ℝ≥0) :
    ∃ word : List (AlexanderBackwardPair N), Z ∈ alexanderForwardRawWordDomain ε word ∧
      certificate.trajectory T = configurationFreeTransport (T : ℝ)
        (alexanderForwardRawWordOrigin ε word Z) := by
  have finite := certificate.satisfiesBFKCollisionBound.collisionTimesFinite.inter_of_left (Iio T)
  obtain ⟨word, actual, _⟩ := exists_actualBackwardCollisionWord_of_finite T finite
  have forward := actual.forward_origin certificate.diameter_positive certificate.admissible
    certificate.freeFlightTrajectory
  rw [certificate.initial] at forward
  refine ⟨word, forward.1, ?_⟩
  rw [forward.2]
  funext k
  simp only [configurationFreeTransport, ← freeTransport_add, add_neg_cancel, freeTransport_zero]

end Boltzmann.HardSphere
