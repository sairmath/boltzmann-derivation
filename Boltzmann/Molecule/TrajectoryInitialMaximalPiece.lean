module

public import Boltzmann.Molecule.TrajectoryPieceUniqueness
public import Boltzmann.Molecule.TrajectoryPieceVirtualPhaseContact

/-!
# A genuine initial maximal piece for every raw particle trajectory

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and the
maximal-linear-piece correspondence, printed pages 27--28. The existing
piece carrier is global on nonnegative time, is nonempty and order
connected, and its closure meets the closed horizon. A singleton at zero
is permitted by that exact definition; no positive interval is assumed.

For one actual particle, take the literal set of times t such that its
whole prefix [0,t] equals free transport of its actual phase at zero.
This set is downward closed, contains zero and carries exact free flight.
Any same-particle free-flight extension still contains zero, so its actual
virtual phase is forced to equal that same initial phase. Order
connectedness then places every earlier time in the extension, proving
that it was already contained in the literal prefix set. This establishes
GLOBAL maximality, without a maximal-piece existence premise or Zorn.

Uniqueness among all genuine maximal pieces with that particle and zero
membership follows from the actual shared-time uniqueness theorem. The
trajectory and horizon are arbitrary: no admissibility, endpoint
continuity, positive horizon, molecular alignment, physical event or
history oracle is used. This is a carrier existence theorem, not a claim
that an arbitrarily represented molecular bottom piece contains zero.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Every raw particle has a unique genuine global maximal linear piece
containing zero, even if its complete time carrier is the singleton zero. -/
theorem existsUnique_maximalTrajectoryLinearPiece_at_zero
    {d N : ℕ} (gamma : RawTrajectory d N) (horizon : ℝ≥0) (particle : Fin N) :
    ∃! piece : MaximalTrajectoryLinearPiece gamma horizon,
      piece.1.particle = particle ∧ (0 : ℝ≥0) ∈ piece.1.times := by
  let times : Set ℝ≥0 :=
    {time | ∀ query : ℝ≥0, query ≤ time →
      gamma query particle = Kinetic.freeTransport (query : ℝ) (gamma 0 particle)}
  have zeroIn : (0 : ℝ≥0) ∈ times := by
    intro query bound
    have zero : query = 0 := le_antisymm bound bot_le
    subst query
    simp only [NNReal.coe_zero, Kinetic.freeTransport_zero]
  have flight : ParticleFreeFlightOn gamma particle times :=
    particleFreeFlightOn_iff_exists_freeTransport.mpr
      ⟨gamma 0 particle, fun time member ↦ member time le_rfl⟩
  let piece : TrajectoryLinearPiece gamma horizon :=
    { particle := particle
      times := times
      nonempty := ⟨0, zeroIn⟩
      ordConnected := by
        constructor
        intro first _firstMember last lastMember middle between query bound
        exact lastMember query (bound.trans between.2)
      closureMeetsHorizon := ⟨0, subset_closure zeroIn, bot_le, bot_le⟩
      freeFlight := flight }
  have maximal : piece.IsMaximal := by
    rw [piece.isMaximal_iff]
    intro larger contains time member
    have sameParticle : particle = larger.particle := contains.1
    have zeroInLarger : (0 : ℝ≥0) ∈ larger.times := contains.2 zeroIn
    have phase : larger.virtualPhase = gamma 0 particle := by
      have initial := larger.eq_freeTransport_virtualPhase zeroInLarger
      rw [← sameParticle] at initial
      simpa only [NNReal.coe_zero, Kinetic.freeTransport_zero] using initial.symm
    change ∀ query : ℝ≥0, query ≤ time →
      gamma query particle = Kinetic.freeTransport (query : ℝ) (gamma 0 particle)
    intro query before
    have queryIn : query ∈ larger.times :=
      larger.ordConnected.out zeroInLarger member ⟨bot_le, before⟩
    calc
      gamma query particle = gamma query larger.particle :=
        congrArg (gamma query) sameParticle
      _ = Kinetic.freeTransport (query : ℝ) larger.virtualPhase :=
        larger.eq_freeTransport_virtualPhase queryIn
      _ = Kinetic.freeTransport (query : ℝ) (gamma 0 particle) := by rw [phase]
  refine ⟨⟨piece, maximal⟩, ⟨rfl, zeroIn⟩, ?_⟩
  intro other properties
  exact maximalTrajectoryLinearPiece_eq_of_mem other ⟨piece, maximal⟩
    properties.1 properties.2 zeroIn

end

end Boltzmann.Molecule
