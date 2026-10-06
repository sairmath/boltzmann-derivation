module

public import Boltzmann.Molecule.TrajectoryPieceUniqueness
public import Boltzmann.Molecule.TrajectoryPieceVirtualPhaseContact
public import Mathlib.Order.Interval.Set.OrdConnectedComponent

/-!
# A genuine global maximal piece through any time in the closed horizon

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, printed
pages 27--28. The existing trajectory-piece carrier is global on
nonnegative time and need only have closure meeting the closed horizon.
In particular, singleton carriers are permitted by the actual definition.

At a specified time t, take the literal set of endpoints s for which every
query between t and s is free transport of the actual phase at t. The
proof identifies this set exactly with the order-connected component of
the corresponding zero-time orbit locus. This supplies connectedness and
the existing exact free-flight predicate, not a weaker affine surrogate.

Every same-particle extension contains t, so its actual virtual phase is
forced to be inverse free transport of the path value at t. Connectedness
then puts every intervening query in that same orbit locus, proving genuine
GLOBAL maximality. The hypothesis t <= horizon supplies only relevance to
the original closed horizon; it does not truncate the carrier.

No admissibility, collision, continuity, nontrivial interval, positive
horizon, prescribed dynamics, or molecular alignment is assumed. The
actual same-time maximal-piece theorem gives uniqueness, including a
singleton at t and either endpoint of the closed horizon.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Every particle of an arbitrary raw trajectory has a unique genuine
global maximal piece containing any specified time in the closed horizon. -/
theorem existsUnique_maximalTrajectoryLinearPiece_through_time
    {d N : ℕ} (gamma : RawTrajectory d N) (horizon : ℝ≥0) (particle : Fin N)
    (time : ℝ≥0) (htime : time ≤ horizon) :
    ∃! piece : MaximalTrajectoryLinearPiece gamma horizon,
      piece.1.particle = particle ∧ time ∈ piece.1.times := by
  let phase : PhasePoint d :=
    Kinetic.freeTransport (-(time : ℝ)) (gamma time particle)
  let locus : Set ℝ≥0 :=
    {query | gamma query particle = Kinetic.freeTransport (query : ℝ) phase}
  let times : Set ℝ≥0 :=
    {endpoint | ∀ query ∈ Set.uIcc time endpoint,
      gamma query particle =
        Kinetic.freeTransport ((query : ℝ) - (time : ℝ)) (gamma time particle)}
  have orbit (query : ℝ≥0) :
      Kinetic.freeTransport (query : ℝ) phase =
        Kinetic.freeTransport ((query : ℝ) - (time : ℝ)) (gamma time particle) := by
    simpa only [phase, sub_eq_add_neg] using
      (Kinetic.freeTransport_add (query : ℝ) (-(time : ℝ)) (gamma time particle)).symm
  have component : times = Set.ordConnectedComponent locus time := by
    ext endpoint
    change (∀ query ∈ Set.uIcc time endpoint,
      gamma query particle =
        Kinetic.freeTransport ((query : ℝ) - (time : ℝ)) (gamma time particle)) ↔
      ∀ query ∈ Set.uIcc time endpoint,
        gamma query particle = Kinetic.freeTransport (query : ℝ) phase
    constructor
    · intro member query between
      exact (member query between).trans (orbit query).symm
    · intro member query between
      exact (member query between).trans (orbit query)
  have timeIn : time ∈ times := by
    rw [component, Set.self_mem_ordConnectedComponent]
    change gamma time particle = Kinetic.freeTransport (time : ℝ) phase
    rw [orbit, sub_self, Kinetic.freeTransport_zero]
  have flight : ParticleFreeFlightOn gamma particle times := by
    apply particleFreeFlightOn_iff_exists_freeTransport.mpr
    refine ⟨phase, ?_⟩
    intro query member
    rw [component] at member
    exact (Set.ordConnectedComponent_subset (s := locus) (x := time)) member
  let piece : TrajectoryLinearPiece gamma horizon :=
    { particle := particle
      times := times
      nonempty := ⟨time, timeIn⟩
      ordConnected := by rw [component]; infer_instance
      closureMeetsHorizon := ⟨time, subset_closure timeIn, bot_le, htime⟩
      freeFlight := flight }
  have maximal : piece.IsMaximal := by
    rw [piece.isMaximal_iff]
    intro larger contains endpoint member
    have sameParticle : particle = larger.particle := contains.1
    have timeInLarger : time ∈ larger.times := contains.2 timeIn
    have phaseEq : larger.virtualPhase = phase := by
      change larger.freeFlight.virtualPhase =
        Kinetic.freeTransport (-(time : ℝ)) (gamma time particle)
      rw [larger.freeFlight.virtualPhase_eq_freeTransport_neg timeInLarger, sameParticle]
    have largerSubset : larger.times ⊆ locus := by
      intro query queryIn
      change gamma query particle = Kinetic.freeTransport (query : ℝ) phase
      calc
        gamma query particle = gamma query larger.particle :=
          congrArg (gamma query) sameParticle
        _ = Kinetic.freeTransport (query : ℝ) larger.virtualPhase :=
          larger.eq_freeTransport_virtualPhase queryIn
        _ = Kinetic.freeTransport (query : ℝ) phase := by rw [phaseEq]
    change endpoint ∈ times
    rw [component]
    exact (larger.ordConnected.uIcc_subset timeInLarger member).trans largerSubset
  refine ⟨⟨piece, maximal⟩, ⟨rfl, timeIn⟩, ?_⟩
  intro other properties
  exact maximalTrajectoryLinearPiece_eq_of_mem other ⟨piece, maximal⟩
    properties.1 properties.2 timeIn

end

end Boltzmann.Molecule
