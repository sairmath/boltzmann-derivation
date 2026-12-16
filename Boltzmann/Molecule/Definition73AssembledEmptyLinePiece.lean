module

public import Boltzmann.Molecule.Definition73AssembledLineTrajectory
public import Boltzmann.Molecule.TrajectoryPieceUniqueness
public import Boltzmann.Molecule.TrajectoryPieceVirtualPhaseContact

/-!
# The actual global maximal piece of an assembled empty line

Locked source: arXiv:2408.07818v3, Definition 3.1(1b), (2), (4),
Definitions 3.7--3.8 and Remark 7.4(1), printed pages 25--28 and 64--65.
An original empty line of the actual all-line assembly follows its own
bottom-edge phase at every nonnegative time. Its complete global carrier
is therefore `Set.univ`, not the selected closed horizon. This carrier
meets every nonnegative horizon at zero, including a zero horizon.

The existing maximal-piece uniqueness theorem excludes every other
maximal piece of this same normalized particle, not only other pieces
whose carriers have already been assumed to be universal. The virtual
time-zero phase is derived from the actual zero-time reader.

All original line labels, edge phases and real atom times are retained.
No diameter, contact, time-order, time-injectivity, atom-nonemptiness,
admissibility, or additional affine-phase premise is used. This supplies
the empty-line part of a future maximal-piece construction, not a
complete topological reduction or physical-indicator equivalence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Every original empty line has exactly one global maximal piece at
its actual normalized label. Its entire time carrier and virtual phase
are identified, for every horizon including zero. -/
theorem exists_unique_maximalPiece_definition73AssembledTrajectory_of_empty
    {M : RawIncidence} {d : ℕ}
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) (line : M.Line)
    (hempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd)
    (horizon : ℝ≥0) :
    ∃ piece : MaximalTrajectoryLinearPiece
        (hpath.definition73AssembledTrajectory labels phases times) horizon,
      piece.1.particle = labels line ∧
      piece.1.times = Set.univ ∧
      piece.1.virtualPhase = phases (hpath.lineEnds.bottomEndOf line).1 ∧
      ∀ other : MaximalTrajectoryLinearPiece
          (hpath.definition73AssembledTrajectory labels phases times) horizon,
        other.1.particle = labels line → other = piece := by
  let gamma := hpath.definition73AssembledTrajectory labels phases times
  let phase := phases (hpath.lineEnds.bottomEndOf line).1
  have reader (query : ℝ≥0) :
      gamma query (labels line) = Kinetic.freeTransport (query : ℝ) phase := by
    exact (hpath.definition73AssembledTrajectory_line labels phases times query line).trans
      (hpath.definition73LinePhasePath_of_empty line hempty phases times (query : ℝ))
  let piece : TrajectoryLinearPiece gamma horizon :=
    { particle := labels line
      times := Set.univ
      nonempty := ⟨0, Set.mem_univ _⟩
      ordConnected := Set.ordConnected_univ
      closureMeetsHorizon :=
        ⟨0, subset_closure (Set.mem_univ _), le_rfl, zero_le⟩
      freeFlight := particleFreeFlightOn_iff_exists_freeTransport.mpr
        ⟨phase, fun query _ ↦ reader query⟩ }
  have maximal : piece.IsMaximal := by
    apply (piece.isMaximal_iff).mpr
    intro larger _ query _
    exact Set.mem_univ query
  have virtualPhase : piece.virtualPhase = phase := by
    have actual := piece.eq_freeTransport_virtualPhase
      (time := 0) (show (0 : ℝ≥0) ∈ piece.times from Set.mem_univ _)
    change gamma 0 (labels line) = Kinetic.freeTransport (0 : ℝ) piece.virtualPhase at actual
    have initial := reader 0
    simp only [NNReal.coe_zero, Kinetic.freeTransport_zero] at actual initial
    exact actual.symm.trans initial
  refine ⟨⟨piece, maximal⟩, rfl, rfl, virtualPhase, ?_⟩
  intro other particle
  obtain ⟨query, member⟩ := other.1.nonempty
  exact maximalTrajectoryLinearPiece_eq_of_mem other ⟨piece, maximal⟩
    particle member (Set.mem_univ query)

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
