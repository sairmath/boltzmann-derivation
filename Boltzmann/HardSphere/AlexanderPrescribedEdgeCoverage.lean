module

public import Boltzmann.HardSphere.AlexanderPrescribedEdgeIntervals

/-!
# Actual pointwise exhaustion by named incoming edge pieces

The literal time slots exhaust every observation of every original particle.
Each slot has its actual named edge and proved physical interval inclusion.
Conversely every named edge piece has an ACTUAL time in the closed window;
the proof does not replace this by closure-only contact at the terminal time.
Shared-time maximality then exhausts precisely the incoming piece carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Classical
open scoped NNReal

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

open Boltzmann.HardSphere Set

variable {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
  {d : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d data.incidence.lineCount ε}
  {Z : Boltzmann.Configuration d data.incidence.lineCount}
  (certificate : ModifiedDynamicsCertificate ε Pro Z)
  {T : ℝ≥0} {word : List (AlexanderBackwardPair data.incidence.lineCount)}
  {completed : AtomSubmolecule data}
  (actual : ActualBackwardCollisionWord ε certificate.trajectory T word)
  (parsed : AlexanderPrescribedWordParse data labels word completed) (source : data.WellFormed)

local notation "M" => incidence data completed
local notation "clock" => eventTime actual parsed source.parentAcyclic
local notation "pieces" => edgePiece certificate actual parsed source

/-- Every actual observation of every original particle belongs to one of
its own named prefix edge pieces, including the incoming terminal value. -/
theorem exists_edgePiece_at (line : data.incidence.Line) {t : ℝ≥0} (within : t ≤ T) :
    ∃ edge : (M).Edge, (M).lineOfEdge edge = line ∧ t ∈ (pieces edge).1.times := by
  by_cases vacant : ∀ atom, data.incidence.AtomOnLine atom line → atom ∉ completed
  · let vacantLine : VacantLine data completed := ⟨line, vacant⟩
    exact ⟨edgeNaming data completed (.inr vacantLine), lineOfEdge_vacant vacantLine,
      edgePiece_contains_vacant certificate actual parsed source vacantLine ⟨zero_le, within⟩⟩
  · push Not at vacant
    obtain ⟨atom, onLine, inside⟩ := vacant
    obtain ⟨lower, upper, start, walk, _edgeNodup, _atomNodup, edges, fiber, _ordered, _events⟩ :=
      exists_eventTraversal actual parsed source line ⟨atom, inside, onLine⟩
    have owner : (M).lineOfEdge lower = line := by
      apply ((M).mem_edgesOfLine line lower).mp
      rw [← edges]
      exact List.mem_toFinset.mpr walk.incoming_mem_edges
    obtain ⟨tail, walkSplit⟩ := walk.exists_atoms_tail
    rcases alexander_list_incoming_slot clock t start tail with beforeFirst |
        ⟨before, after, first, second, split, afterFirst, beforeSecond⟩ |
        ⟨before, last, split, afterLast⟩
    · exact ⟨lower, owner, edgePiece_contains_initial certificate actual parsed source
        line walk owner fiber ⟨zero_le, beforeFirst⟩⟩
    · have fullSplit := walkSplit.trans split
      obtain ⟨edge, member, endpoints⟩ := walk.alexander_bond_of_consecutive before after first second fullSplit
      exact ⟨edge, walk.lineOfEdge_eq_of_mem_edges owner member,
        edgePiece_contains_consecutive certificate actual parsed source line walk owner fiber
          before after first second fullSplit member endpoints ⟨afterFirst, beforeSecond⟩⟩
    · have lastEq := walk.alexander_lastAtom_eq_of_split (walkSplit.trans split)
      rw [← lastEq] at afterLast
      exact ⟨upper, walk.lineOfEdge_eq_of_mem_edges owner walk.top_mem_edges,
        edgePiece_contains_final certificate actual parsed source line walk owner fiber ⟨afterLast, within⟩⟩

/-- Every named edge realization contains an actual time in the observation
window, rather than only an outgoing germ at the terminal boundary. -/
theorem edgePiece_meets_window (edge : (M).Edge) :
    ((pieces edge).1.times ∩ Icc 0 T).Nonempty := by
  by_cases empty : (M).edgeForm edge = .emptyEnd
  · exact ⟨0, zero_mem_edgePiece_of_emptyEnd certificate actual parsed source empty, zero_le, zero_le⟩
  · have path := linePathWellFormed parsed source.linePathWellFormed source.parentAcyclic
    obtain ⟨atom, side, incident⟩ := RawIncidence.alexander_exists_incidence_of_ne_emptyEnd
      path.bondOrientation path.nonemptyEndArity empty
    have approached := (edgePiece_realizes certificate actual parsed source edge).2.1 atom side incident
    obtain ⟨t, before, member⟩ := mem_closure_iff.mp approached.mem_closure (Iio T) isOpen_Iio
      (eventTime_lt actual parsed source.parentAcyclic atom)
    exact ⟨t, member, zero_le, before.le⟩

/-- Every genuine global maximal piece with an actual time in the window
is the image of a named edge. Equality follows from shared physical time. -/
theorem exists_edgePiece_eq_of_meets_window
    (piece : MaximalTrajectoryLinearPiece certificate.trajectory T)
    (meets : (piece.1.times ∩ Icc 0 T).Nonempty) :
    ∃ edge : (M).Edge, pieces edge = piece := by
  obtain ⟨t, inPiece, _nonnegative, within⟩ := meets
  obtain ⟨edge, owner, inEdge⟩ := exists_edgePiece_at certificate actual parsed source
    (labels.symm piece.1.particle) within
  refine ⟨edge, maximalTrajectoryLinearPiece_eq_of_mem (pieces edge) piece ?_ inEdge inPiece⟩
  exact (edgePiece_particle certificate actual parsed source edge).trans
    ((congrArg labels owner).trans (labels.apply_symm_apply piece.1.particle))

end Boltzmann.Molecule.AlexanderPrescribedPrefix
