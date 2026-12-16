module

public import Boltzmann.HardSphere.AlexanderPrescribedEdgePiece
public import Boltzmann.HardSphere.AlexanderIncomingCollisionBarrier
public import Boltzmann.Molecule.Cutting.SegmentLinear

/-!
# Injectivity of the genuine named-edge physical map

Same-side physical collision uniqueness and the injective actual event
map identify an atom. The existing source line-port uniqueness then
identifies its actual edge. The only remaining opposite-boundary case is
excluded by true event order and the incoming collision barrier. Vacant
particles have their literal singleton edge fiber.

This proves injectivity by real incidence and discontinuity, not by any
cardinality equality. Source LinePathWellFormed and ParentAcyclic remain
explicitly consumed. No surjectivity onto the closed-horizon carrier, or
comparison with the printed layered governing rule, is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical
open scoped NNReal

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

open Boltzmann.HardSphere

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

/-- Equal physical flights with a collision on the same temporal side
come from the same literal edge. Both the event and port maps are used. -/
theorem edge_eq_of_piece_eq_of_same_side {first second : (M).Edge} {a b : (M).Atom} {side : Side}
    (firstIncidence : (M).EdgeAtAtomOnSide a side first)
    (secondIncidence : (M).EdgeAtAtomOnSide b side second)
    (equal : pieces first = pieces second) : first = second := by
  have firstSide := edgePiece_collision_side certificate actual parsed source firstIncidence
  have secondSide := edgePiece_collision_side certificate actual parsed source secondIncidence
  rw [← equal] at secondSide
  have timeEq : clock a = clock b := by
    cases side with
    | bottom =>
        exact (pieces first).1.collisionTime_unique_of_approaches_bottom
          firstSide.1 secondSide.1 firstSide.2 secondSide.2
    | top =>
        exact (pieces first).1.collisionTime_unique_of_approaches_top
          firstSide.1 secondSide.1 firstSide.2 secondSide.2
  have atomEq := eventTime_injective actual parsed source.parentAcyclic timeEq
  have lineEq : (M).lineOfEdge first = (M).lineOfEdge second := by
    apply labels.injective
    exact (edgePiece_particle certificate actual parsed source first).symm.trans
      ((congrArg (fun piece : MaximalTrajectoryLinearPiece certificate.trajectory T =>
        piece.1.particle) equal).trans (edgePiece_particle certificate actual parsed source second))
  obtain ⟨p, pa, ps, pe⟩ := ((M).edgeAtAtomOnSide_iff _ _ _).mp firstIncidence
  obtain ⟨q, qa, qs, qe⟩ := ((M).edgeAtAtomOnSide_iff _ _ _).mp secondIncidence
  have portEq := (M).port_eq_of_same_atom_side_line
    (linePathWellFormed parsed source.linePathWellFormed source.parentAcyclic)
    (parentAcyclic source.parentAcyclic) (pa.trans (atomEq.trans qa.symm))
    (ps.trans qs.symm)
    ((congrArg (M).lineOfEdge pe).trans (lineEq.trans (congrArg (M).lineOfEdge qe).symm))
  exact pe.symm.trans ((congrArg (M).portEdge portEq).trans qe)

/-- The two boundary edges of an actual nonempty walk cannot realize one
physical flight: its last outgoing event is not before its first incoming event. -/
theorem edgePiece_incoming_ne_top {lower upper : (M).Edge} {start : (M).Atom}
    (walk : (M).LineTraversal lower start upper) : pieces lower ≠ pieces upper := by
  have ordered : clock start ≤ clock walk.lastAtom := by
    induction walk with
    | finish => exact le_refl _
    | @step lower bond upper child parent serial parentVia rest ih =>
        exact (eventTime_parent_order actual parsed source.parentAcyclic ⟨bond, parentVia⟩).le.trans ih
  intro equal
  have incoming := edgePiece_collision_side certificate actual parsed source walk.edgeAtAtomOnSide_incoming
  have outgoing := edgePiece_collision_side certificate actual parsed source walk.edgeAtAtomOnSide_top_lastAtom
  rw [← equal] at outgoing
  have reversed := (pieces lower).1.alexander_top_lt_incoming_collision
    incoming.2 incoming.1 outgoing.1
  exact (not_lt_of_ge ordered) reversed

/-- Different actual prefix edges yield different global maximal physical
flights. The proof uses literal slots, exact side incidences and true time order. -/
theorem edgePiece_injective : Function.Injective pieces := by
  intro first second equal
  have lineEq : (M).lineOfEdge first = (M).lineOfEdge second := by
    apply labels.injective
    exact (edgePiece_particle certificate actual parsed source first).symm.trans
      ((congrArg (fun piece : MaximalTrajectoryLinearPiece certificate.trajectory T =>
        piece.1.particle) equal).trans (edgePiece_particle certificate actual parsed source second))
  let line := (M).lineOfEdge first
  by_cases vacant : ∀ atom, data.incidence.AtomOnLine atom line → atom ∉ completed
  · let vacantLine : VacantLine data completed := ⟨line, vacant⟩
    have firstMem : first ∈ (M).edgesOfLine vacantLine.1 := (M).mem_edgesOfLine_owner first
    have secondMem : second ∈ (M).edgesOfLine vacantLine.1 :=
      ((M).mem_edgesOfLine _ _).mpr lineEq.symm
    rw [edgesOfLine_vacant_eq_singleton vacantLine] at firstMem secondMem
    exact (Finset.mem_singleton.mp firstMem).trans (Finset.mem_singleton.mp secondMem).symm
  · push Not at vacant
    obtain ⟨atom, onLine, inside⟩ := vacant
    obtain ⟨lower, upper, start, walk, _edgeNodup, _atomNodup, edges, _fiber, _ordered, _events⟩ :=
      exists_eventTraversal actual parsed source line ⟨atom, inside, onLine⟩
    have firstMem : first ∈ walk.edges := by
      apply List.mem_toFinset.mp
      rw [edges]
      exact (M).mem_edgesOfLine_owner first
    have secondMem : second ∈ walk.edges := by
      apply List.mem_toFinset.mp
      rw [edges]
      exact ((M).mem_edgesOfLine _ _).mpr lineEq.symm
    rcases walk.alexander_edge_slot firstMem with rfl | rfl |
      ⟨_before, _after, _child, _parent, _split, firstEnds⟩
    · rcases walk.alexander_edge_slot secondMem with rfl | rfl |
        ⟨_before, _after, _child, _parent, _split, secondEnds⟩
      · rfl
      · exact False.elim (edgePiece_incoming_ne_top certificate actual parsed source walk equal)
      · exact edge_eq_of_piece_eq_of_same_side certificate actual parsed source
          walk.edgeAtAtomOnSide_incoming secondEnds.2.1 equal
    · rcases walk.alexander_edge_slot secondMem with rfl | rfl |
        ⟨_before, _after, _child, _parent, _split, secondEnds⟩
      · exact False.elim (edgePiece_incoming_ne_top certificate actual parsed source walk equal.symm)
      · rfl
      · exact edge_eq_of_piece_eq_of_same_side certificate actual parsed source
          walk.edgeAtAtomOnSide_top_lastAtom secondEnds.2.2 equal
    · rcases walk.alexander_edge_slot secondMem with rfl | rfl |
        ⟨_before, _after, _child, _parent, _split, secondEnds⟩
      · exact edge_eq_of_piece_eq_of_same_side certificate actual parsed source
          firstEnds.2.1 walk.edgeAtAtomOnSide_incoming equal
      · exact edge_eq_of_piece_eq_of_same_side certificate actual parsed source
          firstEnds.2.2 walk.edgeAtAtomOnSide_top_lastAtom equal
      · exact edge_eq_of_piece_eq_of_same_side certificate actual parsed source
          firstEnds.2.1 secondEnds.2.1 equal

end Boltzmann.Molecule.AlexanderPrescribedPrefix

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.AlexanderPrescribedPrefix

/-- At every actual observation, the concrete prescribed dynamics supplies
a port-side-preserving embedding of its constructed named edges into genuine
maximal physical pieces, without an assumed word, parse or realization. -/
theorem ModifiedDynamicsCertificate.parsedPrescribed_exists_edgePieceEmbedding
    {d : ℕ} {ε : ℝ} {data : MoleculeData}
    {labels : NormalizedLineLabeling data.incidence}
    {Z : Boltzmann.Configuration d data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (alexanderPrescribedHistoryGoverningProperty data labels) Z)
    (source : data.WellFormed) (T : ℝ≥0) :
    ∃ (word : List (AlexanderBackwardPair data.incidence.lineCount)) (completed : AtomSubmolecule data)
        (actual : ActualBackwardCollisionWord ε certificate.trajectory T word)
        (parsed : AlexanderPrescribedWordParse data labels word completed)
        (pieces : (incidence data completed).Edge ↪ MaximalTrajectoryLinearPiece certificate.trajectory T),
      ∀ edge, AlexanderEdgeFlight (incidence data completed) labels
        (eventTime actual parsed source.parentAcyclic) edge (pieces edge) := by
  obtain ⟨word, completed, actual, parsed⟩ := certificate.parsedPrescribed_exists_actualPrefix T
  exact ⟨word, completed, actual, parsed,
    ⟨edgePiece certificate actual parsed source, edgePiece_injective certificate actual parsed source⟩,
    edgePiece_realizes certificate actual parsed source⟩

end Boltzmann.HardSphere
