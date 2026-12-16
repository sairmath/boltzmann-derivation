module

public import Boltzmann.Molecule.Cutting.CutComponent
public import Boltzmann.Molecule.Cutting.Prop1217

/-!
# Section 13.5, Stage 2: replaying cuts inside a free lower component

The existing `CutComponent` model records the retained atoms and the
original maximal ov-segments broken by earlier cuts. Taking a free piece
keeps that broken-segment record. Consequently a subsequent cut inside
the piece has the same record as the corresponding cut from the original
remainder. Taking the next piece therefore gives exactly the same
`CutComponent`, including its port forms and degrees.

The recorded replay below executes exactly the cuts of a
`proposition1217Run`, in their original order. Its head and chain fields
prove the equality of every emitted piece with the recorded original
piece. If every recorded cut lies in the detached lower carrier, every
replayed cut lies in its actual local remainder as well.

These are identities in the existing component model. They do not
construct a `RawIncidence`, identify its port forms with the endpoint
forms of `generalCutOutputData`, or assert a native DOWN execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

namespace CutComponent

/-- The atom field on both sides is `L \ T`, and the dead field is the
original dead field together with the segments meeting `T`. -/
theorem piece_remainder_comm (C : M.CutComponent) (L T : Finset M.Atom) :
    (C.piece L).remainder T = (C.remainder T).piece (L \ T) := by
  rfl

/-- Taking the next free piece forgets the enclosing piece's atom field,
while retaining exactly the broken-segment record after cutting `T`. -/
theorem piece_remainder_piece (C : M.CutComponent) (L T A : Finset M.Atom) :
    ((C.piece L).remainder T).piece A = (C.remainder T).piece A := by
  rfl

/-- A cut performed inside a detached component of a whole-state
remainder replays at the original whole-state remainder `R \ T`. -/
theorem remainderOf_piece_remainder_piece (R L T A : Finset M.Atom) :
    (((remainderOf M R).piece L).remainder T).piece A =
      (remainderOf M (R \ T)).piece A := by
  rw [piece_remainder_piece, remainder_remainderOf]

end CutComponent

/-- Every port of the next piece has the original whole-state piece form.
In particular the boundary of `L` is never treated as an earlier fixed cut. -/
theorem p1218_lowerReplay_portForm
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (R L T A : Finset M.Atom)
    {p : M.Port} (hp : M.portAtom p ∈ A) :
    ((((CutComponent.remainderOf M R).piece L).remainder T).piece A).portForm p =
      M.piecePortForm (R \ T) A p := by
  rw [CutComponent.remainderOf_piece_remainder_piece]
  exact CutComponent.piece_remainderOf_portForm M hpath hacyclic hreg _ _ hp

/-- The exact non-fixed port carrier of an atom in the replayed piece. -/
theorem p1218_lowerReplay_nonFixedPortsAt
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (R L T A : Finset M.Atom)
    {n : M.Atom} (hn : n ∈ A) :
    ((((CutComponent.remainderOf M R).piece L).remainder T).piece A).nonFixedPortsAt n =
      M.nonFixedPiecePortsIn (R \ T) A n := by
  classical
  ext p
  simp only [CutComponent.nonFixedPortsAt, Finset.mem_filter,
    mem_portsAtAtom, mem_nonFixedPiecePortsIn]
  refine and_congr_right fun hp => ?_
  rw [p1218_lowerReplay_portForm hpath hacyclic hreg R L T A
    (show M.portAtom p ∈ A by rw [hp]; exact hn)]

/-- Component degree agrees with the original piece degree at the exact
whole-state position `R \ T`. -/
theorem p1218_lowerReplay_degree
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (R L T A : Finset M.Atom)
    {n : M.Atom} (hn : n ∈ A) :
    ((((CutComponent.remainderOf M R).piece L).remainder T).piece A).degree n =
      M.pieceDegree (R \ T) A n := by
  unfold CutComponent.degree pieceDegree
  rw [p1218_lowerReplay_nonFixedPortsAt hpath hacyclic hreg R L T A hn]

/-- The same degree is the whole-state degree; no degree of the detached
atom carrier `L` is substituted for it. -/
theorem p1218_lowerReplay_degreeIn
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (R L T A : Finset M.Atom)
    {n : M.Atom} (hn : n ∈ A) :
    ((((CutComponent.remainderOf M R).piece L).remainder T).piece A).degree n =
      M.degreeIn (R \ T) n := by
  exact (p1218_lowerReplay_degree hpath hacyclic hreg R L T A hn).trans
    (M.pieceDegree_eq_degreeIn hpath hreg hn)

/-- Fixed ports are read from exactly the same whole-state piece. -/
theorem p1218_lowerReplay_fixedPortsAt
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (R L T A : Finset M.Atom)
    {n : M.Atom} (hn : n ∈ A) :
    ((M.portsAtAtom n).filter fun p =>
      ((((CutComponent.remainderOf M R).piece L).remainder T).piece A).portForm p =
        .nonemptyEnd .fixed) = M.fixedPiecePortsAt (R \ T) A n := by
  classical
  ext p
  simp only [Finset.mem_filter, mem_portsAtAtom, mem_fixedPiecePortsAt]
  refine and_congr_right fun hp => ?_
  rw [p1218_lowerReplay_portForm hpath hacyclic hreg R L T A
    (show M.portAtom p ∈ A by rw [hp]; exact hn)]

/-- The fixed-port count is likewise the count in the original current
state, with the lower component's free boundary preserved. -/
theorem p1218_lowerReplay_fixedPortsAt_card
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (R L T A : Finset M.Atom)
    {n : M.Atom} (hn : n ∈ A) :
    ((M.portsAtAtom n).filter fun p =>
      ((((CutComponent.remainderOf M R).piece L).remainder T).piece A).portForm p =
        .nonemptyEnd .fixed).card = (M.fixedPortsIn (R \ T) n).card := by
  rw [p1218_lowerReplay_fixedPortsAt hpath hacyclic hreg R L T A hn,
    M.fixedPiecePortsAt_eq hpath hreg hn]

namespace CutComponent

/-- Execute the recorded cuts on a component, retaining the emitted free
piece and updating the same component to its fixed remainder each time. -/
def replayPieces (C : M.CutComponent) :
    List (Finset M.Atom × Finset M.Atom) → List M.CutComponent
  | [] => []
  | sa :: steps => C.piece sa.2 :: (C.remainder sa.2).replayPieces steps

/-- Each recorded cut is contained in the local component at the moment
it is performed. This predicate follows the same recursion as the replay. -/
def replayLegal (C : M.CutComponent) :
    List (Finset M.Atom × Finset M.Atom) → Prop
  | [] => True
  | sa :: steps => sa.2 ⊆ C.atoms ∧ (C.remainder sa.2).replayLegal steps

/-- Head and chain data suffice to identify every emitted piece; no
independently supplied list of matching pieces is used. -/
theorem replayPieces_samePieces_of_chain
    (steps : List (Finset M.Atom × Finset M.Atom)) :
    ∀ (start L : Finset M.Atom),
      steps.IsChain (fun s t => t.1 = s.1 \ s.2) →
      (∀ sa ∈ steps.head?, sa.1 = start) →
      List.Forall₂ (fun C sa => C = (remainderOf M sa.1).piece sa.2)
        (((remainderOf M start).piece L).replayPieces steps) steps := by
  induction steps with
  | nil =>
      intro start L _ _
      exact List.Forall₂.nil
  | cons sa rest ih =>
      intro start L chain head
      obtain ⟨link, tail⟩ := List.isChain_cons.mp chain
      have same : sa.1 = start := head sa (by simp)
      rw [← same]
      change List.Forall₂ _
        ((((remainderOf M sa.1).piece L).piece sa.2) ::
          (((remainderOf M sa.1).piece L).remainder sa.2).replayPieces rest)
        (sa :: rest)
      refine List.Forall₂.cons rfl ?_
      rw [piece_remainder_comm, remainder_remainderOf]
      exact ih (sa.1 \ sa.2) (L \ sa.2) tail link

/-- A chain of legal whole-state cuts confined to `L` stays legal inside
the detached component. Later recorded states exclude every earlier cut. -/
theorem replayLegal_of_chain
    (steps : List (Finset M.Atom × Finset M.Atom)) :
    ∀ (start L : Finset M.Atom),
      steps.IsChain (fun s t => t.1 = s.1 \ s.2) →
      (∀ sa ∈ steps, sa.2 ⊆ sa.1) →
      (∀ sa ∈ steps.head?, sa.1 = start) →
      (∀ sa ∈ steps, sa.2 ⊆ L) →
      ((remainderOf M start).piece L).replayLegal steps := by
  induction steps with
  | nil =>
      intro start L _ _ _ _
      exact True.intro
  | cons sa rest ih =>
      intro start L chain subset head localCuts
      obtain ⟨link, tail⟩ := List.isChain_cons.mp chain
      have same : sa.1 = start := head sa (by simp)
      have subsetTail : ∀ sb ∈ rest, sb.2 ⊆ sb.1 :=
        fun sb member => subset sb (List.mem_cons_of_mem _ member)
      rw [← same]
      change sa.2 ⊆ L ∧
        (((remainderOf M sa.1).piece L).remainder sa.2).replayLegal rest
      refine ⟨localCuts sa List.mem_cons_self, ?_⟩
      rw [piece_remainder_comm, remainder_remainderOf]
      apply ih (sa.1 \ sa.2) (L \ sa.2) tail subsetTail link
      intro sb member a ha
      have surviving : sb.1 ⊆ sa.1 \ sa.2 :=
        proposition1217_state_subset_of_mem tail subsetTail link member
      exact Finset.mem_sdiff.mpr
        ⟨localCuts sb (List.mem_cons_of_mem _ member) ha,
          (Finset.mem_sdiff.mp (surviving (subsetTail sb member ha))).2⟩

end CutComponent

/-- Replay the same recorded run from a detached component. Every output
is exactly the original piece at that step's own recorded whole state. -/
theorem proposition1217Run.lowerReplay_samePieces (R : M.proposition1217Run)
    (L : Finset M.Atom) :
    List.Forall₂ (fun C sa => C = (CutComponent.remainderOf M sa.1).piece sa.2)
      (((CutComponent.remainderOf M R.start).piece L).replayPieces R.steps)
      R.steps :=
  CutComponent.replayPieces_samePieces_of_chain R.steps R.start L R.chain R.head

/-- The run's existing state-subset field and chain prove local legality
from the natural requirement that all its cuts belong to `L`. -/
theorem proposition1217Run.lowerReplay_legal (R : M.proposition1217Run)
    (L : Finset M.Atom) (localCuts : ∀ sa ∈ R.steps, sa.2 ⊆ L) :
    ((CutComponent.remainderOf M R.start).piece L).replayLegal R.steps :=
  CutComponent.replayLegal_of_chain R.steps R.start L R.chain R.piece_subset
    R.head localCuts

/-- Combined same-trace output identity and local legality for consumers
that already produced an original lower run. -/
theorem proposition1217Run.lowerReplay (R : M.proposition1217Run)
    (L : Finset M.Atom) (localCuts : ∀ sa ∈ R.steps, sa.2 ⊆ L) :
    List.Forall₂ (fun C sa => C = (CutComponent.remainderOf M sa.1).piece sa.2)
      (((CutComponent.remainderOf M R.start).piece L).replayPieces R.steps)
      R.steps ∧
    ((CutComponent.remainderOf M R.start).piece L).replayLegal R.steps :=
  ⟨R.lowerReplay_samePieces L, R.lowerReplay_legal L localCuts⟩

/-- Port forms agree at every actual recorded replay position. -/
theorem proposition1217Run.lowerReplay_portForms (R : M.proposition1217Run)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (L : Finset M.Atom) :
    List.Forall₂ (fun C sa => ∀ p : M.Port, M.portAtom p ∈ sa.2 →
      C.portForm p = M.piecePortForm sa.1 sa.2 p)
      (((CutComponent.remainderOf M R.start).piece L).replayPieces R.steps)
      R.steps := by
  apply List.Forall₂.imp (fun C sa same => ?_) (R.lowerReplay_samePieces L)
  intro p hp
  rw [same]
  exact CutComponent.piece_remainderOf_portForm M hpath hacyclic hreg _ _ hp

end Boltzmann.Molecule.RawIncidence
