module

public import Boltzmann.Molecule.IsolatedOSimplePairOrientation

/-!
# Line paths and regularity after exchanging one O simple pair

Locked paper: Remark 7.7, Definition 8.2 and Remark 8.7, printed pages
67--70. The C1807 raw update changes only the two end decorations. The
original ports, sides, atom kinds and line owners remain literal.

The full line-path certificate is rebuilt with the SAME endpoint edges and
the SAME traversal lists, including the singleton empty-line alternative.
Paper regularity is also preserved: the newly fixed end has the old fixed
end as its free partner, and O-serial uniqueness prevents another fixed end
from losing its free partner. No global acyclicity, atom-valence, no-empty,
or target well-formedness premise is added. Layer/link data and measures are
not constructed here; these are the precise raw structural conclusions.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IsolatedOSimplePairRegularity

open Classical IsolatedOSimplePairOrientation

noncomputable section

private theorem parentVia_iff {M : RawIncidence} {atom : M.Atom}
    {fixedEdge freeEdge : M.Edge} (pair : M.SimplePairAt atom fixedEdge freeEdge)
    (edge : M.Edge) (parent child : M.Atom) :
    (exchange M fixedEdge freeEdge).ParentVia edge parent child ↔
      M.ParentVia edge parent child := by
  change ((exchange M fixedEdge freeEdge).edgeForm edge = .bond ∧
    M.EdgeAtAtomOnSide parent .bottom edge ∧ M.EdgeAtAtomOnSide child .top edge) ↔ _
  exact and_congr (exchange_end_geometry pair edge).1 Iff.rfl

private theorem traversal {M : RawIncidence} {atom : M.Atom}
    {fixedEdge freeEdge : M.Edge} (pair : M.SimplePairAt atom fixedEdge freeEdge)
    {incoming top : M.Edge} {start : M.Atom} (walk : M.LineTraversal incoming start top) :
    ∃ transported : (exchange M fixedEdge freeEdge).LineTraversal incoming start top,
      transported.edges = walk.edges ∧ transported.atoms = walk.atoms := by
  induction walk with
  | finish serial => exact ⟨.finish serial, rfl, rfl⟩
  | @step incoming bond top child parent serial hparent rest ih =>
      rcases ih with ⟨transported, hedges, hatoms⟩
      refine ⟨.step serial ((parentVia_iff pair bond parent child).mpr hparent)
        transported, ?_, ?_⟩
      · exact congrArg (List.cons incoming) hedges
      · exact congrArg (List.cons child) hatoms

private theorem sideEdges {M : RawIncidence} {atom : M.Atom}
    {fixedEdge freeEdge : M.Edge} (pair : M.SimplePairAt atom fixedEdge freeEdge)
    (side : Side) :
    (exchange M fixedEdge freeEdge).endEdgesOnSide side = M.endEdgesOnSide side := by
  apply Finset.ext
  intro edge
  exact (exchange_end_geometry pair edge).2.2 side

private theorem lineEnds {M : RawIncidence} {atom : M.Atom}
    {fixedEdge freeEdge : M.Edge} (pair : M.SimplePairAt atom fixedEdge freeEdge)
    (ends : M.LineEndWellFormed) : (exchange M fixedEdge freeEdge).LineEndWellFormed where
  bottomEnd_card line := by
    change (((exchange M fixedEdge freeEdge).endEdgesOnSide .bottom).filter
      (fun edge => M.lineOfEdge edge = line)).card = 1
    rw [sideEdges pair]
    exact ends.bottomEnd_card line
  topEnd_card line := by
    change (((exchange M fixedEdge freeEdge).endEdgesOnSide .top).filter
      (fun edge => M.lineOfEdge edge = line)).card = 1
    rw [sideEdges pair]
    exact ends.topEnd_card line

private theorem endReaders {M : RawIncidence} {atom : M.Atom}
    {fixedEdge freeEdge : M.Edge} (pair : M.SimplePairAt atom fixedEdge freeEdge)
    (ends : M.LineEndWellFormed) (line : M.Line) :
    ((lineEnds pair ends).bottomEndOf line).1 = (ends.bottomEndOf line).1 ∧
      ((lineEnds pair ends).topEndOf line).1 = (ends.topEndOf line).1 := by
  constructor
  · apply (ends.existsUnique_bottomEnd line).unique
    · exact ⟨((exchange_end_geometry pair _).2.2 .bottom).mp
        ((lineEnds pair ends).bottomEndOf line).2,
        (lineEnds pair ends).lineOfEdge_bottomEndOf line⟩
    · exact ⟨(ends.bottomEndOf line).2, ends.lineOfEdge_bottomEndOf line⟩
  · apply (ends.existsUnique_topEnd line).unique
    · exact ⟨((exchange_end_geometry pair _).2.2 .top).mp
        ((lineEnds pair ends).topEndOf line).2,
        (lineEnds pair ends).lineOfEdge_topEndOf line⟩
    · exact ⟨(ends.topEndOf line).2, ends.lineOfEdge_topEndOf line⟩

/-- The actual oriented paths and end arities survive the exchange. This
does not require the atom to be O: that restriction belongs to regularity
and to the later analytic O-pair symmetry, not to the raw path certificate. -/
theorem linePathWellFormed_exchange {M : RawIncidence} {atom : M.Atom}
    {fixedEdge freeEdge : M.Edge} (pair : M.SimplePairAt atom fixedEdge freeEdge)
    (hpath : M.LinePathWellFormed) :
    (exchange M fixedEdge freeEdge).LinePathWellFormed := by
  let ends := lineEnds pair hpath.lineEnds
  refine
    { bondOrientation :=
        { bottomPort_card := fun edge bond => hpath.bondOrientation.bottomPort_card edge
            ((exchange_end_geometry pair edge).1.mp bond)
          topPort_card := fun edge bond => hpath.bondOrientation.topPort_card edge
            ((exchange_end_geometry pair edge).1.mp bond) }
      nonemptyEndArity := ?_
      emptyEndArity := fun edge emptyForm => hpath.emptyEndArity edge
        ((exchange_end_geometry pair edge).2.1.mp emptyForm)
      lineEnds := ends
      formsPath := ?_ }
  · intro edge status form
    by_cases atFixed : edge = fixedEdge
    · subst edge
      exact hpath.nonemptyEndArity fixedEdge .fixed pair.1
    by_cases atFree : edge = freeEdge
    · subst edge
      exact hpath.nonemptyEndArity freeEdge .free pair.2.1
    exact hpath.nonemptyEndArity edge status
      (((exchange_edgeForms pair).2.2 edge atFixed atFree).symm.trans form)
  · intro line
    have oldPath := hpath.formsPath line
    have readers := endReaders pair hpath.lineEnds line
    unfold RawIncidence.FormsOrientedLinePath at oldPath ⊢
    rw [readers.1, readers.2]
    rcases oldPath with emptyLine | ⟨bottomNonempty, topNonempty, start, walk,
      edgesNodup, atomsNodup, fiber⟩
    · exact Or.inl ⟨(exchange_end_geometry pair _).2.1.mpr emptyLine.1, emptyLine.2⟩
    · rcases traversal pair walk with ⟨transported, edgesEq, atomsEq⟩
      refine Or.inr ⟨fun emptyForm => bottomNonempty
        ((exchange_end_geometry pair _).2.1.mp emptyForm),
        fun emptyForm => topNonempty ((exchange_end_geometry pair _).2.1.mp emptyForm),
        start, transported, ?_, ?_, ?_⟩
      · rwa [edgesEq]
      · rwa [atomsEq]
      · rw [edgesEq]
        exact fiber

private theorem fixed_partner_unique {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {atom other : M.Atom} {fixedEdge freeEdge edge : M.Edge}
    (overlap : M.atomKind atom = .O) (otherOverlap : M.atomKind other = .O)
    (pair : M.SimplePairAt atom fixedEdge freeEdge)
    (otherSerial : M.SerialPairAt other edge freeEdge) : edge = fixedEdge := by
  rcases pair.2.2 with serial | serial <;> rcases otherSerial with otherSerial | otherSerial
  · exact hpath.oSerialNext_left_unique ⟨other, otherOverlap, otherSerial⟩
      ⟨atom, overlap, serial⟩
  · rcases (M.edgeAtAtomOnSide_iff _ _ _).mp serial.2.1 with
      ⟨port, _, side, edgeEq⟩
    have impossible := (M.eq_of_edgeAtAtomOnSide_nonemptyEnd hpath pair.2.1
      edgeEq otherSerial.1).2
    rw [side] at impossible
    cases impossible
  · rcases (M.edgeAtAtomOnSide_iff _ _ _).mp serial.1 with
      ⟨port, _, side, edgeEq⟩
    have impossible := (M.eq_of_edgeAtAtomOnSide_nonemptyEnd hpath pair.2.1
      edgeEq otherSerial.2.1).2
    rw [side] at impossible
    cases impossible
  · exact hpath.oSerialNext_right_unique ⟨other, otherOverlap, otherSerial⟩
      ⟨atom, overlap, serial⟩

/-- Paper regularity is preserved at EVERY O-atom. The old free end cannot
also be the required free partner of an unaffected fixed end: the original
line-path certificate proves uniqueness of the actual O-serial passage. -/
theorem isRegular_exchange {M : RawIncidence} {atom : M.Atom}
    {fixedEdge freeEdge : M.Edge} (hpath : M.LinePathWellFormed)
    (regular : M.IsRegular) (overlap : M.atomKind atom = .O)
    (pair : M.SimplePairAt atom fixedEdge freeEdge) :
    (exchange M fixedEdge freeEdge).IsRegular := by
  intro other otherOverlap edge fixedAt
  by_cases atFree : edge = freeEdge
  · subst edge
    have portMember : freeEdge ∈ M.edgesAtAtom other := fixedAt.1
    rcases (M.mem_edgesAtAtom other freeEdge).mp portMember with ⟨port, atOther, edgeEq⟩
    have changed : (exchange M fixedEdge freeEdge).edgeForm (M.portEdge port) ≠
        M.edgeForm (M.portEdge port) := by
      rw [edgeEq, (exchange_edgeForms pair).2.1, pair.2.1]
      intro impossible
      cases impossible
    have otherEq : other = atom := atOther.symm.trans (changed_port_at_atom hpath pair port changed)
    rw [otherEq]
    exact ⟨fixedEdge, (exchange_simplePair overlap pair).2⟩
  have notFixed : edge ≠ fixedEdge := by
    intro equalFixed
    have form := fixedAt.2
    rw [equalFixed, (exchange_edgeForms pair).1] at form
    cases form
  have oldForm : M.edgeForm edge = .nonemptyEnd .fixed :=
    ((exchange_edgeForms pair).2.2 edge notFixed atFree).symm.trans fixedAt.2
  rcases regular other otherOverlap edge ⟨fixedAt.1, oldForm⟩ with
    ⟨partner, partnerPair⟩
  have partnerNotFixed : partner ≠ fixedEdge := by
    intro equalFixed
    have form := partnerPair.2.1
    rw [equalFixed, pair.1] at form
    cases form
  have partnerNotFree : partner ≠ freeEdge := by
    intro equalFree
    have serial : M.SerialPairAt other edge freeEdge := equalFree ▸ partnerPair.2.2
    exact notFixed (fixed_partner_unique hpath overlap otherOverlap pair serial)
  refine ⟨partner, fixedAt.2, ?_, partnerPair.2.2⟩
  exact ((exchange_edgeForms pair).2.2 partner partnerNotFixed partnerNotFree).trans
    partnerPair.2.1

end

end Boltzmann.Molecule.IsolatedOSimplePairRegularity
