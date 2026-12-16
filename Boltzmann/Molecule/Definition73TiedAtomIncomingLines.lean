module

public import Boltzmann.Molecule.Definition73EdgeTimeCells
public import Boltzmann.Molecule.Definition73SharedBondStateUpdate

/-!
# Distinct equal-time atoms have four distinct incoming particle lines

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.5 and
7.3(3), with Remark 7.4, printed pages 26--27 and 64--65. Strict
parent-time order prevents distinct equal-time atoms from sharing an
incoming particle line. Their incoming edges would otherwise occupy
the same unique line-time cell, forcing the two atoms to coincide.

The cell argument uses an auxiliary common clock subtraction and query
zero, so it applies to arbitrary REAL atom times, even negative ones.
This is only an order argument: no original phase or time variable is
replaced in a kernel, domain or measure. Both atoms keep their actual
bottom ports and their actual original line owners. The two branches
at each atom are distinct by the genuine bottom-port-pair theorem.

The result is disjointness and exact cardinality four, not independence
of these phase coordinates under an actual history law. The two atoms
may belong to the same collision component. No time injectivity, phase,
regularity, atom-kind, fullness, dimension or sign premise is assumed,
and no singular time-tie nullity is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set
open scoped NNReal

noncomputable section

variable {M : RawIncidence}

/-- Actual bottom edges of distinct equal-time atoms cannot have the same
original particle-line owner under the genuine strict parent order. -/
theorem definition73LineOfEdge_ne_of_tied_bottomIncidences
    (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    {first second : M.Atom} (different : first ≠ second)
    (equalTime : times first = times second)
    {firstEdge secondEdge : M.Edge}
    (firstBottom : M.EdgeAtAtomOnSide first .bottom firstEdge)
    (secondBottom : M.EdgeAtAtomOnSide second .bottom secondEdge) :
    M.lineOfEdge firstEdge ≠ M.lineOfEdge secondEdge := by
  intro sameOwner
  let shifted : Definition73RealAtomTimes M := fun atom ↦ times atom - times first
  have shiftedOrder : ∀ parent child, M.Parent parent child →
      shifted child < shifted parent := by
    intro parent child parentRelation
    exact sub_lt_sub_right (horder parent child parentRelation) _
  have cell {atom : M.Atom} {edge : M.Edge}
      (bottom : M.EdgeAtAtomOnSide atom .bottom edge) (atZero : shifted atom = 0) :
      (0 : ℝ≥0) ∈ definition73EdgeTimeCell shifted edge := by
    constructor
    · intro child top
      have before := shiftedOrder atom child
        ⟨edge, hpath.definition73EdgeForm_eq_bond_of_bottom_top bottom top, bottom, top⟩
      simpa only [atZero, NNReal.coe_zero] using before
    · intro other otherBottom
      have equal := hpath.eq_atom_of_edgeAtAtomOnSide otherBottom bottom
      simpa only [equal, atZero, NNReal.coe_zero] using (le_refl (0 : ℝ))
  have firstCell := cell firstBottom (sub_self (times first))
  have secondCell := cell secondBottom (by
    change times second - times first = 0
    rw [equalTime, sub_self])
  obtain ⟨edge, _, unique⟩ := hpath.existsUnique_edge_mem_definition73EdgeTimeCell
    shifted shiftedOrder (M.lineOfEdge firstEdge) 0
  have sameEdge : firstEdge = secondEdge :=
    (unique firstEdge ⟨rfl, firstCell⟩).trans
      (unique secondEdge ⟨sameOwner.symm, secondCell⟩).symm
  apply different
  rw [sameEdge] at firstBottom
  exact hpath.eq_atom_of_edgeAtAtomOnSide firstBottom secondBottom

/-- The literal incoming-line sets of two distinct equal-time atoms are
disjoint. This is not a statement about their collision components. -/
theorem definition73TiedAtomIncomingLines_disjoint
    (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    {first second : M.Atom} (different : first ≠ second)
    (equalTime : times first = times second)
    (firstPresentation : M.Definition73AtomBranchPresentation first)
    (secondPresentation : M.Definition73AtomBranchPresentation second) :
    Disjoint
      ({M.lineOfEdge (M.portEdge firstPresentation.bottomFirst),
        M.lineOfEdge (M.portEdge firstPresentation.bottomSecond)} : Finset M.Line)
      ({M.lineOfEdge (M.portEdge secondPresentation.bottomFirst),
        M.lineOfEdge (M.portEdge secondPresentation.bottomSecond)} : Finset M.Line) := by
  apply Finset.disjoint_left.mpr
  intro line firstMember secondMember
  simp only [Finset.mem_insert, Finset.mem_singleton] at firstMember secondMember
  have cross (firstPort secondPort : M.Port)
      (firstMem : firstPort ∈ M.bottomPortsAt first)
      (secondMem : secondPort ∈ M.bottomPortsAt second) :
      M.lineOfEdge (M.portEdge firstPort) ≠ M.lineOfEdge (M.portEdge secondPort) :=
    hpath.definition73LineOfEdge_ne_of_tied_bottomIncidences times horder different equalTime
      (M.edgeAtAtomOnBottom_portEdge firstMem) (M.edgeAtAtomOnBottom_portEdge secondMem)
  rcases firstMember with firstMember | firstMember <;>
    rcases secondMember with secondMember | secondMember
  · exact cross _ _ firstPresentation.bottomFirst_mem secondPresentation.bottomFirst_mem
      (firstMember.symm.trans secondMember)
  · exact cross _ _ firstPresentation.bottomFirst_mem secondPresentation.bottomSecond_mem
      (firstMember.symm.trans secondMember)
  · exact cross _ _ firstPresentation.bottomSecond_mem secondPresentation.bottomFirst_mem
      (firstMember.symm.trans secondMember)
  · exact cross _ _ firstPresentation.bottomSecond_mem secondPresentation.bottomSecond_mem
      (firstMember.symm.trans secondMember)

/-- The union contains exactly four actual original lines, by genuine
within-atom branch distinctness and the proved cross-atom disjointness. -/
theorem definition73TiedAtomIncomingLines_card_eq_four
    (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    {first second : M.Atom} (different : first ≠ second)
    (equalTime : times first = times second)
    (firstPresentation : M.Definition73AtomBranchPresentation first)
    (secondPresentation : M.Definition73AtomBranchPresentation second) :
    (({M.lineOfEdge (M.portEdge firstPresentation.bottomFirst),
        M.lineOfEdge (M.portEdge firstPresentation.bottomSecond)} : Finset M.Line) ∪
      {M.lineOfEdge (M.portEdge secondPresentation.bottomFirst),
        M.lineOfEdge (M.portEdge secondPresentation.bottomSecond)}).card = 4 := by
  let firstPair : M.BottomPortPair first :=
    ⟨firstPresentation.bottomFirst, firstPresentation.bottomSecond,
      firstPresentation.bottomFirst_ne_second, firstPresentation.bottomPortsAt_eq_pair⟩
  let secondPair : M.BottomPortPair second :=
    ⟨secondPresentation.bottomFirst, secondPresentation.bottomSecond,
      secondPresentation.bottomFirst_ne_second, secondPresentation.bottomPortsAt_eq_pair⟩
  rw [Finset.card_union_of_disjoint
    (hpath.definition73TiedAtomIncomingLines_disjoint times horder different equalTime
      firstPresentation secondPresentation),
    Finset.card_pair (firstPair.lineOfPortEdge_ne hpath),
    Finset.card_pair (secondPair.lineOfPortEdge_ne hpath)]

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
