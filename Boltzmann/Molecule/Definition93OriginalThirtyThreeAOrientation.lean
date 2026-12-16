module

public import Boltzmann.Molecule.Cutting.Elementary

/-!
# The opposed original fixed sides of a whole {33A} molecule



Locked arXiv:2408.07818v3, Definition 8.11 and Figure 15, printed71,
and Proposition9.3(1), complete printed78--79. If the common edge is
bottom at F and top at G, while the original fixed ports are top at F
and bottom at G, an actual whole {33A} molecule cannot have two C-atoms.

The proof uses the auxiliary cut in the actual {33A} predicate. At a
surviving C-atom the common-edge port becomes fixed on its ORIGINAL side,
while the original fixed end stays fixed. The {2} clause requires their
sides to agree, contradicting the opposed original sides. No corresponding
identification is made at an O-atom.

There is no assumed fixed-carrier classification, unique bond, exclusion
of empty edges, seven-edge count, source law, reversal or analytic bound.
The two literal incidences suffice; the whole predicate supplies the
exhaustive two-atom carrier used to identify its auxiliary-cut witness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalThirtyThreeAOrientation

open Classical

private theorem fixed_side_eq_common_side_of_two_after_cut
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (regular : M.IsRegular)
    (removed survivor : M.Atom) (different : removed ≠ survivor)
    (two : M.PieceIsTwoAt (Finset.univ.erase removed) {survivor} survivor)
    (kind : M.atomKind survivor = .C)
    (fixed common : M.Port)
    (fixedAtom : M.portAtom fixed = survivor)
    (commonAtom : M.portAtom common = survivor)
    (fixedForm : M.edgeForm (M.portEdge fixed) = .nonemptyEnd .fixed)
    (removedOnSegment : removed ∈ M.segmentAtoms (M.portEdge common)) :
    M.portSide fixed = M.portSide common := by
  have fixedIsolated : M.SegmentIntact {survivor} (M.portEdge fixed) := by
    simpa only [RawIncidence.SegmentIntact, fixedAtom] using
      M.segmentAtoms_subset_singleton_of_fixed hpath regular fixedForm (p₀ := fixed) rfl
  have survivorRemains : survivor ∈ (Finset.univ.erase removed : Finset M.Atom) := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact different.symm
  have fixedIntact : M.SegmentIntact (Finset.univ.erase removed) (M.portEdge fixed) := by
    intro atom member
    have equal : atom = survivor := Finset.mem_singleton.mp (fixedIsolated member)
    exact equal.symm ▸ survivorRemains
  have fixedMember : fixed ∈ M.fixedPiecePortsAt (Finset.univ.erase removed)
      {survivor} survivor := by
    refine (M.mem_fixedPiecePortsAt _ _ _ _).mpr ⟨fixedAtom, ?_⟩
    exact (M.piecePortForm_of_inside fixedIntact fixedIsolated).trans fixedForm
  have commonBroken : ¬ M.SegmentIntact (Finset.univ.erase removed) (M.portEdge common) := by
    intro intact
    exact (Finset.mem_erase.mp (intact removedOnSegment)).1 rfl
  have commonKind : M.atomKind (M.portAtom common) = .C := by
    rw [commonAtom]
    exact kind
  have commonMember : common ∈ M.fixedPiecePortsAt (Finset.univ.erase removed)
      {survivor} survivor := by
    refine (M.mem_fixedPiecePortsAt _ _ _ _).mpr ⟨commonAtom, ?_⟩
    exact (M.piecePortForm_of_broken commonBroken).trans
      (M.portForm_of_broken_cAtom commonBroken commonKind)
  rcases two.2.1 kind with allTop | allBottom
  · exact (allTop fixed fixedMember).trans (allTop common commonMember).symm
  · exact (allBottom fixed fixedMember).trans (allBottom common commonMember).symm

/-- For the original opposed mixed fixed sides, actual whole {33A} forces
at least one O-atom. The common edge and fixed ports keep their literal
original labels and sides throughout the auxiliary-cut argument. -/
theorem one_atom_is_O_of_opposed_fixed_ports
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (regular : M.IsRegular)
    (shape : M.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (F G : M.Atom) (different : F ≠ G)
    (fixedF fixedG : M.Port)
    (firstAtom : M.portAtom fixedF = F) (secondAtom : M.portAtom fixedG = G)
    (firstFixed : M.edgeForm (M.portEdge fixedF) = .nonemptyEnd .fixed)
    (secondFixed : M.edgeForm (M.portEdge fixedG) = .nonemptyEnd .fixed)
    (firstSide : M.portSide fixedF = .top) (secondSide : M.portSide fixedG = .bottom)
    (bond : M.Edge)
    (firstBond : M.EdgeAtAtomOnSide F .bottom bond)
    (secondBond : M.EdgeAtAtomOnSide G .top bond) :
    M.atomKind F = .O ∨ M.atomKind G = .O := by
  cases firstKind : M.atomKind F with
  | O => exact Or.inl rfl
  | C =>
      cases secondKind : M.atomKind G with
      | O => exact Or.inr rfl
      | C =>
          exfalso
          obtain ⟨removed, survivor, _, allAtoms, two⟩ := shape.2
          have exhaustive : ∀ atom : M.Atom, atom = removed ∨ atom = survivor := by
            intro atom
            have member : atom ∈ ({removed, survivor} : Finset M.Atom) := by
              rw [← allAtoms]
              exact Finset.mem_univ atom
            simpa only [Finset.mem_insert, Finset.mem_singleton] using member
          obtain ⟨commonF, commonFAtom, commonFSide, commonFEdge⟩ :=
            (M.edgeAtAtomOnSide_iff F .bottom bond).mp firstBond
          obtain ⟨commonG, commonGAtom, commonGSide, commonGEdge⟩ :=
            (M.edgeAtAtomOnSide_iff G .top bond).mp secondBond
          have firstOnSegment : F ∈ M.segmentAtoms bond := by
            simpa only [commonFAtom, commonFEdge] using M.portAtom_mem_segmentAtoms commonF
          have secondOnSegment : G ∈ M.segmentAtoms bond := by
            simpa only [commonGAtom, commonGEdge] using M.portAtom_mem_segmentAtoms commonG
          rcases exhaustive F with firstRemoved | firstSurvivor
          · have secondSurvivor : G = survivor := by
              rcases exhaustive G with secondRemoved | secondSurvivor
              · exact False.elim (different (firstRemoved.trans secondRemoved.symm))
              · exact secondSurvivor
            have twoG : M.PieceIsTwoAt (Finset.univ.erase F) {G} G := by
              simpa only [← firstRemoved, ← secondSurvivor] using two
            have equalSides := fixed_side_eq_common_side_of_two_after_cut
              M hpath regular F G different twoG secondKind fixedG commonG
              secondAtom commonGAtom secondFixed
              (by simpa only [commonGEdge] using firstOnSegment)
            exact Side.noConfusion (secondSide.symm.trans (equalSides.trans commonGSide))
          · have secondRemoved : G = removed := by
              rcases exhaustive G with secondRemoved | secondSurvivor
              · exact secondRemoved
              · exact False.elim (different (firstSurvivor.trans secondSurvivor.symm))
            have twoF : M.PieceIsTwoAt (Finset.univ.erase G) {F} F := by
              simpa only [← firstSurvivor, ← secondRemoved] using two
            have equalSides := fixed_side_eq_common_side_of_two_after_cut
              M hpath regular G F different.symm twoF firstKind fixedF commonF
              firstAtom commonFAtom firstFixed
              (by simpa only [commonFEdge] using secondOnSegment)
            exact Side.noConfusion (firstSide.symm.trans (equalSides.trans commonFSide))

end Boltzmann.Molecule.OriginalThirtyThreeAOrientation
