module

public import Boltzmann.Molecule.CollisionEventClusterRank
public import Boltzmann.Molecule.ComponentRestrictionLineGraph
public import Boltzmann.Molecule.Connections

/-!
# Complete-component ownership supplies the original line-connection relation

Source: Definitions 3.1 and 3.19, and Footnote 8 in Definition 5.7.
The latter uses equality OR connectivity through the full atom set, so an
atom-free line remains a singleton component. The existing certified-line
bond-component theorem and line-graph/component equivalence are reused.
No induced-prefix, later-chapter estimate or dynamical fact is required.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Boltzmann.Combinatorics

noncomputable section

variable (M : RawIncidence)

private theorem fullBondConnected_of_atomBondConnected
    (orientation : M.BondOrientationWellFormed) {first second : M.Atom}
    (same : (M.atomBondMultigraph orientation).SameComponent first second) :
    M.SameBondComponentWithin M.atomFinset
      ⟨first, Finset.mem_univ _⟩ ⟨second, Finset.mem_univ _⟩ := by
  induction same with
  | rel first second adjacent =>
      obtain ⟨bond, connects⟩ := adjacent
      change Sym2.mk (orientation.parentAtom bond) (orientation.childAtom bond) =
        Sym2.mk first second at connects
      apply Relation.EqvGen.rel
      rcases Sym2.eq_iff.mp connects with forward | backward
      · exact Or.inl ((orientation.parent_iff_exists_bondEdge first second).mpr
          ⟨bond, forward.1.symm, forward.2.symm⟩)
      · exact Or.inr ((orientation.parent_iff_exists_bondEdge second first).mpr
          ⟨bond, backward.1.symm, backward.2.symm⟩)
  | refl atom => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private theorem fullConnection_trans (path : M.LinePathWellFormed)
    {first middle last : M.Line}
    (head : M.LinesConnectedVia M.atomFinset first middle)
    (tail : M.LinesConnectedVia M.atomFinset middle last) :
    M.LinesConnectedVia M.atomFinset first last := by
  obtain ⟨a, b, ha, hb, firstOn, middleOnB, ab⟩ := head
  obtain ⟨c, d, hc, hd, middleOnC, lastOn, cd⟩ := tail
  have middleEq := M.atomBond_componentOf_eq_of_atomsOnLine path middle middleOnB middleOnC
  have middleSame := M.fullBondConnected_of_atomBondConnected path.bondOrientation
    (((M.atomBondMultigraph path.bondOrientation).componentOf_eq_iff b c).mp middleEq)
  exact ⟨a, d, ha, hd, firstOn, lastOn, Relation.EqvGen.trans _ _ _ ab (Relation.EqvGen.trans _ _ _ middleSame cd)⟩

/-- Equality of the ORIGINAL complete line owners implies exactly the
equality-or-full-atom-connection relation printed in Footnote 8. Empty
lines use the equality alternative; no atom-incidence premise is added. -/
theorem eq_or_linesConnectedVia_atomFinset_of_componentOfLine_eq
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {first second : M.Line}
    (same : M.moleculeComponentOfLine path.lineEnds first =
      M.moleculeComponentOfLine path.lineEnds second) :
    first = second ∨ M.LinesConnectedVia M.atomFinset first second := by
  have connected := (M.sameComponent_lineCollision_iff_moleculeComponentOfLine_eq
    path top bottom first second).mpr same
  clear same
  induction connected with
  | rel first second adjacent =>
      obtain ⟨atom, endpoints⟩ := adjacent
      have firstOn : M.AtomOnLine atom first :=
        (M.mem_lineEndpoints_iff_atomOnLine path top bottom atom first).mp (by
          change M.lineEndpoints bottom atom = Sym2.mk first second at endpoints
          rw [endpoints]
          exact Sym2.mem_mk_left _ _)
      have secondOn : M.AtomOnLine atom second :=
        (M.mem_lineEndpoints_iff_atomOnLine path top bottom atom second).mp (by
          change M.lineEndpoints bottom atom = Sym2.mk first second at endpoints
          rw [endpoints]
          exact Sym2.mem_mk_right _ _)
      exact Or.inr ⟨atom, atom, Finset.mem_univ _, Finset.mem_univ _,
        firstOn, secondOn, Relation.EqvGen.refl _⟩
  | refl line => exact Or.inl rfl
  | symm _ _ _ ih =>
      exact ih.elim (fun equal => Or.inl equal.symm)
        (fun connection => Or.inr (M.linesConnectedVia_symm _ connection))
  | trans _ _ _ _ _ first last =>
      rcases first with rfl | first
      · exact last
      rcases last with rfl | last
      · exact Or.inr first
      exact Or.inr (M.fullConnection_trans path first last)

end

end Boltzmann.Molecule.RawIncidence
