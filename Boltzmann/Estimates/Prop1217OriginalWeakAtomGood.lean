module

public import Boltzmann.Molecule.Cutting.Prop1217
public import Boltzmann.Molecule.Cutting.Prop124
public import Boltzmann.Molecule.Cutting.BondCountBridge

/-!
# Original physical weak atoms give good singleton pieces

In a well-formed acyclic molecule a singleton piece has no incident bond.
Thus the two original incident edges witnessing weak degeneracy are ends
of that same piece. Degree three supplies its actual fixed end; degree
four uses the corresponding original velocity alternative directly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem singleton_end
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (S : Finset M.Atom) (n : M.Atom) (p : M.Port) (owner : M.portAtom p = n) :
    M.PieceEndAt S {n} n p := by
  classical
  refine ⟨owner, ?_⟩
  intro bond
  have intactS := section12_segmentIntact_of_piecePortForm_eq_bond bond
  by_cases intactN : M.SegmentIntact {n} (M.portEdge p)
  · rw [M.piecePortForm_of_inside intactS intactN] at bond
    let hbond := path.bondOrientation
    let e : M.BondEdge := ⟨M.portEdge p, bond⟩
    have parent : hbond.parentAtom e = n :=
      Finset.mem_singleton.mp (intactN (M.bcb_parentAtom_mem_segmentAtoms hbond e))
    have child : hbond.childAtom e = n :=
      Finset.mem_singleton.mp (intactN (M.bcb_childAtom_mem_segmentAtoms hbond e))
    have via := hbond.parentVia_endpoints e
    rw [parent, child] at via
    exact acyclic n (Relation.TransGen.single ⟨e.val, via⟩)
  · rw [M.piecePortForm_singleton_eq_free owner intactS intactN] at bond
    exact EdgeForm.noConfusion bond

/-- A weak original atom cut as a Three or Four singleton is good under
the same original D. All witnessing ports, ends and the degree-three
fixed end are derived; no goodness witness is an input. -/
theorem q1217_original_weak_atom_singleton_good
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {d : ℕ} (D : M.SplittingData d) (S : Finset M.Atom) (n : M.Atom)
    (weak : M.definition1216WeaklyDegenerateAtom D n)
    (degree : M.pieceDegree S {n} n = 3 ∨ M.pieceDegree S {n} n = 4) :
    M.IsGoodPiece S {n} D := by
  obtain ⟨e, f, witness⟩ := weak
  obtain ⟨p, ownerP, edgeP⟩ := (M.mem_edgesAtAtom n e).mp witness.2.1
  obtain ⟨q, ownerQ, edgeQ⟩ := (M.mem_edgesAtAtom n f).mp witness.2.2.1
  have endP := singleton_end path acyclic S n p ownerP
  have endQ := singleton_end path acyclic S n q ownerQ
  rcases degree with three | four
  · obtain ⟨fixed, fixedEnd⟩ := M.exists_pieceFixedEndAt_of_pieceDegree_eq_three top bottom three
    exact Or.inl (definition1216_goodThree_of_weaklyDegenerateAtom witness three fixedEnd endP endQ edgeP edgeQ)
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (definition1216_goodFour_of_weaklyDegenerateAtom witness four endP endQ edgeP edgeQ))))

end Boltzmann.HardSphere
