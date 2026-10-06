module

public import Boltzmann.Molecule.Cutting.Section15WeakGoodThree
public import Boltzmann.Molecule.Cutting.ToyCutMainReaders
public import Boltzmann.Molecule.Cutting.ToyCutStateReaders
public import Boltzmann.Molecule.Cutting.ToyCutRelineShapes
public import Boltzmann.Molecule.Cutting.ToyRefinementDegree

/-!
# The common-source native weak-good-three criterion

Source: Definition 9.4(3a), equation (9.46), reused in Proposition 15.10(1).
The current and all prior complete outputs have their actual composed
readers from ONE source. The time alternative compares current and prior
readings of the SAME source point. It is deliberately not a predicate on
the current output's image support, which would lose the prior coordinate.
This is a sufficient weak subcriterion, not a redefinition of all GoodThree.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

/-- The weak alternatives of source (9.46), now using genuine ports and
atoms of the current and earlier actual complete outputs. -/
def Section15NativeWeakGoodThree (source : RawIncidence) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source))
    (prior : List (ToyCutReadOutput source d)) (output : ToyCutReadOutput source d) : Prop :=
  output.1.incidence.PieceIsThree Finset.univ Finset.univ ∧
    ∃ a : output.1.incidence.Atom, (Finset.univ : Finset output.1.incidence.Atom) = {a} ∧
      output.1.incidence.atomKind a = .C ∧
      (∃ p : output.1.incidence.Port, output.1.incidence.portAtom p = a ∧
        output.1.incidence.edgeForm (output.1.incidence.portEdge p) = .nonemptyEnd .fixed) ∧
      ((∃ p q : output.1.incidence.Port,
        output.1.incidence.portAtom p = a ∧ output.1.incidence.portAtom q = a ∧
        output.1.incidence.portEdge p ≠ output.1.incidence.portEdge q ∧
        (∃ status, output.1.incidence.edgeForm (output.1.incidence.portEdge p) = .nonemptyEnd status) ∧
        (∃ status, output.1.incidence.edgeForm (output.1.incidence.portEdge q) = .nonemptyEnd status) ∧
        ∀ z ∈ support, dist ((output.2 z).1 (output.1.incidence.portEdge p)).2
          ((output.2 z).1 (output.1.incidence.portEdge q)).2 ≤ initialLinkFarFactor d epsilon) ∨
      (∃ earlier ∈ prior, ∃ b : earlier.1.incidence.Atom, ∃ p : earlier.1.incidence.Port,
        earlier.1.incidence.portAtom p = b ∧
        (earlier.1.incidence.edgeForm (earlier.1.incidence.portEdge p) = .nonemptyEnd .free ∨
          earlier.1.incidence.edgeForm (earlier.1.incidence.portEdge p) = .bond) ∧
        ∀ z ∈ support, |(output.2 z).2 a - (earlier.2 z).2 b| ≤ initialLinkFarFactor d epsilon))

/-- A structural and coordinate certificate for an actual emitted piece.
All maps come from the existing cut executor. No shape or goodness is a
field. The original live-cut condition is an ordinary carrier inclusion. -/
structure Section15WeakReadPiece (M : RawIncidence) (d : ℕ)
    (entry : Finset M.Atom × Finset M.Atom) (output : ToyCutReadOutput M d) where
  inside : entry.2 ⊆ entry.1
  map : (M.toyRefinementPiece entry.1 entry.2).ToyCutIncidenceMap output.1.incidence
  port : ∀ (p : (M.toyRefinementPiece entry.1 entry.2).Port)
    (z : Definition73AllEdgeRealAssociatedVariables d M),
    (output.2 z).1 (output.1.incidence.portEdge (map.ports p)) =
      z.1 (M.portEdge (M.toyFreePortEquiv entry.2 p).val) ∧
    (output.2 z).2 (output.1.incidence.portAtom (map.ports p)) =
      z.2 (M.portAtom (M.toyFreePortEquiv entry.2 p).val)

namespace Section15WeakReadPiece
variable {M : RawIncidence} {d : ℕ} {entry : Finset M.Atom × Finset M.Atom}
  {output : ToyCutReadOutput M d}

def liftPort (certificate : M.Section15WeakReadPiece d entry output)
    (p : M.Port) (member : M.portAtom p ∈ entry.2) : output.1.incidence.Port :=
  certificate.map.ports ((M.toyFreePortEquiv entry.2).symm
    ⟨p, (M.mem_toyFreePiecePorts entry.2 p).mpr member⟩)

def liftAtom (certificate : M.Section15WeakReadPiece d entry output)
    (a : M.AtomIn entry.2) : output.1.incidence.Atom :=
  certificate.map.atoms ((M.toyFreeAtomEquiv entry.2).symm a)

theorem liftPort_atom (certificate : M.Section15WeakReadPiece d entry output)
    (p : M.Port) (member : M.portAtom p ∈ entry.2) :
    output.1.incidence.portAtom (certificate.liftPort p member) =
      certificate.liftAtom ⟨M.portAtom p, member⟩ := by
  rw [liftPort, certificate.map.portAtom]
  apply congrArg certificate.map.atoms
  apply (M.toyFreeAtomEquiv entry.2).injective
  apply Subtype.ext
  simp only [M.toyFreePiece_portAtom, Equiv.apply_symm_apply]

theorem liftPort_phase (certificate : M.Section15WeakReadPiece d entry output)
    (p : M.Port) (member : M.portAtom p ∈ entry.2)
    (z : Definition73AllEdgeRealAssociatedVariables d M) :
    (output.2 z).1 (output.1.incidence.portEdge (certificate.liftPort p member)) = z.1 (M.portEdge p) := by
  simpa only [liftPort, Equiv.apply_symm_apply] using
    (certificate.port ((M.toyFreePortEquiv entry.2).symm
      ⟨p, (M.mem_toyFreePiecePorts entry.2 p).mpr member⟩) z).1

theorem liftPort_time (certificate : M.Section15WeakReadPiece d entry output)
    (p : M.Port) (member : M.portAtom p ∈ entry.2)
    (z : Definition73AllEdgeRealAssociatedVariables d M) :
    (output.2 z).2 (output.1.incidence.portAtom (certificate.liftPort p member)) = z.2 (M.portAtom p) := by
  simpa only [liftPort, Equiv.apply_symm_apply] using
    (certificate.port ((M.toyFreePortEquiv entry.2).symm
      ⟨p, (M.mem_toyFreePiecePorts entry.2 p).mpr member⟩) z).2

theorem liftPort_form (certificate : M.Section15WeakReadPiece d entry output)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (p : M.Port) (member : M.portAtom p ∈ entry.2) :
    output.1.incidence.edgeForm (output.1.incidence.portEdge (certificate.liftPort p member)) =
      M.piecePortForm entry.1 entry.2 p := by
  rw [liftPort, certificate.map.portEdge, certificate.map.edgeForm]
  simpa only [Equiv.apply_symm_apply] using M.toyRefinementPiece_initial_form path allC entry.1 entry.2
    ((M.toyFreePortEquiv entry.2).symm ⟨p, (M.mem_toyFreePiecePorts entry.2 p).mpr member⟩)

theorem liftPort_edges_distinct (certificate : M.Section15WeakReadPiece d entry output)
    (p q : M.Port) (hp : M.portAtom p ∈ entry.2) (hq : M.portAtom q ∈ entry.2)
    (different : M.portEdge p ≠ M.portEdge q) :
    output.1.incidence.portEdge (certificate.liftPort p hp) ≠
      output.1.incidence.portEdge (certificate.liftPort q hq) := by
  intro equal
  rw [liftPort, liftPort, certificate.map.portEdge, certificate.map.portEdge] at equal
  have source := certificate.map.edges.injective equal
  have decoded := congrArg (fun e => (M.toyFreeEdgeEquiv entry.2 e).val) source
  exact different (by simpa only [toyRefinementPiece, M.toyFreePiece_portEdge,
    Equiv.apply_symm_apply] using decoded)

/-- The complete native three shape is proved by the actual incidence
map and the nested original port forms. -/
theorem three (certificate : M.Section15WeakReadPiece d entry output)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule) :
    output.1.incidence.PieceIsThree Finset.univ Finset.univ ↔ M.PieceIsThree entry.1 entry.2 := by
  let map := certificate.map
  have hR := M.toyRefinementPiece_isCMolecule allC entry.1 entry.2
  have first := toyReline_pieceIsThree map.atoms map.ports map.edges hR (map.isCMolecule hR)
    map.portAtom map.portSide map.portEdge map.edgeForm Finset.univ Finset.univ
  have second := M.toyRefinementPiece_nested_three path allC (B := ∅) (C := entry.2)
    certificate.inside (Finset.empty_subset entry.2) (by simp)
  simp only [Finset.map_univ_equiv] at first
  simp only [Finset.sdiff_empty, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl entry.2)] at second
  exact first.trans second

end Section15WeakReadPiece
end
end Boltzmann.Molecule.RawIncidence
