module

public import Boltzmann.Molecule.Cutting.ToyCutReline

/-!
# Elementary C-piece shapes under relining

The same explicit atom, port, and edge maps preserve all elementary shapes.
There is no map or equivalence on particle lines. All witnesses are transported
pointwise, and each fixed end keeps its actual local side.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

variable {M N : RawIncidence}
variable (atoms : M.Atom ≃ N.Atom) (ports : M.Port ≃ N.Port)
  (edges : M.Edge ↪ N.Edge)
variable (hM : M.IsCMolecule) (hN : N.IsCMolecule)
variable (hAtom : ∀ p, N.portAtom (ports p) = atoms (M.portAtom p))
  (hSide : ∀ p, N.portSide (ports p) = M.portSide p)
  (hEdge : ∀ p, N.portEdge (ports p) = edges (M.portEdge p))
  (hForm : ∀ e, N.edgeForm (edges e) = M.edgeForm e)

/-- Exact singleton identity through the supplied atom equivalence. -/
theorem toyReline_map_eq_singleton (A : Finset M.Atom) (a : M.Atom) :
    A.map atoms.toEmbedding = {atoms a} ↔ A = {a} := by
  simpa only [Finset.map_singleton, Equiv.toEmbedding_apply] using
    (Finset.map_inj (f := atoms.toEmbedding) (s₁ := A) (s₂ := {a}))

/-- Exact unordered atom-pair identity, with both original witnesses retained. -/
theorem toyReline_map_eq_pair (A : Finset M.Atom) (a b : M.Atom) :
    A.map atoms.toEmbedding = {atoms a, atoms b} ↔ A = {a, b} := by
  simpa only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply] using
    (Finset.map_inj (f := atoms.toEmbedding) (s₁ := A) (s₂ := {a, b}))

include hM hN hAtom hSide hEdge hForm

/-- The degree-two condition preserves both fixed ends and their sides. -/
theorem toyReline_pieceIsTwoAt (S A : Finset M.Atom) (a : M.Atom) :
    N.PieceIsTwoAt (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) (atoms a) ↔
      M.PieceIsTwoAt S A a := by
  simp only [PieceIsTwoAt,
    toyReline_pieceDegree atoms ports edges hM hN hAtom hSide hEdge hForm,
    hN (atoms a), hM a, true_implies, reduceCtorEq, false_implies, and_true,
    toyReline_fixedPiecePortsAt atoms ports edges hM hN hAtom hSide hEdge hForm,
    Finset.forall_mem_map, Equiv.toEmbedding_apply, hSide]

/-- The actual two-port bond witnesses survive relining. -/
theorem toyReline_pieceBondBetween (S A : Finset M.Atom) (a b : M.Atom) :
    N.PieceBondBetween (S.map atoms.toEmbedding) (A.map atoms.toEmbedding)
      (atoms a) (atoms b) ↔ M.PieceBondBetween S A a b := by
  simp only [PieceBondBetween, ports.symm.exists_congr_left, Equiv.symm_symm,
    hAtom, atoms.injective.eq_iff,
    toyReline_piecePortForm atoms ports edges hM hN hAtom hSide hEdge hForm,
    toyReline_seesAtom atoms ports edges hM hN hAtom hSide hEdge]

/-- Singleton elementary shapes use the same actual atom. -/
theorem toyReline_pieceIsTwo (S A : Finset M.Atom) :
    N.PieceIsTwo (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) ↔
      M.PieceIsTwo S A := by
  simp only [PieceIsTwo, atoms.symm.exists_congr_left, Equiv.symm_symm,
    toyReline_map_eq_singleton,
    toyReline_pieceIsTwoAt atoms ports edges hM hN hAtom hSide hEdge hForm]

/-- Degree-three singleton shapes use the same actual atom. -/
theorem toyReline_pieceIsThree (S A : Finset M.Atom) :
    N.PieceIsThree (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) ↔
      M.PieceIsThree S A := by
  simp only [PieceIsThree, atoms.symm.exists_congr_left, Equiv.symm_symm,
    toyReline_map_eq_singleton,
    toyReline_pieceDegree atoms ports edges hM hN hAtom hSide hEdge hForm]

/-- Degree-four singleton shapes use the same actual atom. -/
theorem toyReline_pieceIsFour (S A : Finset M.Atom) :
    N.PieceIsFour (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) ↔
      M.PieceIsFour S A := by
  simp only [PieceIsFour, atoms.symm.exists_congr_left, Equiv.symm_symm,
    toyReline_map_eq_singleton,
    toyReline_pieceDegree atoms ports edges hM hN hAtom hSide hEdge hForm]

/-- The degree-three pair and its actual bond are preserved in both directions. -/
theorem toyReline_pieceIsThirtyThree (S A : Finset M.Atom) :
    N.PieceIsThirtyThree (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) ↔
      M.PieceIsThirtyThree S A := by
  simp only [PieceIsThirtyThree, atoms.symm.exists_congr_left, Equiv.symm_symm,
    ne_eq, atoms.injective.eq_iff, toyReline_map_eq_pair,
    toyReline_pieceDegree atoms ports edges hM hN hAtom hSide hEdge hForm,
    toyReline_pieceBondBetween atoms ports edges hM hN hAtom hSide hEdge hForm]

/-- The A-subtype keeps the actual second cut and its fixed-side condition. -/
theorem toyReline_pieceIsThirtyThreeA (S A : Finset M.Atom) :
    N.PieceIsThirtyThreeA (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) ↔
      M.PieceIsThirtyThreeA S A := by
  have htwo (m n : M.Atom) :
      N.PieceIsTwoAt ((S.map atoms.toEmbedding).erase (atoms m)) {atoms n} (atoms n) ↔
        M.PieceIsTwoAt (S.erase m) {n} n := by
    simpa only [Finset.map_erase, Finset.map_singleton, Equiv.toEmbedding_apply] using
      toyReline_pieceIsTwoAt atoms ports edges hM hN hAtom hSide hEdge hForm
        (S.erase m) {n} n
  simp only [PieceIsThirtyThreeA,
    toyReline_pieceIsThirtyThree atoms ports edges hM hN hAtom hSide hEdge hForm,
    atoms.symm.exists_congr_left, Equiv.symm_symm, ne_eq, atoms.injective.eq_iff,
    toyReline_map_eq_pair, htwo]

/-- The B-subtype is preserved without any particle-line condition. -/
theorem toyReline_pieceIsThirtyThreeB (S A : Finset M.Atom) :
    N.PieceIsThirtyThreeB (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) ↔
      M.PieceIsThirtyThreeB S A := by
  simp only [PieceIsThirtyThreeB,
    toyReline_pieceIsThirtyThree atoms ports edges hM hN hAtom hSide hEdge hForm,
    toyReline_pieceIsThirtyThreeA atoms ports edges hM hN hAtom hSide hEdge hForm]

/-- The degree-four pair preserves its actual bond and two atom identities. -/
theorem toyReline_pieceIsFortyFour (S A : Finset M.Atom) :
    N.PieceIsFortyFour (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) ↔
      M.PieceIsFortyFour S A := by
  simp only [PieceIsFortyFour, atoms.symm.exists_congr_left, Equiv.symm_symm,
    ne_eq, atoms.injective.eq_iff, toyReline_map_eq_pair,
    toyReline_pieceDegree atoms ports edges hM hN hAtom hSide hEdge hForm,
    toyReline_pieceBondBetween atoms ports edges hM hN hAtom hSide hEdge hForm]

/-- All five original elementary alternatives survive on the mapped state and cut. -/
theorem toyReline_pieceIsElementary (S A : Finset M.Atom) :
    N.PieceIsElementary (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) ↔
      M.PieceIsElementary S A := by
  simp only [PieceIsElementary,
    toyReline_pieceIsTwo atoms ports edges hM hN hAtom hSide hEdge hForm,
    toyReline_pieceIsThree atoms ports edges hM hN hAtom hSide hEdge hForm,
    toyReline_pieceIsFour atoms ports edges hM hN hAtom hSide hEdge hForm,
    toyReline_pieceIsThirtyThree atoms ports edges hM hN hAtom hSide hEdge hForm,
    toyReline_pieceIsFortyFour atoms ports edges hM hN hAtom hSide hEdge hForm]

end
end Boltzmann.Molecule.RawIncidence
