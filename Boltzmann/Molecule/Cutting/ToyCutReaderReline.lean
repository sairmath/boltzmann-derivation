module

public import Boltzmann.Molecule.Cutting.ToyCutRelineShapes
public import Boltzmann.Molecule.Cutting.ToyGoodness

/-!
# Actual reader and support transport under C-cut relining

The new all-edge reader is pulled back through the supplied edge embedding
and atom equivalence. Goodness keeps the same original atom and port witnesses,
including one support-wide A alternative and both B inequalities. Extra target
empty-edge coordinates are harmless because no mapped atomic port reads them.

No line equivalence, integration measure equivalence, source-factor transport,
initial-link factorization, or complete legal operation history is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

variable {M N : RawIncidence}

/-- Pull the actual edge phases and atom times through their explicit maps. -/
def toyRelineAssociatedReader (atoms : M.Atom ≃ N.Atom) (edges : M.Edge ↪ N.Edge)
    (d : ℕ) (z : Definition73AllEdgeRealAssociatedVariables d N) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  (fun e => z.1 (edges e), fun a => z.2 (atoms a))

/-- The phase at a mapped port is the phase of that actual target edge. -/
theorem toyRelineAssociatedReader_port
    (atoms : M.Atom ≃ N.Atom) (ports : M.Port ≃ N.Port) (edges : M.Edge ↪ N.Edge)
    (hEdge : ∀ p, N.portEdge (ports p) = edges (M.portEdge p))
    (d : ℕ) (z : Definition73AllEdgeRealAssociatedVariables d N) (p : M.Port) :
    (toyRelineAssociatedReader atoms edges d z).1 (M.portEdge p) =
      z.1 (N.portEdge (ports p)) := by
  rw [hEdge]
  rfl

/-- The event time remains that of the actual corresponding atom. -/
theorem toyRelineAssociatedReader_time
    (atoms : M.Atom ≃ N.Atom) (edges : M.Edge ↪ N.Edge)
    (d : ℕ) (z : Definition73AllEdgeRealAssociatedVariables d N) (a : M.Atom) :
    (toyRelineAssociatedReader atoms edges d z).2 a = z.2 (atoms a) := rfl

variable (atoms : M.Atom ≃ N.Atom) (ports : M.Port ≃ N.Port)
  (edges : M.Edge ↪ N.Edge)
variable (hM : M.IsCMolecule) (hN : N.IsCMolecule)
variable (hAtom : ∀ p, N.portAtom (ports p) = atoms (M.portAtom p))
  (hSide : ∀ p, N.portSide (ports p) = M.portSide p)
  (hEdge : ∀ p, N.portEdge (ports p) = edges (M.portEdge p))
  (hForm : ∀ e, N.edgeForm (edges e) = M.edgeForm e)
variable (layersM : LayerData M) (layersN : LayerData N)
  (hLayer : ∀ a, (layersN.atomLayer (atoms a)).1 = (layersM.atomLayer a).1)

include hM hN hAtom hSide hEdge hForm hLayer in
/-- Definition9.4(3b) keeps the same fixed ends and support-wide alternative. -/
theorem toyReline_goodThirtyThreeA (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d N))
    (S A : Finset M.Atom) :
    N.ToyGoodThirtyThreeA layersN d epsilon support
        (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) ↔
      M.ToyGoodThirtyThreeA layersM d epsilon
        (toyRelineAssociatedReader atoms edges d '' support) S A := by
  have hlayer (a b : M.Atom) :
      layersN.atomLayer (atoms a) ≠ layersN.atomLayer (atoms b) ↔
        layersM.atomLayer a ≠ layersM.atomLayer b := by
    apply not_congr
    constructor
    · intro heq
      apply Subtype.ext
      exact (hLayer a).symm.trans
        ((congrArg (fun k : AtomLayer layersN.bounds => k.1) heq).trans (hLayer b))
    · intro heq
      apply Subtype.ext
      exact (hLayer a).trans
        ((congrArg (fun k : AtomLayer layersM.bounds => k.1) heq).trans (hLayer b).symm)
  simp only [ToyGoodThirtyThreeA,
    toyReline_pieceIsThirtyThreeA atoms ports edges hM hN hAtom hSide hEdge hForm,
    atoms.symm.exists_congr_left, Equiv.symm_symm, ne_eq, atoms.injective.eq_iff,
    toyReline_map_eq_pair, ports.symm.exists_congr_left,
    toyReline_fixedPiecePortsAt atoms ports edges hM hN hAtom hSide hEdge hForm,
    Finset.mem_map_equiv, Equiv.symm_apply_apply, hEdge, hlayer,
    Set.forall_mem_image, toyRelineAssociatedReader]

include hM hN hAtom hSide hEdge hForm in
/-- Definition9.4(3c) keeps the actual distinct end pair at one atom. -/
theorem toyReline_goodThirtyThreeB (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d N))
    (S A : Finset M.Atom) :
    N.ToyGoodThirtyThreeB d epsilon support
        (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) ↔
      M.ToyGoodThirtyThreeB d epsilon
        (toyRelineAssociatedReader atoms edges d '' support) S A := by
  simp only [ToyGoodThirtyThreeB,
    toyReline_pieceIsThirtyThreeB atoms ports edges hM hN hAtom hSide hEdge hForm,
    atoms.symm.exists_congr_left, Equiv.symm_symm, ne_eq, atoms.injective.eq_iff,
    toyReline_map_eq_pair, ports.symm.exists_congr_left,
    Finset.mem_map_equiv, Equiv.symm_apply_apply, hAtom, hEdge,
    edges.injective.eq_iff, (show ∀ a, N.atomKind a = .C from hN),
    (show ∀ a, M.atomKind a = .C from hM),
    toyReline_piecePortForm atoms ports edges hM hN hAtom hSide hEdge hForm,
    Set.forall_mem_image, toyRelineAssociatedReader]

include hM hN hAtom hSide hEdge hForm hLayer in
/-- Either original good thirty-three alternative transports in both directions. -/
theorem toyReline_goodThirtyThree (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d N))
    (S A : Finset M.Atom) :
    N.ToyGoodThirtyThree layersN d epsilon support
        (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) ↔
      M.ToyGoodThirtyThree layersM d epsilon
        (toyRelineAssociatedReader atoms edges d '' support) S A := by
  exact or_congr
    (toyReline_goodThirtyThreeA atoms ports edges hM hN hAtom hSide hEdge hForm
      layersM layersN hLayer d epsilon support S A)
    (toyReline_goodThirtyThreeB atoms ports edges hM hN hAtom hSide hEdge hForm
      d epsilon support S A)

include hM hN hAtom hSide hEdge hForm hLayer in
/-- The universal state-relative goodness predicate uses the exact reader image. -/
theorem toyReline_allThirtyThreeGood (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d N)) :
    N.ToyAllThirtyThreeGood layersN d epsilon support ↔
      M.ToyAllThirtyThreeGood layersM d epsilon
        (toyRelineAssociatedReader atoms edges d '' support) := by
  constructor
  · intro h S A hAS hshape
    apply (toyReline_goodThirtyThree atoms ports edges hM hN hAtom hSide hEdge hForm
      layersM layersN hLayer d epsilon support S A).mp
    apply h (S.map atoms.toEmbedding) (A.map atoms.toEmbedding)
      (Finset.map_subset_map.mpr hAS)
    exact (toyReline_pieceIsThirtyThree atoms ports edges hM hN hAtom hSide hEdge hForm
      S A).mpr hshape
  · intro h S A hAS hshape
    let S' := S.map atoms.symm.toEmbedding
    let A' := A.map atoms.symm.toEmbedding
    have hS : S'.map atoms.toEmbedding = S := by
      ext a
      simp only [S', Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    have hA : A'.map atoms.toEmbedding = A := by
      ext a
      simp only [A', Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [← hS, ← hA] at hshape ⊢
    apply (toyReline_goodThirtyThree atoms ports edges hM hN hAtom hSide hEdge hForm
      layersM layersN hLayer d epsilon support S' A').mpr
    exact h S' A' (Finset.map_subset_map.mpr hAS)
      ((toyReline_pieceIsThirtyThree atoms ports edges hM hN hAtom hSide hEdge hForm
        S' A').mp hshape)

end
end Boltzmann.Molecule.RawIncidence
