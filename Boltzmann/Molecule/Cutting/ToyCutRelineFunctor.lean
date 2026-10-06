module

public import Boltzmann.Molecule.Cutting.ToyCutReline
public import Boltzmann.Molecule.Cutting.ToyRefinementPiece

/-!
# Refinement preserves actual relining maps

An atom equivalence, port equivalence and incident-edge embedding restrict
to the existing raw refinement carriers on mapped finite subsets. Their
maps are induced by the original identities, including the inverse port
map. Current-state fixed forms and newly freed forms both commute with
these maps. No equivalence of particle lines, cardinality-based choice,
target path certificate, or complete operation history is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

attribute [local instance] Classical.propDecidable

variable {M N : RawIncidence}
  (atoms : M.Atom ≃ N.Atom) (ports : M.Port ≃ N.Port)
  (edges : M.Edge ↪ N.Edge)
  (hAtom : ∀ p, N.portAtom (ports p) = atoms (M.portAtom p))
  (hEdge : ∀ p, N.portEdge (ports p) = edges (M.portEdge p))
  (S A : Finset M.Atom)

/-- Restrict the original atom equivalence to the actual selected atom subsets. -/
def toyRelineRefinementAtomEquiv :
    (M.toyRefinementPiece S A).Atom ≃
      (N.toyRefinementPiece (S.map atoms.toEmbedding) (A.map atoms.toEmbedding)).Atom :=
  ((M.toyFreeAtomEquiv A).trans
    (atoms.subtypeEquiv (fun _ => by simp))).trans
      (N.toyFreeAtomEquiv (A.map atoms.toEmbedding)).symm

/-- Restrict the original port equivalence to the exact retained port fibers. -/
def toyRelineRefinementPortEquiv :
    (M.toyRefinementPiece S A).Port ≃
      (N.toyRefinementPiece (S.map atoms.toEmbedding) (A.map atoms.toEmbedding)).Port :=
  ((M.toyFreePortEquiv A).trans
    (ports.subtypeEquiv (fun p => by
      simp only [mem_toyFreePiecePorts, hAtom, Finset.mem_map_equiv,
        Equiv.symm_apply_apply]))).trans
      (N.toyFreePortEquiv (A.map atoms.toEmbedding)).symm

private def retainedEdgeEmbedding :
    ↥(M.toyFreePieceEdges A) ↪ ↥(N.toyFreePieceEdges (A.map atoms.toEmbedding)) where
  toFun e := ⟨edges e.1, by
    obtain ⟨p, hp, he⟩ := (M.mem_toyFreePieceEdges A e.1).mp e.2
    apply (N.mem_toyFreePieceEdges (A.map atoms.toEmbedding) _).mpr
    refine ⟨ports p, ?_, ?_⟩
    · rw [hAtom]
      exact Finset.mem_map.mpr ⟨M.portAtom p, hp, rfl⟩
    · rw [hEdge, he]⟩
  inj' := fun _ _ he => Subtype.ext (edges.injective (congrArg Subtype.val he))

/-- Each retained refinement edge is sent along its original edge embedding. -/
def toyRelineRefinementEdgeEmbedding :
    (M.toyRefinementPiece S A).Edge ↪
      (N.toyRefinementPiece (S.map atoms.toEmbedding) (A.map atoms.toEmbedding)).Edge :=
  (M.toyFreeEdgeEquiv A).toEmbedding.trans
    ((retainedEdgeEmbedding atoms ports edges hAtom hEdge A).trans
      (N.toyFreeEdgeEquiv (A.map atoms.toEmbedding)).symm.toEmbedding)

/-- The induced atom map reads precisely the original atom map. -/
@[simp] theorem toyRelineRefinement_atom_decode (a : (M.toyRefinementPiece S A).Atom) :
    (N.toyFreeAtomEquiv (A.map atoms.toEmbedding)
      (toyRelineRefinementAtomEquiv atoms S A a)).1 = atoms (M.toyFreeAtomEquiv A a).1 := by
  simp [toyRelineRefinementAtomEquiv]

/-- The induced port map reads precisely the original port map. -/
@[simp] theorem toyRelineRefinement_port_decode (p : (M.toyRefinementPiece S A).Port) :
    (N.toyFreePortEquiv (A.map atoms.toEmbedding)
      (toyRelineRefinementPortEquiv atoms ports hAtom S A p)).1 =
        ports (M.toyFreePortEquiv A p).1 := by
  simp [toyRelineRefinementPortEquiv]

/-- The induced edge map reads precisely the original edge embedding. -/
@[simp] theorem toyRelineRefinement_edge_decode (e : (M.toyRefinementPiece S A).Edge) :
    (N.toyFreeEdgeEquiv (A.map atoms.toEmbedding)
      (toyRelineRefinementEdgeEmbedding atoms ports edges hAtom hEdge S A e)).1 =
        edges (M.toyFreeEdgeEquiv A e).1 := by
  simp [toyRelineRefinementEdgeEmbedding, retainedEdgeEmbedding]

private theorem refinement_portAtom (p : (M.toyRefinementPiece S A).Port) :
    (N.toyRefinementPiece (S.map atoms.toEmbedding) (A.map atoms.toEmbedding)).portAtom
      (toyRelineRefinementPortEquiv atoms ports hAtom S A p) =
        toyRelineRefinementAtomEquiv atoms S A ((M.toyRefinementPiece S A).portAtom p) := by
  apply (N.toyFreeAtomEquiv (A.map atoms.toEmbedding)).injective
  apply Subtype.ext
  rw [N.toyFreePiece_portAtom, toyRelineRefinement_port_decode,
    toyRelineRefinement_atom_decode, M.toyFreePiece_portAtom, hAtom]

private theorem refinement_portEdge (p : (M.toyRefinementPiece S A).Port) :
    (N.toyRefinementPiece (S.map atoms.toEmbedding) (A.map atoms.toEmbedding)).portEdge
      (toyRelineRefinementPortEquiv atoms ports hAtom S A p) =
        toyRelineRefinementEdgeEmbedding atoms ports edges hAtom hEdge S A
          ((M.toyRefinementPiece S A).portEdge p) := by
  apply (N.toyFreeEdgeEquiv (A.map atoms.toEmbedding)).injective
  apply Subtype.ext
  rw [N.toyFreePiece_portEdge, toyRelineRefinement_port_decode,
    toyRelineRefinement_edge_decode, M.toyFreePiece_portEdge, hEdge]

variable (hM : M.IsCMolecule) (hN : N.IsCMolecule)
  (hSide : ∀ p, N.portSide (ports p) = M.portSide p)
  (hForm : ∀ e, N.edgeForm (edges e) = M.edgeForm e)

include hM hN hForm in
private theorem refinement_edgeForm (e : (M.toyRefinementPiece S A).Edge) :
    (N.toyRefinementPiece (S.map atoms.toEmbedding) (A.map atoms.toEmbedding)).edgeForm
      (toyRelineRefinementEdgeEmbedding atoms ports edges hAtom hEdge S A e) =
        (M.toyRefinementPiece S A).edgeForm e := by
  change (if N.SegmentIntact (S.map atoms.toEmbedding)
      (N.toyFreeEdgeEquiv (A.map atoms.toEmbedding)
        (toyRelineRefinementEdgeEmbedding atoms ports edges hAtom hEdge S A e)).1
    then (N.toyFreePiece (A.map atoms.toEmbedding)).edgeForm
      (toyRelineRefinementEdgeEmbedding atoms ports edges hAtom hEdge S A e)
    else .nonemptyEnd .fixed) =
    (if M.SegmentIntact S (M.toyFreeEdgeEquiv A e).1
    then (M.toyFreePiece A).edgeForm e else .nonemptyEnd .fixed)
  rw [N.toyFreePiece_edgeForm, M.toyFreePiece_edgeForm,
    toyRelineRefinement_edge_decode]
  rw [toyReline_segmentIntact atoms ports edges hM hN hAtom hEdge,
    toyReline_segmentIntact atoms ports edges hM hN hAtom hEdge, hForm]

include hM hN hSide hForm in
/-- The actual induced maps satisfy the same primitive relining interface
after refinement, for arbitrary original current and selected subsets. -/
theorem toyRelineRefinement_preserves :
    let R := M.toyRefinementPiece S A
    let F := N.toyRefinementPiece (S.map atoms.toEmbedding) (A.map atoms.toEmbedding)
    let a := toyRelineRefinementAtomEquiv atoms S A
    let p := toyRelineRefinementPortEquiv atoms ports hAtom S A
    let e := toyRelineRefinementEdgeEmbedding atoms ports edges hAtom hEdge S A
    (∀ n, F.atomKind (a n) = R.atomKind n) ∧
    (∀ q, F.portAtom (p q) = a (R.portAtom q)) ∧
    (∀ q, F.portSide (p q) = R.portSide q) ∧
    (∀ q, F.portEdge (p q) = e (R.portEdge q)) ∧
    (∀ b, F.edgeForm (e b) = R.edgeForm b) := by
  refine ⟨?_, refinement_portAtom atoms ports hAtom S A, ?_,
    refinement_portEdge atoms ports edges hAtom hEdge S A,
    refinement_edgeForm atoms ports edges hAtom hEdge S A hM hN hForm⟩
  · intro a
    exact (N.toyRefinementPiece_isCMolecule hN _ _ _).trans
      (M.toyRefinementPiece_isCMolecule hM _ _ _).symm
  · intro p
    change N.portSide (N.toyFreePortEquiv (A.map atoms.toEmbedding)
      (toyRelineRefinementPortEquiv atoms ports hAtom S A p)).1 =
        M.portSide (M.toyFreePortEquiv A p).1
    rw [toyRelineRefinement_port_decode, hSide]

end

end Boltzmann.Molecule.RawIncidence
