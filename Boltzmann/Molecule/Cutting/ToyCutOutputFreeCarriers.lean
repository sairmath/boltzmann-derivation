module

public import Boltzmann.Molecule.Cutting.ToyCutOutputData
public import Boltzmann.Molecule.Cutting.ToyCutRawForms

/-!
# Original free-piece identities inside the actual free output

Atoms and ports are matched by their original identities. Each incident
edge is sent to its actual `(original edge, true)` copy, then to the native
component restriction name. This edge map is an embedding: the actual free
output additionally retains original empty edges. No line equivalence or
cardinality-based replacement is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

variable (M : RawIncidence) (A : Finset M.Atom)
  (layers : LayerData (M.toyCutRaw A).toyCutReline)
  (links : InitialLinkData (M.toyCutRaw A).toyCutReline)
  (hcut : (⟨(M.toyCutRaw A).toyCutReline, layers, links⟩ : MoleculeData).WellFormed)

private abbrev output : MoleculeData := M.toyCutOutputData A layers links hcut true

/-- The same original atom receives its actual free-output name. -/
def toyCutOutputFreeAtomEquiv : (M.toyFreePiece A).Atom ≃
    (output M A layers links hcut).incidence.Atom :=
  (M.toyFreeAtomEquiv A).trans
    ((Equiv.subtypeEquivRight (fun _ => (decide_eq_true_iff).symm)).trans
      (M.toyCutOutputAtomEquiv A layers links hcut true).symm)

/-- The same original retained port receives its actual free-output name. -/
def toyCutOutputFreePortEquiv : (M.toyFreePiece A).Port ≃
    (output M A layers links hcut).incidence.Port :=
  (M.toyFreePortEquiv A).trans
    ((Equiv.subtypeEquivRight (fun p =>
      (M.mem_toyFreePiecePorts A p).trans (decide_eq_true_iff).symm)).trans
        (M.toyCutOutputPortEquiv A layers links hcut true).symm)

/-- Atom decoding is the original free-piece atom, pointwise. -/
@[simp] theorem toyCutOutputFreeAtomEquiv_decode (atom : (M.toyFreePiece A).Atom) :
    (M.toyCutOutputAtomEquiv A layers links hcut true
      (M.toyCutOutputFreeAtomEquiv A layers links hcut atom)).1 =
        (M.toyFreeAtomEquiv A atom).1 := by
  simp only [toyCutOutputFreeAtomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- Port decoding is the original free-piece port, pointwise. -/
@[simp] theorem toyCutOutputFreePortEquiv_decode (port : (M.toyFreePiece A).Port) :
    (M.toyCutOutputPortEquiv A layers links hcut true
      (M.toyCutOutputFreePortEquiv A layers links hcut port)).1 =
        (M.toyFreePortEquiv A port).1 := by
  simp only [toyCutOutputFreePortEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private def freeEdgeCopy (edge : (M.toyFreePiece A).Edge) :
    ↥(M.toyCutEdgeCopies A) := by
  refine ⟨((M.toyFreeEdgeEquiv A edge).1, true), ?_⟩
  obtain ⟨port, hp, he⟩ := (M.mem_toyFreePieceEdges A _).mp
    (M.toyFreeEdgeEquiv A edge).2
  exact (M.mem_toyCutEdgeCopies A _ true).mpr
    (Or.inl ⟨port, he, (M.toyCutPortSide_eq_true A port).mpr hp⟩)

private def freeEdgeTarget (edge : (M.toyFreePiece A).Edge) :
    {edge : (M.toyCutRaw A).toyCutReline.Edge //
      (M.toyCutEdgeEquiv A edge).1.2 = true} :=
  ⟨M.toyCutEdgeNaming A (M.freeEdgeCopy A edge), by
    change ((M.toyCutEdgeNaming A).symm
      (M.toyCutEdgeNaming A (M.freeEdgeCopy A edge))).1.2 = true
    rw [Equiv.symm_apply_apply]
    rfl⟩

/-- Each original incident edge maps to its actual free-side edge copy. -/
def toyCutOutputFreeEdgeEmbedding : (M.toyFreePiece A).Edge ↪
    (output M A layers links hcut).incidence.Edge where
  toFun edge := (M.toyCutOutputEdgeEquiv A layers links hcut true).symm
    (M.freeEdgeTarget A edge)
  inj' first second same := by
    have ht := (M.toyCutOutputEdgeEquiv A layers links hcut true).symm.injective same
    have hn := congrArg Subtype.val ht
    have hc := (M.toyCutEdgeNaming A).injective hn
    apply (M.toyFreeEdgeEquiv A).injective
    apply Subtype.ext
    exact congrArg (fun c : ↥(M.toyCutEdgeCopies A) => c.1.1) hc

/-- The embedding decodes to the original edge and the literal free-side tag. -/
@[simp] theorem toyCutOutputFreeEdgeEmbedding_decode (edge : (M.toyFreePiece A).Edge) :
    (M.toyCutEdgeEquiv A
      (M.toyCutOutputEdgeEquiv A layers links hcut true
        (M.toyCutOutputFreeEdgeEmbedding A layers links hcut edge)).1).1 =
      ((M.toyFreeEdgeEquiv A edge).1, true) := by
  change (M.toyCutEdgeEquiv A
    ((M.toyCutOutputEdgeEquiv A layers links hcut true)
      ((M.toyCutOutputEdgeEquiv A layers links hcut true).symm
        (M.freeEdgeTarget A edge))).1).1 = _
  rw [Equiv.apply_symm_apply]
  change ((M.toyCutEdgeNaming A).symm
    (M.toyCutEdgeNaming A (M.freeEdgeCopy A edge))).1 = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Actual output ports have exactly the mapped original port atoms. -/
theorem toyCutOutputFree_portAtom (port : (M.toyFreePiece A).Port) :
    (output M A layers links hcut).incidence.portAtom
        (M.toyCutOutputFreePortEquiv A layers links hcut port) =
      M.toyCutOutputFreeAtomEquiv A layers links hcut ((M.toyFreePiece A).portAtom port) := by
  apply (M.toyCutOutputAtomEquiv A layers links hcut true).injective
  apply Subtype.ext
  rw [(M.toyCutOutput_port_incidence A layers links hcut true _).1,
    M.toyCutOutputFreePortEquiv_decode, M.toyCutOutputFreeAtomEquiv_decode,
    M.toyFreePiece_portAtom]

/-- Physical port orientation is unchanged by the actual output naming. -/
theorem toyCutOutputFree_portSide (port : (M.toyFreePiece A).Port) :
    (output M A layers links hcut).incidence.portSide
        (M.toyCutOutputFreePortEquiv A layers links hcut port) =
      (M.toyFreePiece A).portSide port := by
  rw [(M.toyCutOutput_port_incidence A layers links hcut true _).2.1,
    M.toyCutOutputFreePortEquiv_decode, M.toyFreePiece_portSide]

/-- Actual output incidence uses the embedded original incident edge. -/
theorem toyCutOutputFree_portEdge (port : (M.toyFreePiece A).Port) :
    (output M A layers links hcut).incidence.portEdge
        (M.toyCutOutputFreePortEquiv A layers links hcut port) =
      M.toyCutOutputFreeEdgeEmbedding A layers links hcut ((M.toyFreePiece A).portEdge port) := by
  apply (M.toyCutOutputEdgeEquiv A layers links hcut true).injective
  apply Subtype.ext
  apply (M.toyCutEdgeEquiv A).injective
  apply Subtype.ext
  rw [(M.toyCutOutput_port_incidence A layers links hcut true _).2.2,
    M.toyCutOutputFreePortEquiv_decode, M.toyCutRaw_portEdge_decode,
    M.toyCutOutputFreeEdgeEmbedding_decode, M.toyFreePiece_portEdge]
  apply Prod.ext
  · rfl
  exact (M.toyCutPortSide_eq_true A _).mpr
    ((M.mem_toyFreePiecePorts A _).mp (M.toyFreePortEquiv A port).2)

/-- Every embedded edge keeps the existing free-piece form, including inherited fixed ends. -/
theorem toyCutOutputFree_edgeForm (hC : M.IsCMolecule)
    (edge : (M.toyFreePiece A).Edge) :
    (output M A layers links hcut).incidence.edgeForm
        (M.toyCutOutputFreeEdgeEmbedding A layers links hcut edge) =
      (M.toyFreePiece A).edgeForm edge := by
  rw [M.toyCutOutput_edgeForm, M.toyCutRaw_edgeForm,
    M.toyCutOutputFreeEdgeEmbedding_decode]
  obtain ⟨port, hp, he⟩ := (M.mem_toyFreePieceEdges A _).mp
    (M.toyFreeEdgeEquiv A edge).2
  have hc := M.toyCutCrosses_iff_not_intact_of_mem hC hp
  rw [he] at hc
  rw [hc, M.toyFreePiece_edgeForm]
  simp only [↓reduceIte]
  split <;> simp_all

/-- The actual free output is C-only whenever the original molecule is C-only. -/
theorem toyCutOutputFree_isCMolecule (hC : M.IsCMolecule) :
    (output M A layers links hcut).incidence.IsCMolecule := by
  intro atom
  rw [M.toyCutOutput_atomKind]
  exact hC _

end

end Boltzmann.Molecule.RawIncidence
