module

public import Boltzmann.Molecule.Cutting.ToyCutOutputData
public import Boltzmann.Molecule.Cutting.ToyCutRawForms
public import Boltzmann.Molecule.Cutting.ToyRefinementPiece

/-!
# Actual fixed output and the original residual port carrier

The maps start from the existing current-state raw carrier on `Aᶜ` and
land in the genuine standalone fixed output. Atoms and ports are matched
by their original identities; an incident edge is sent to its literal
false-side copy. The edge map is an embedding, without a claim about empty
edges or a correspondence of the old particle-line carriers. The actual
output has its own certified serial-component lines and internal links.

These primitive identities retain every already fixed port form. They do
not assert a complete multi-step cutting history or transfer the raw
prototype's particle-line or link naming to the standalone output.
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

/-- The residual atom and the actual fixed-output atom have the same original identity. -/
def toyCutOutputFixedAtomEquiv :
    (M.toyRefinementPiece Aᶜ Aᶜ).Atom ≃
      (M.toyCutOutputData A layers links hcut false).incidence.Atom :=
  ((M.toyFreeAtomEquiv Aᶜ).trans
    (Equiv.subtypeEquivRight (fun _ => by simp))).trans
      (M.toyCutOutputAtomEquiv A layers links hcut false).symm

/-- The residual port and the actual fixed-output port have the same original identity. -/
def toyCutOutputFixedPortEquiv :
    (M.toyRefinementPiece Aᶜ Aᶜ).Port ≃
      (M.toyCutOutputData A layers links hcut false).incidence.Port :=
  ((M.toyFreePortEquiv Aᶜ).trans
    (Equiv.subtypeEquivRight (fun _ => by simp))).trans
      (M.toyCutOutputPortEquiv A layers links hcut false).symm

private def fixedCopy (edge : ↥(M.toyFreePieceEdges Aᶜ)) :
    {edge : (M.toyCutRaw A).toyCutReline.Edge //
      (M.toyCutEdgeEquiv A edge).1.2 = false} := by
  have hm : (edge.1, false) ∈ M.toyCutEdgeCopies A := by
    obtain ⟨p, hp, he⟩ := (M.mem_toyFreePieceEdges Aᶜ edge.1).mp edge.2
    exact (M.mem_toyCutEdgeCopies A edge.1 false).mpr
      (Or.inl ⟨p, he, (M.toyCutPortSide_eq_false A p).mpr (Finset.mem_compl.mp hp)⟩)
  exact ⟨M.toyCutEdgeNaming A ⟨(edge.1, false), hm⟩, by
    change ((M.toyCutEdgeNaming A).symm (M.toyCutEdgeNaming A _)).1.2 = false
    rw [Equiv.symm_apply_apply]⟩

private theorem fixedCopy_decode (edge : ↥(M.toyFreePieceEdges Aᶜ)) :
    (M.toyCutEdgeEquiv A (fixedCopy M A edge).1).1 = (edge.1, false) := by
  change ((M.toyCutEdgeNaming A).symm (M.toyCutEdgeNaming A _)).1 = _
  rw [Equiv.symm_apply_apply]

/-- Send each actual retained edge to the false copy of that same original edge. -/
def toyCutOutputFixedEdgeEmbedding :
    (M.toyRefinementPiece Aᶜ Aᶜ).Edge ↪
      (M.toyCutOutputData A layers links hcut false).incidence.Edge where
  toFun e := (M.toyCutOutputEdgeEquiv A layers links hcut false).symm
    (fixedCopy M A (M.toyFreeEdgeEquiv Aᶜ e))
  inj' := by
    intro e f he
    have hc := congrArg (fun x =>
      (M.toyCutEdgeEquiv A (M.toyCutOutputEdgeEquiv A layers links hcut false x).1).1.1) he
    simp only [Equiv.apply_symm_apply, fixedCopy_decode] at hc
    exact (M.toyFreeEdgeEquiv Aᶜ).injective (Subtype.ext hc)

/-- Atom decoding commutes with the fixed-output atom equivalence. -/
@[simp] theorem toyCutOutputFixed_atom_decode
    (atom : (M.toyRefinementPiece Aᶜ Aᶜ).Atom) :
    (M.toyCutOutputAtomEquiv A layers links hcut false
      (M.toyCutOutputFixedAtomEquiv A layers links hcut atom)).1 =
        (M.toyFreeAtomEquiv Aᶜ atom).1 := by
  simp [toyCutOutputFixedAtomEquiv]

/-- Port decoding commutes with the fixed-output port equivalence. -/
@[simp] theorem toyCutOutputFixed_port_decode
    (port : (M.toyRefinementPiece Aᶜ Aᶜ).Port) :
    (M.toyCutOutputPortEquiv A layers links hcut false
      (M.toyCutOutputFixedPortEquiv A layers links hcut port)).1 =
        (M.toyFreePortEquiv Aᶜ port).1 := by
  simp [toyCutOutputFixedPortEquiv]

/-- The full copied-edge name records both the original edge and the fixed side. -/
@[simp] theorem toyCutOutputFixed_edge_decode
    (edge : (M.toyRefinementPiece Aᶜ Aᶜ).Edge) :
    (M.toyCutEdgeEquiv A (M.toyCutOutputEdgeEquiv A layers links hcut false
      (M.toyCutOutputFixedEdgeEmbedding A layers links hcut edge)).1).1 =
        ((M.toyFreeEdgeEquiv Aᶜ edge).1, false) := by
  simp only [toyCutOutputFixedEdgeEmbedding, Function.Embedding.coeFn_mk,
    Equiv.apply_symm_apply, fixedCopy_decode]

private theorem fixedPort_atom
    (port : (M.toyRefinementPiece Aᶜ Aᶜ).Port) :
    (M.toyCutOutputData A layers links hcut false).incidence.portAtom
      (M.toyCutOutputFixedPortEquiv A layers links hcut port) =
        M.toyCutOutputFixedAtomEquiv A layers links hcut
          ((M.toyRefinementPiece Aᶜ Aᶜ).portAtom port) := by
  apply (M.toyCutOutputAtomEquiv A layers links hcut false).injective
  apply Subtype.ext
  rw [(M.toyCutOutput_port_incidence A layers links hcut false _).1,
    M.toyCutOutputFixed_port_decode, M.toyCutOutputFixed_atom_decode]
  exact (M.toyFreePiece_portAtom Aᶜ port).symm

private theorem fixedPort_edge
    (port : (M.toyRefinementPiece Aᶜ Aᶜ).Port) :
    (M.toyCutOutputData A layers links hcut false).incidence.portEdge
      (M.toyCutOutputFixedPortEquiv A layers links hcut port) =
        M.toyCutOutputFixedEdgeEmbedding A layers links hcut
          ((M.toyRefinementPiece Aᶜ Aᶜ).portEdge port) := by
  apply (M.toyCutOutputEdgeEquiv A layers links hcut false).injective
  apply Subtype.ext
  apply (M.toyCutEdgeEquiv A).injective
  apply Subtype.ext
  rw [(M.toyCutOutput_port_incidence A layers links hcut false _).2.2,
    M.toyCutOutputFixed_port_decode, M.toyCutRaw_portEdge_decode,
    M.toyCutOutputFixed_edge_decode]
  change (M.portEdge (M.toyFreePortEquiv Aᶜ port).1,
    M.toyCutPortSide A (M.toyFreePortEquiv Aᶜ port).1) = _
  rw [M.toyFreePiece_portEdge]
  have hp := (M.mem_toyFreePiecePorts Aᶜ _).mp (M.toyFreePortEquiv Aᶜ port).2
  rw [(M.toyCutPortSide_eq_false A _).mpr (Finset.mem_compl.mp hp)]

private theorem fixedEdge_form (hC : M.IsCMolecule)
    (edge : (M.toyRefinementPiece Aᶜ Aᶜ).Edge) :
    (M.toyCutOutputData A layers links hcut false).incidence.edgeForm
      (M.toyCutOutputFixedEdgeEmbedding A layers links hcut edge) =
        (M.toyRefinementPiece Aᶜ Aᶜ).edgeForm edge := by
  obtain ⟨p, hp, he⟩ := (M.mem_toyFreePieceEdges Aᶜ _).mp
    (M.toyFreeEdgeEquiv Aᶜ edge).2
  have hcross : M.ToyCutCrosses A (M.toyFreeEdgeEquiv Aᶜ edge).1 ↔
      ¬M.SegmentIntact Aᶜ (M.toyFreeEdgeEquiv Aᶜ edge).1 := by
    rw [← he, ← M.toyCutCrosses_compl]
    exact M.toyCutCrosses_iff_not_intact_of_mem hC hp
  rw [M.toyCutOutput_edgeForm, M.toyCutRaw_edgeForm,
    M.toyCutOutputFixed_edge_decode]
  change (if M.ToyCutCrosses A (M.toyFreeEdgeEquiv Aᶜ edge).1
    then .nonemptyEnd (if false then .free else .fixed)
    else M.edgeForm (M.toyFreeEdgeEquiv Aᶜ edge).1) =
    (if M.SegmentIntact Aᶜ (M.toyFreeEdgeEquiv Aᶜ edge).1
    then (M.toyFreePiece Aᶜ).edgeForm edge else .nonemptyEnd .fixed)
  rw [M.toyFreePiece_edgeForm]
  by_cases hi : M.SegmentIntact Aᶜ (M.toyFreeEdgeEquiv Aᶜ edge).1
  · simp [hi, hcross]
  · simp [hi, hcross]

/-- All primitive atom, port, edge and form readers agree on the actual maps.
No particle-line or link correspondence is imposed on the raw prototype. -/
theorem toyCutOutputFixed_preserves (hC : M.IsCMolecule) :
    let R := M.toyRefinementPiece Aᶜ Aᶜ
    let F := (M.toyCutOutputData A layers links hcut false).incidence
    let atoms := M.toyCutOutputFixedAtomEquiv A layers links hcut
    let ports := M.toyCutOutputFixedPortEquiv A layers links hcut
    let edges := M.toyCutOutputFixedEdgeEmbedding A layers links hcut
    (∀ a, F.atomKind (atoms a) = R.atomKind a) ∧
    (∀ p, F.portAtom (ports p) = atoms (R.portAtom p)) ∧
    (∀ p, F.portSide (ports p) = R.portSide p) ∧
    (∀ p, F.portEdge (ports p) = edges (R.portEdge p)) ∧
    (∀ e, F.edgeForm (edges e) = R.edgeForm e) := by
  refine ⟨?_, fixedPort_atom M A layers links hcut, ?_,
    fixedPort_edge M A layers links hcut, fixedEdge_form M A layers links hcut hC⟩
  · intro a
    rw [M.toyCutOutput_atomKind, M.toyCutOutputFixed_atom_decode]
    rfl
  · intro p
    rw [(M.toyCutOutput_port_incidence A layers links hcut false _).2.1,
      M.toyCutOutputFixed_port_decode]
    rfl

end

end Boltzmann.Molecule.RawIncidence
