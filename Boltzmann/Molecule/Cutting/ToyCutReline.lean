module

public import Boltzmann.Molecule.Cutting.ToyFreePieceForms

/-!
# C-cut forms under an actual change of particle-line ownership

Atom and port equivalences and an edge embedding retain all local incidence
and edge forms. Particle-line carriers and owners are deliberately unrelated:
a serial line may split, and unused empty edges may be added. In the C-only
case the existing ov-segments are single edge identities, so all state-relative
cut forms and elementary shapes transport through these explicit maps.

This file does not construct a cut, a well-formed line carrier, or a legal
operation history. It supplies local transport for such constructions.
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

include hM hN hAtom hEdge in
/-- Pure-C segment membership retains the actual incident atom and edge. -/
theorem toyReline_mem_segmentAtoms (e : M.Edge) (a : M.Atom) :
    atoms a ∈ N.segmentAtoms (edges e) ↔ a ∈ M.segmentAtoms e := by
  simp only [mem_segmentAtoms, N.toy_sameMaximalOvSegment_iff hN,
    M.toy_sameMaximalOvSegment_iff hM]
  rw [ports.symm.exists_congr_left]
  simp only [Equiv.symm_symm, hAtom, hEdge, atoms.injective.eq_iff,
    edges.injective.eq_iff]

include hM hN hAtom hEdge in
/-- Intactness is tested on mapped atoms, with no particle-line bijection. -/
theorem toyReline_segmentIntact (S : Finset M.Atom) (e : M.Edge) :
    N.SegmentIntact (S.map atoms.toEmbedding) (edges e) ↔ M.SegmentIntact S e := by
  constructor
  · intro h a ha
    have := h ((toyReline_mem_segmentAtoms atoms ports edges hM hN hAtom hEdge e a).mpr ha)
    simpa using this
  · intro h a ha
    obtain ⟨a, rfl⟩ := atoms.surjective a
    have := h ((toyReline_mem_segmentAtoms atoms ports edges hM hN hAtom hEdge e a).mp ha)
    simpa using this

include hAtom hSide hEdge in
/-- Local side incidence is preserved by the actual port and edge maps. -/
theorem toyReline_edgeAtAtomOnSide (a : M.Atom) (side : Side) (e : M.Edge) :
    N.EdgeAtAtomOnSide (atoms a) side (edges e) ↔ M.EdgeAtAtomOnSide a side e := by
  simp only [edgeAtAtomOnSide_iff]
  rw [ports.symm.exists_congr_left]
  simp only [Equiv.symm_symm, hAtom, hSide, hEdge, atoms.injective.eq_iff,
    edges.injective.eq_iff]

private theorem seesAtom_c (F : RawIncidence) (hC : F.IsCMolecule)
    (p : F.Port) (a : F.Atom) :
    F.SeesAtom p a ↔
      (F.portSide p = .bottom ∧ F.EdgeAtAtomOnSide a .top (F.portEdge p)) ∨
      (F.portSide p = .top ∧ F.EdgeAtAtomOnSide a .bottom (F.portEdge p)) := by
  constructor
  · rintro (⟨hs, e, he, hc⟩ | ⟨hs, e, he, hc⟩)
    · exact Or.inl ⟨hs, F.toy_oSerialChain_eq hC hc ▸ he⟩
    · exact Or.inr ⟨hs, (F.toy_oSerialChain_eq hC hc).symm ▸ he⟩
  · rintro (⟨hs, he⟩ | ⟨hs, he⟩)
    · exact Or.inl ⟨hs, _, he, Relation.ReflTransGen.refl⟩
    · exact Or.inr ⟨hs, _, he, Relation.ReflTransGen.refl⟩

include hM hN hAtom hSide hEdge in
/-- Looking outward from a retained C-port sees the same original atom. -/
theorem toyReline_seesAtom (p : M.Port) (a : M.Atom) :
    N.SeesAtom (ports p) (atoms a) ↔ M.SeesAtom p a := by
  rw [seesAtom_c N hN, seesAtom_c M hM, hSide, hEdge]
  rw [toyReline_edgeAtAtomOnSide atoms ports edges hAtom hSide hEdge,
    toyReline_edgeAtAtomOnSide atoms ports edges hAtom hSide hEdge]

include hM hN hAtom hEdge hForm in
/-- Existing fixed-side state forms survive relining exactly. -/
theorem toyReline_portForm (S : Finset M.Atom) (p : M.Port) :
    N.portForm (S.map atoms.toEmbedding) (ports p) = M.portForm S p := by
  simp only [portForm, hEdge,
    toyReline_segmentIntact atoms ports edges hM hN hAtom hEdge, hForm,
    hN (N.portAtom (ports p)), hM (M.portAtom p), ite_true]

include hM hN hAtom hSide hEdge hForm in
/-- Existing free-side piece forms survive relining at every actual port. -/
theorem toyReline_piecePortForm (S A : Finset M.Atom) (p : M.Port) :
    N.piecePortForm (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) (ports p) =
      M.piecePortForm S A p := by
  have hex : (∃ a ∈ A.map atoms.toEmbedding,
      a ≠ N.portAtom (ports p) ∧ N.SeesAtom (ports p) a) ↔
      ∃ a ∈ A, a ≠ M.portAtom p ∧ M.SeesAtom p a := by
    rw [atoms.symm.exists_congr_left]
    simp only [Equiv.symm_symm, Finset.mem_map_equiv, Equiv.symm_apply_apply, hAtom,
      ne_eq, atoms.injective.eq_iff,
      toyReline_seesAtom atoms ports edges hM hN hAtom hSide hEdge]
  unfold piecePortForm
  rw [hEdge, toyReline_segmentIntact atoms ports edges hM hN hAtom hEdge,
    toyReline_segmentIntact atoms ports edges hM hN hAtom hEdge, hForm,
    toyReline_portForm atoms ports edges hM hN hAtom hEdge hForm, hex]

include hM hN hAtom hSide hEdge hForm in
/-- The fixed-port fiber is mapped by the given port equivalence. -/
theorem toyReline_fixedPiecePortsAt (S A : Finset M.Atom) (a : M.Atom) :
    N.fixedPiecePortsAt (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) (atoms a) =
      (M.fixedPiecePortsAt S A a).map ports.toEmbedding := by
  ext p
  obtain ⟨p, rfl⟩ := ports.surjective p
  simp only [mem_fixedPiecePortsAt, hAtom, atoms.injective.eq_iff,
    toyReline_piecePortForm atoms ports edges hM hN hAtom hSide hEdge hForm,
    Finset.mem_map_equiv, Equiv.symm_apply_apply]

include hM hN hAtom hSide hEdge hForm in
/-- Piece degree is preserved at the corresponding actual atom. -/
theorem toyReline_pieceDegree (S A : Finset M.Atom) (a : M.Atom) :
    N.pieceDegree (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) (atoms a) =
      M.pieceDegree S A a := by
  have heq : N.nonFixedPiecePortsIn (S.map atoms.toEmbedding)
      (A.map atoms.toEmbedding) (atoms a) =
      (M.nonFixedPiecePortsIn S A a).map ports.toEmbedding := by
    ext p
    obtain ⟨p, rfl⟩ := ports.surjective p
    simp only [mem_nonFixedPiecePortsIn, hAtom, atoms.injective.eq_iff,
      toyReline_piecePortForm atoms ports edges hM hN hAtom hSide hEdge hForm,
      Finset.mem_map_equiv, Equiv.symm_apply_apply]
  simp only [pieceDegree, heq, Finset.card_map]

include hM hN hAtom hEdge hForm in
/-- State degree is preserved before selecting the next cut. -/
theorem toyReline_degreeIn (S : Finset M.Atom) (a : M.Atom) :
    N.degreeIn (S.map atoms.toEmbedding) (atoms a) = M.degreeIn S a := by
  have heq : N.nonFixedPortsIn (S.map atoms.toEmbedding) (atoms a) =
      (M.nonFixedPortsIn S a).map ports.toEmbedding := by
    ext p
    obtain ⟨p, rfl⟩ := ports.surjective p
    simp only [mem_nonFixedPortsIn, hAtom, atoms.injective.eq_iff,
      toyReline_portForm atoms ports edges hM hN hAtom hEdge hForm,
      Finset.mem_map_equiv, Equiv.symm_apply_apply]
  simp only [degreeIn, heq, Finset.card_map]

end
end Boltzmann.Molecule.RawIncidence
