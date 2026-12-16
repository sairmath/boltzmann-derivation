module

public import Boltzmann.Molecule.Cutting.ToyRefinementPiece
public import Boltzmann.Molecule.Cutting.OvOrder

/-!
# Current piece forms are unchanged by remote original deletions

For an original C-molecule, the maximal ov-segment of a port is its
original edge. If the deleted set contains neither that port's atom nor
any of its original bond neighbors, it misses the entire segment. Removing
it from any existing state preserves that segment's intactness test and
therefore the existing piece-port form, including its fixed branch.

This is a pointwise state identity. It does not assemble different component
runs or identify an initial full piece with a piece after earlier adjacent
cuts. No new molecule, segment, port, or chronological execution is defined.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

private theorem segment_disjoint_of_remote (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (E : Finset M.Atom) (p : M.Port) (hpE : M.portAtom p ∉ E)
    (hremote : ∀ a ∈ E, ¬ M.BondAdjacent (M.portAtom p) a) :
    Disjoint (M.segmentAtoms (M.portEdge p)) E := by
  apply Finset.disjoint_left.mpr
  intro a ha hE
  obtain ⟨q, hqa, hqe⟩ := (M.mem_segmentAtoms (M.portEdge p) a).mp ha
  have hp : M.EdgeAtAtomOnSide (M.portAtom p) (M.portSide p) (M.portEdge p) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, rfl, rfl⟩
  have hq : M.EdgeAtAtomOnSide a (M.portSide q) (M.portEdge p) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨q, hqa, rfl, ((M.toy_sameMaximalOvSegment_iff hC).mp hqe).symm⟩
  cases hps : M.portSide p <;> cases hqs : M.portSide q
  · rw [hps] at hp
    rw [hqs] at hq
    exact hpE ((hpath.eq_atom_of_edgeAtAtomOnSide hp hq).symm ▸ hE)
  · rw [hps] at hp
    rw [hqs] at hq
    exact hremote a hE (Or.inl ⟨M.portEdge p,
      M.parentVia_of_edgeAtAtomOnSide hpath hp hq⟩)
  · rw [hps] at hp
    rw [hqs] at hq
    exact hremote a hE (Or.inr ⟨M.portEdge p,
      M.parentVia_of_edgeAtAtomOnSide hpath hq hp⟩)
  · rw [hps] at hp
    rw [hqs] at hq
    exact hpE ((hpath.eq_atom_of_edgeAtAtomOnSide hp hq).symm ▸ hE)

/-- Deleting original atoms remote from this original port's atom preserves
its piece form in every current state and next cut. The no-adjacency input
is about actual original bonds; no target form, fullness, NoTwo, forest,
terminal condition, or membership in a newly chosen execution is assumed.
The stronger identity holds even without requiring the port's atom in T. -/
theorem toy_piecePortForm_sdiff_of_remote (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (S E T : Finset M.Atom) (p : M.Port) (hpE : M.portAtom p ∉ E)
    (hremote : ∀ a ∈ E, ¬ M.BondAdjacent (M.portAtom p) a) :
    M.piecePortForm (S \ E) T p = M.piecePortForm S T p := by
  classical
  have hsep := segment_disjoint_of_remote M hpath hC E p hpE hremote
  have hintact : M.SegmentIntact (S \ E) (M.portEdge p) ↔
      M.SegmentIntact S (M.portEdge p) := by
    constructor
    · exact fun h => h.mono Finset.sdiff_subset
    · intro h a ha
      exact Finset.mem_sdiff.mpr ⟨h ha, fun hE => Finset.disjoint_left.mp hsep ha hE⟩
  simp only [piecePortForm, portForm, hintact]

end Boltzmann.Molecule.RawIncidence
