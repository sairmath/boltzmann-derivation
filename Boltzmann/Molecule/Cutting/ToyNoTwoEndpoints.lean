module

public import Boltzmann.Molecule.Cutting.ToyUp
public import Boltzmann.Molecule.RecollisionMultigraph

/-!
# No two ov-segments from original bond endpoint injectivity

For a C-molecule each maximal ov-segment is one original edge. If two
such segments contain two distinct atoms, their literal ports must lie on
opposite sides of the edge. Existing port uniqueness and ParentVia identify
each as a bond with that same unordered atom pair. Injectivity of the
original whole-atom multigraph endpoint map then identifies the bonds.

This is a conditional structural implication. It does not construct the
endpoint injectivity premise, prove general Proposition 10.4, or provide a
physical state. No atom, edge, segment, or graph carrier is redefined.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

private theorem parentVia_or_swap_of_segment_atoms
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {a b : M.Atom} (hab : a ≠ b) {edge : M.Edge}
    (ha : a ∈ M.segmentAtoms edge) (hb : b ∈ M.segmentAtoms edge) :
    M.ParentVia edge a b ∨ M.ParentVia edge b a := by
  obtain ⟨p, hpa, hpe⟩ := (M.mem_segmentAtoms edge a).mp ha
  obtain ⟨q, hqb, hqe⟩ := (M.mem_segmentAtoms edge b).mp hb
  have hp : M.EdgeAtAtomOnSide a (M.portSide p) edge :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨p, hpa, rfl, ((M.toy_sameMaximalOvSegment_iff hC).mp hpe).symm⟩
  have hq : M.EdgeAtAtomOnSide b (M.portSide q) edge :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨q, hqb, rfl, ((M.toy_sameMaximalOvSegment_iff hC).mp hqe).symm⟩
  cases hps : M.portSide p <;> cases hqs : M.portSide q
  · rw [hps] at hp
    rw [hqs] at hq
    exact (hab (hpath.eq_atom_of_edgeAtAtomOnSide hp hq)).elim
  · rw [hps] at hp
    rw [hqs] at hq
    exact Or.inl (M.parentVia_of_edgeAtAtomOnSide hpath hp hq)
  · rw [hps] at hp
    rw [hqs] at hq
    exact Or.inr (M.parentVia_of_edgeAtAtomOnSide hpath hq hp)
  · rw [hps] at hp
    rw [hqs] at hq
    exact (hab (hpath.eq_atom_of_edgeAtAtomOnSide hp hq)).elim

/-- Injectivity of the actual whole-atom bond multigraph's unordered
endpoint map implies the existing NoTwoOvSegments property for a C-molecule.
The two distinct atoms in that property supply the opposite-side witnesses;
no parent-acyclicity, fullness, valence, or count premise is required. -/
theorem toy_noTwoOvSegments_of_endpoints_injective
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (orientation : M.BondOrientationWellFormed)
    (hinj : Function.Injective
      (M.inducedBondMultigraph orientation Finset.univ).endpoints) :
    M.NoTwoOvSegments := by
  classical
  intro a b hab e f hae hbe haf hbf
  let a' : M.AtomIn Finset.univ := ⟨a, Finset.mem_univ a⟩
  let b' : M.AtomIn Finset.univ := ⟨b, Finset.mem_univ b⟩
  have realize {edge : M.Edge} (ha : a ∈ M.segmentAtoms edge)
      (hb : b ∈ M.segmentAtoms edge) :
      ∃ bond : M.BondIn orientation Finset.univ,
        bond.1.1 = edge ∧
          (M.inducedBondMultigraph orientation Finset.univ).endpoints bond =
            Sym2.mk a' b' := by
    rcases parentVia_or_swap_of_segment_atoms M hpath hC hab ha hb with hvia | hvia
    · let bond : M.BondEdge := ⟨edge, hvia.1⟩
      refine ⟨⟨bond, (M.mem_bondsWithin orientation Finset.univ bond).mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, rfl, ?_⟩
      apply Sym2.eq_iff.mpr
      exact Or.inl ⟨Subtype.ext (orientation.eq_parentAtom_of_parentVia hvia).symm,
        Subtype.ext (orientation.eq_childAtom_of_parentVia hvia).symm⟩
    · let bond : M.BondEdge := ⟨edge, hvia.1⟩
      refine ⟨⟨bond, (M.mem_bondsWithin orientation Finset.univ bond).mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, rfl, ?_⟩
      apply Sym2.eq_iff.mpr
      exact Or.inr ⟨Subtype.ext (orientation.eq_parentAtom_of_parentVia hvia).symm,
        Subtype.ext (orientation.eq_childAtom_of_parentVia hvia).symm⟩
  obtain ⟨eb, he, hep⟩ := realize hae hbe
  obtain ⟨fb, hf, hfp⟩ := realize haf hbf
  have hbonds : eb = fb := hinj (hep.trans hfp.symm)
  apply (M.toy_sameMaximalOvSegment_iff hC).mpr
  exact he.symm.trans ((congrArg (fun bond : M.BondIn orientation Finset.univ => bond.1.1)
    hbonds).trans hf)

end
end Boltzmann.Molecule.RawIncidence
