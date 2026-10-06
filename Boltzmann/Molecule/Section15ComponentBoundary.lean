module

public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters
public import Boltzmann.Molecule.Section15BoundaryLines

/-!
# Original bottom-boundary identities under complete component restriction

Source: Proposition 15.2 and the component selection in (5.96).
These are the actual retained source atoms and edges of an existing
component restriction. The exact bottom boundary, including parallel
edge identities, maps bijectively to the original ambient boundary.
No subsystem trajectory, physical realization or collision bound is
assumed or constructed by these incidence lemmas.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionRealization
noncomputable section
open Classical
variable {source target : MoleculeData}
  {components : Finset source.incidence.MoleculeComponent}
  (R : ComponentRestrictionRealization source target components)

/-- Decode actual target atoms into their unchanged original identities. -/
def section15ComponentAtomEmbedding : target.incidence.Atom ↪ source.incidence.Atom where
  toFun a := (R.atomEquiv.symm a).1
  inj' _ _ same := R.atomEquiv.symm.injective (Subtype.ext same)

/-- Decode actual target edges, without identifying parallel edges. -/
def section15ComponentEdgeEmbedding : target.incidence.Edge ↪ source.incidence.Edge where
  toFun e := (R.edgeEquiv.symm e).1
  inj' _ _ same := R.edgeEquiv.symm.injective (Subtype.ext same)

def section15ComponentSourceAtoms (A : Finset target.incidence.Atom) :
    Finset source.incidence.Atom := A.map R.section15ComponentAtomEmbedding

theorem section15ComponentSourceAtoms_card (A : Finset target.incidence.Atom) :
    (R.section15ComponentSourceAtoms A).card = A.card := Finset.card_map _

theorem section15ComponentSourceAtoms_mem (A : Finset target.incidence.Atom)
    (a : target.incidence.Atom) :
    R.section15ComponentAtomEmbedding a ∈ R.section15ComponentSourceAtoms A ↔ a ∈ A := by
  exact Finset.mem_map' R.section15ComponentAtomEmbedding

theorem section15Component_incidence (a : target.incidence.Atom)
    (side : Side) (e : target.incidence.Edge) :
    target.incidence.EdgeAtAtomOnSide a side e ↔
      source.incidence.EdgeAtAtomOnSide (R.section15ComponentAtomEmbedding a) side
        (R.section15ComponentEdgeEmbedding e) := by
  simpa only [Equiv.apply_symm_apply, section15ComponentAtomEmbedding,
    section15ComponentEdgeEmbedding, Function.Embedding.coeFn_mk] using
    R.edgeAtAtomOnSide_iff (R.atomEquiv.symm a) side (R.edgeEquiv.symm e)

theorem section15Component_parentVia (e : target.incidence.Edge)
    (a b : target.incidence.Atom) :
    target.incidence.ParentVia e a b ↔
      source.incidence.ParentVia (R.section15ComponentEdgeEmbedding e)
        (R.section15ComponentAtomEmbedding a) (R.section15ComponentAtomEmbedding b) := by
  simpa only [Equiv.apply_symm_apply, section15ComponentAtomEmbedding,
    section15ComponentEdgeEmbedding, Function.Embedding.coeFn_mk] using
    R.parentVia_iff (R.edgeEquiv.symm e) (R.atomEquiv.symm a) (R.atomEquiv.symm b)

theorem section15Component_bottomBoundary_mem (A : Finset target.incidence.Atom)
    (e : target.incidence.Edge) :
    R.section15ComponentEdgeEmbedding e ∈
        source.incidence.section15BottomBoundary (R.section15ComponentSourceAtoms A) ↔
      e ∈ target.incidence.section15BottomBoundary A := by
  rw [source.incidence.mem_section15BottomBoundary, target.incidence.mem_section15BottomBoundary]
  have incidents :
      (∃ a ∈ R.section15ComponentSourceAtoms A,
        source.incidence.EdgeAtAtomOnSide a .bottom (R.section15ComponentEdgeEmbedding e)) ↔
      ∃ a ∈ A, target.incidence.EdgeAtAtomOnSide a .bottom e := by
    constructor
    · rintro ⟨_, member, incidence⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp member
      exact ⟨a, ha, (R.section15Component_incidence a .bottom e).mpr incidence⟩
    · rintro ⟨a, member, incidence⟩
      exact ⟨_, (R.section15ComponentSourceAtoms_mem A a).mpr member,
        (R.section15Component_incidence a .bottom e).mp incidence⟩
  have internal :
      (∃ a ∈ R.section15ComponentSourceAtoms A, ∃ b ∈ R.section15ComponentSourceAtoms A,
        source.incidence.ParentVia (R.section15ComponentEdgeEmbedding e) a b) ↔
      ∃ a ∈ A, ∃ b ∈ A, target.incidence.ParentVia e a b := by
    constructor
    · rintro ⟨_, first, _, second, via⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp first
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp second
      exact ⟨a, ha, b, hb, (R.section15Component_parentVia e a b).mpr via⟩
    · rintro ⟨a, first, b, second, via⟩
      exact ⟨_, (R.section15ComponentSourceAtoms_mem A a).mpr first,
        _, (R.section15ComponentSourceAtoms_mem A b).mpr second,
        (R.section15Component_parentVia e a b).mp via⟩
  exact and_congr incidents (not_congr internal)

/-- Exact original boundary equality, not just an inequality of sizes. -/
theorem section15Component_bottomBoundary_map (A : Finset target.incidence.Atom) :
    (target.incidence.section15BottomBoundary A).map R.section15ComponentEdgeEmbedding =
      source.incidence.section15BottomBoundary (R.section15ComponentSourceAtoms A) := by
  ext e
  constructor
  · intro member
    obtain ⟨edge, he, rfl⟩ := Finset.mem_map.mp member
    exact (R.section15Component_bottomBoundary_mem A edge).mpr he
  · intro member
    obtain ⟨⟨_, atomMember, incident⟩, _⟩ :=
      (source.incidence.mem_section15BottomBoundary _ e).mp member
    obtain ⟨atom, _, rfl⟩ := Finset.mem_map.mp atomMember
    have retained := R.edge_mem_of_atom_mem (R.atomEquiv.symm atom).2 incident
    let edge := R.edgeEquiv ⟨e, retained⟩
    have identity : R.section15ComponentEdgeEmbedding edge = e := by
      simp only [section15ComponentEdgeEmbedding, edge, Equiv.symm_apply_apply,
        Function.Embedding.coeFn_mk]
    refine Finset.mem_map.mpr ⟨edge, ?_, identity⟩
    apply (R.section15Component_bottomBoundary_mem A edge).mp
    rwa [identity]

theorem section15Component_bottomBoundary_card (A : Finset target.incidence.Atom) :
    (source.incidence.section15BottomBoundary (R.section15ComponentSourceAtoms A)).card =
      (target.incidence.section15BottomBoundary A).card := by
  rw [← R.section15Component_bottomBoundary_map A, Finset.card_map]

end
end Boltzmann.Molecule.ComponentRestrictionRealization
