module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeVTransport
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeConvexRegions

/-!
# Definition 12.14's V has the exact literal reader on a convex free band

Native lower-component connectivity reflects to original connectivity,
and the same native joining bond embeds into the original bond carrier.
Together with the original-to-native construction this identifies V on
both sides of the actual free cut. In particular both membership tests
needed for transporting the bottom segment zone refer to the same V.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- On a parent-convex actual free selection, native V membership is
exactly original V membership under the literal atom decoder. -/
theorem q1215_actual_free_convex_definition1214V_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A D W : Finset data.incidence.Atom) (lowerInside : D ⊆ A) (targetInside : W ⊆ A)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let native := (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation
    let lower := Finset.univ.filter (fun a => (atoms a).val ∈ D)
    let target := Finset.univ.filter (fun a => (atoms a).val ∈ W)
    ∀ a : free.incidence.Atom,
      a ∈ free.incidence.definition1214V native lower target ↔
        (atoms a).val ∈ data.incidence.definition1214V hbond D W := by
  intro free atoms native lower target a
  constructor
  · intro member
    let M := data.incidence
    obtain ⟨aLower, bond, joined⟩ := (free.incidence.ud_mem_definition1214V native lower target a).mp member
    have aD : (atoms a).val ∈ D := (Finset.mem_filter.mp aLower).2
    have componentReflect (b : free.incidence.Atom)
        (inComponent : b ∈ free.incidence.componentOfAtomIn lower ⟨a, aLower⟩) :
        (atoms b).val ∈ M.componentOfAtomIn D ⟨(atoms a).val, aD⟩ := by
      obtain ⟨bLower, connected⟩ :=
        (free.incidence.mem_componentOfAtomIn lower ⟨a, aLower⟩ b).mp inComponent
      have original := (q1215_actual_free_convex_region_component_iff data wf A D lowerInside convex
        ⟨b, bLower⟩ ⟨a, aLower⟩).mp connected
      exact (M.mem_componentOfAtomIn D ⟨(atoms a).val, aD⟩ (atoms b).val).mpr
        ⟨(Finset.mem_filter.mp bLower).2, original⟩
    obtain ⟨bonds, parents, children, _⟩ := q1215_actual_free_convex_bond_embedding data wf hbond A convex
    apply (M.ud_mem_definition1214V hbond D W (atoms a).val).mpr
    refine ⟨aD, bonds bond, ?_⟩
    apply (M.ud_mem_udBondsBetween hbond _ W (bonds bond)).mpr
    rcases (free.incidence.ud_mem_udBondsBetween native _ target bond).mp joined with
      ⟨parent, child⟩ | ⟨parent, child⟩
    · exact Or.inl ⟨parents bond ▸ componentReflect (native.parentAtom bond) parent,
        children bond ▸ (Finset.mem_filter.mp child).2⟩
    · exact Or.inr ⟨parents bond ▸ (Finset.mem_filter.mp parent).2,
        children bond ▸ componentReflect (native.childAtom bond) child⟩
  · exact q1215_actual_free_definition1214V_forward data wf hbond A D W lowerInside targetInside a

end Boltzmann.Molecule.RawIncidence
