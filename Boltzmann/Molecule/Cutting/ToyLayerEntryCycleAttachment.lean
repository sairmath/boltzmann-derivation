module

public import Boltzmann.Molecule.Cutting.ToyLayerEntryCycleOutside
public import Boltzmann.Molecule.Cutting.ToyLayerForest
public import Boltzmann.Molecule.Connections

/-!
# Repeated lower attachment forced by a cycle

If all middle vertices of a cyclic ambient component lie in one actual
middle component, then two distinct middle-to-lower bonds reach the same
lower component. Otherwise the existing forest-gluing theorem would make
the entire relevant carrier a forest. All restrictions use original atom
and bond identities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

variable {M : RawIncidence}

/-- A cyclic component contained in one middle component together with the
lower forest forces two actual attachment bonds with lower endpoints
connected entirely within the lower carrier. -/
theorem toy_cycle_component_repeated_attachment
    (orientation : M.BondOrientationWellFormed) (A middle D : Finset M.Atom)
    (hdis : Disjoint middle D)
    (hmiddle : (M.inducedBondMultigraph orientation middle).IsForest)
    (hD : (M.inducedBondMultigraph orientation D).IsForest)
    (hdirection : ∀ parent ∈ D, ∀ child ∈ middle, ¬ M.Parent parent child)
    (anchor : M.AtomIn middle)
    (component : (M.inducedBondMultigraph orientation A).Component)
    (hcycle : 0 < ((M.inducedBondMultigraph orientation A).componentSubgraph component).circuitRank)
    (hcontained : ∀ a : M.AtomIn A,
      (M.inducedBondMultigraph orientation A).componentOf a = component →
        a.1 ∈ M.connectedComponentAtomsAt middle anchor ∪ D) :
    ∃ first second : M.BondEdge, first ≠ second ∧
      orientation.parentAtom first ∈ M.connectedComponentAtomsAt middle anchor ∧
      orientation.parentAtom second ∈ M.connectedComponentAtomsAt middle anchor ∧
      ∃ hfirstD : orientation.childAtom first ∈ D,
        ∃ hsecondD : orientation.childAtom second ∈ D,
          M.SameBondComponentWithin D
            ⟨orientation.childAtom first, hfirstD⟩ ⟨orientation.childAtom second, hsecondD⟩ := by
  classical
  let R := M.connectedComponentAtomsAt middle anchor
  have hR : R ⊆ middle := M.connectedComponentAtomsAt_subset middle anchor
  have hRforest := M.toy_inducedBondMultigraph_forest_of_subset orientation hR hmiddle
  have hRD : Disjoint R D := hdis.mono_left hR
  by_contra hno
  push Not at hno
  have hforest : (M.inducedBondMultigraph orientation (R ∪ D)).IsForest := by
    apply M.toy_forest_union_of_unique_middle_attachment orientation R D hRD hRforest hD
    · intro bond hnotR hnotD
      have hend := (M.mem_bondsWithin orientation (R ∪ D) bond.1).mp bond.2
      rcases Finset.mem_union.mp hend.1 with hp | hp <;>
        rcases Finset.mem_union.mp hend.2 with hc | hc
      · exact False.elim (hnotR ((M.mem_bondsWithin orientation R bond.1).mpr ⟨hp, hc⟩))
      · exact ⟨hp, hc⟩
      · exact False.elim (hdirection _ hp _ (hR hc) ⟨bond.1.1, orientation.parentVia_endpoints bond.1⟩)
      · exact False.elim (hnotD ((M.mem_bondsWithin orientation D bond.1).mpr ⟨hp, hc⟩))
    · intro first second hp hs hfD hsD hsame
      by_contra hne
      exact hno first.1 second.1 (fun heq => hne (Subtype.ext heq)) hp hs hfD hsD hsame
  have hcomponent := M.toy_component_forest_of_atoms_in_forest orientation A (R ∪ D)
    hforest component hcontained
  have hzero := (((M.inducedBondMultigraph orientation A).componentSubgraph component).circuitRank_eq_zero_iff_isForest).mpr hcomponent
  omega

end
end Boltzmann.Molecule.RawIncidence
