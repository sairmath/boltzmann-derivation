module

public import Boltzmann.Molecule.Cutting.ToyLayerEntryCycleRoutes
public import Boltzmann.Molecule.Cutting.ToyLayerEntryCycleOutside
public import Boltzmann.Molecule.Cutting.ToyLayerEntryCycleAttachment

/-!
# Entry routes from a cycle in the actual connection component

A component with positive circuit rank cannot be contained in the lower
forest. Its actual middle atoms give a destination for a path avoiding a
direct top-to-lower entry. The only upper-incidence assumption is stated
explicitly on the original crossing-line identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

noncomputable section
attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}

/-- If a counted line has no middle atom, its actual upper atom gives a
direct top-to-lower entry. A cycle in its connection component must meet the
middle, since the lower induced multigraph is a forest. The component path
to that atom avoids the entry, which is absent from the half-open slab. -/
theorem toy_entry_route_of_cycle_no_middle (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower upper : AtomLayer data.bounds) (horder : lower.1 < upper.1)
    (hDforest : (M.inducedBondMultigraph orientation (data.atomsAt lower)).IsForest)
    (line : M.Line)
    (hnoMiddle : ∀ atom ∈ data.toyMiddleAtoms lower upper, ¬ M.AtomOnLine atom line)
    (component : (M.inducedBondMultigraph orientation (data.toyConnectionAtoms lower upper)).Component)
    (hmeets : data.LineMeetsToyComponent orientation (data.toyConnectionAtoms lower upper) component line)
    (hcycle : 0 < ((M.inducedBondMultigraph orientation (data.toyConnectionAtoms lower upper)).componentSubgraph component).circuitRank)
    (upperAtom : M.AtomIn (data.toyUpperAtoms lower upper)) (hupperAtom : M.AtomOnLine upperAtom.1 line) :
    ∃ entry : M.BondEdge,
      entry ∈ M.toyCrossBonds orientation (data.toyUpperAtoms lower upper) (data.atomsAt lower) ∧
      data.ToyEntryFromCrossing orientation lower upper line entry ∧
      ∃ hentryD : orientation.childAtom entry ∈ data.atomsAt lower,
        ∃ last : M.AtomIn (data.toyUpperAtoms lower upper),
          Relation.ReflTransGen
            (fun a b : M.AtomIn (data.toyUpperAtoms lower upper ∪ data.atomsAt lower) =>
              ∃ bond : M.BondIn orientation (data.toyUpperAtoms lower upper ∪ data.atomsAt lower),
                bond.1 ≠ entry ∧ M.BondConnectsWithin orientation
                  (data.toyUpperAtoms lower upper ∪ data.atomsAt lower) bond a b)
            ⟨orientation.childAtom entry, Finset.mem_union_right _ hentryD⟩
            ⟨last.1, Finset.mem_union_left _ last.2⟩ := by
  let middle := data.toyMiddleAtoms lower upper
  let D := data.atomsAt lower
  let U := data.toyUpperAtoms lower upper
  let A := data.toyConnectionAtoms lower upper
  let W := U ∪ D
  have hmiddleU : middle ⊆ U := by
    intro atom hatom
    have h := (data.mem_toyMiddleAtoms _ _ _).mp hatom
    exact (data.mem_toyUpperAtoms _ _ _).mpr ⟨h.1, h.2.le⟩
  have hAeq : A = middle ∪ D := data.toyConnectionAtoms_eq_middle_union_lower lower upper horder
  have hAW : A ⊆ W := by
    rw [hAeq]
    exact Finset.union_subset_union hmiddleU (fun _ h => h)
  have hDA : D ⊆ A := by rw [hAeq]; exact Finset.subset_union_right
  obtain ⟨anchor, hanchorComponent, hanchorLine⟩ := hmeets
  have hanchorD : anchor.1 ∈ D := by
    rcases Finset.mem_union.mp (hAeq.subset anchor.2) with hm | hd
    · exact False.elim (hnoMiddle _ hm hanchorLine)
    · exact hd
  obtain ⟨entry, howner, hpLayer, hcLayer⟩ :=
    data.toy_direct_top_lower_bond_of_no_middle_atoms hdata hpath orientation lower upper horder line
      hnoMiddle ⟨anchor.1, hanchorD⟩ hanchorLine upperAtom hupperAtom
  have hpU : orientation.parentAtom entry ∈ U :=
    (data.mem_toyUpperAtoms _ _ _).mpr (by rw [hpLayer]; exact ⟨horder, le_rfl⟩)
  have hcD : orientation.childAtom entry ∈ D := (data.mem_atomsAt _ _).mpr hcLayer
  have hentryNotA : entry ∉ M.bondsWithin orientation A := by
    intro hmem
    have hlt := ((data.mem_toyConnectionAtoms _ _ _).mp ((M.mem_bondsWithin _ _ _).mp hmem).1).2
    rw [hpLayer] at hlt
    exact (lt_irrefl _) hlt
  obtain ⟨finish, hfinishComponent, hfinishNotD⟩ :=
    M.toy_component_cycle_has_atom_outside orientation A D hDforest component hcycle
  have hfinishMiddle : finish.1 ∈ middle :=
    (Finset.mem_union.mp (hAeq.subset finish.2)).resolve_right hfinishNotD
  have hchildLine : M.AtomOnLine (orientation.childAtom entry) line :=
    howner ▸ (M.parentVia_atomsOnLine (orientation.parentVia_endpoints entry)).2
  have hchildAnchor := data.toyConnection_sameLine_connected hdata hpath lower upper line
    ⟨orientation.childAtom entry, hDA hcD⟩ anchor hchildLine hanchorLine
  have hanchorFinish : M.SameBondComponentWithin A anchor finish :=
    (M.inducedBondMultigraph_sameComponent_iff orientation A _ _).mp
      (((M.inducedBondMultigraph orientation A).componentOf_eq_iff _ _).mp
        (hanchorComponent.trans hfinishComponent.symm))
  have hwalkA := M.toy_avoiding_walk_of_noninternal orientation A entry hentryNotA
    (Relation.EqvGen.trans _ _ _ hchildAnchor hanchorFinish)
  exact ⟨entry, (M.mem_toyCrossBonds _ _ _ _).mpr ⟨hpU, hcD⟩,
    Or.inl howner.symm, hcD, ⟨finish.1, hmiddleU hfinishMiddle⟩,
    M.toy_avoiding_walk_mono orientation hAW entry hwalkA⟩

/-- A cycle in the original crossing's connection component produces an
actual entry and an edge-avoiding continuation. If that component contains
only one middle component, the existing forest-gluing theorem forces two
distinct lower attachments; otherwise an actual path reaches a different
middle component. The middle and lower forest inputs are structural facts,
not certificates for the desired entry or count. -/
theorem toy_entry_route_of_cyclic_component (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower upper : AtomLayer data.bounds) (horder : lower.1 < upper.1)
    (hMforest : (M.inducedBondMultigraph orientation (data.toyMiddleAtoms lower upper)).IsForest)
    (hDforest : (M.inducedBondMultigraph orientation (data.atomsAt lower)).IsForest)
    (line : M.Line)
    (component : (M.inducedBondMultigraph orientation (data.toyConnectionAtoms lower upper)).Component)
    (hmeets : data.LineMeetsToyComponent orientation (data.toyConnectionAtoms lower upper) component line)
    (hcycle : 0 < ((M.inducedBondMultigraph orientation (data.toyConnectionAtoms lower upper)).componentSubgraph component).circuitRank)
    (upperAtom : M.AtomIn (data.toyUpperAtoms lower upper)) (hupperAtom : M.AtomOnLine upperAtom.1 line) :
    ∃ entry : M.BondEdge,
      entry ∈ M.toyCrossBonds orientation (data.toyUpperAtoms lower upper) (data.atomsAt lower) ∧
      data.ToyEntryFromCrossing orientation lower upper line entry ∧
      ∃ hentryD : orientation.childAtom entry ∈ data.atomsAt lower,
        ∃ last : M.AtomIn (data.toyUpperAtoms lower upper),
          Relation.ReflTransGen
            (fun a b : M.AtomIn (data.toyUpperAtoms lower upper ∪ data.atomsAt lower) =>
              ∃ bond : M.BondIn orientation (data.toyUpperAtoms lower upper ∪ data.atomsAt lower),
                bond.1 ≠ entry ∧ M.BondConnectsWithin orientation
                  (data.toyUpperAtoms lower upper ∪ data.atomsAt lower) bond a b)
            ⟨orientation.childAtom entry, Finset.mem_union_right _ hentryD⟩
            ⟨last.1, Finset.mem_union_left _ last.2⟩ := by
  let middle := data.toyMiddleAtoms lower upper
  let D := data.atomsAt lower
  let U := data.toyUpperAtoms lower upper
  let A := data.toyConnectionAtoms lower upper
  have hmiddleU : middle ⊆ U := by
    intro atom hatom
    have h := (data.mem_toyMiddleAtoms _ _ _).mp hatom
    exact (data.mem_toyUpperAtoms _ _ _).mpr ⟨h.1, h.2.le⟩
  have hAeq : A = middle ∪ D := data.toyConnectionAtoms_eq_middle_union_lower lower upper horder
  have hmiddleA : middle ⊆ A := by rw [hAeq]; exact Finset.subset_union_left
  by_cases hmiddleLine : ∃ anchor : M.AtomIn middle, M.AtomOnLine anchor.1 line
  · obtain ⟨anchor, hanchorLine⟩ := hmiddleLine
    obtain ⟨original, horiginalComponent, horiginalLine⟩ := hmeets
    have hanchorOriginal := data.toyConnection_sameLine_connected hdata hpath lower upper line
      ⟨anchor.1, hmiddleA anchor.2⟩ original hanchorLine horiginalLine
    have hanchorComponent : (M.inducedBondMultigraph orientation A).componentOf
        ⟨anchor.1, hmiddleA anchor.2⟩ = component :=
      (((M.inducedBondMultigraph orientation A).componentOf_eq_iff _ _).mpr
        ((M.inducedBondMultigraph_sameComponent_iff orientation A _ _).mpr hanchorOriginal)).trans horiginalComponent
    let R := M.connectedComponentAtomsAt middle anchor
    by_cases houtside : ∃ finish : M.AtomIn A,
        (M.inducedBondMultigraph orientation A).componentOf finish = component ∧ finish.1 ∉ R ∪ D
    · obtain ⟨finish, hfinishComponent, hfinishOutside⟩ := houtside
      have hfinishNotD : finish.1 ∉ D := fun hmem => hfinishOutside (Finset.mem_union_right R hmem)
      have hfinishMiddle : finish.1 ∈ middle :=
        (Finset.mem_union.mp (hAeq.subset finish.2)).resolve_right hfinishNotD
      have hconnected : M.SameBondComponentWithin A ⟨anchor.1, hmiddleA anchor.2⟩ finish :=
        (M.inducedBondMultigraph_sameComponent_iff orientation A _ _).mp
          (((M.inducedBondMultigraph orientation A).componentOf_eq_iff _ _).mp
            (hanchorComponent.trans hfinishComponent.symm))
      apply data.toy_entry_route_of_different_middle_components hdata orientation lower upper horder line
        anchor ⟨finish.1, hfinishMiddle⟩ hanchorLine hconnected
      intro hsame
      exact hfinishOutside (Finset.mem_union_left D
        ((M.mem_connectedComponentAtomsAt middle anchor finish.1).mpr ⟨hfinishMiddle, hsame⟩))
    · have hcontained : ∀ atom : M.AtomIn A,
          (M.inducedBondMultigraph orientation A).componentOf atom = component → atom.1 ∈ R ∪ D := by
        intro atom hcomponent
        by_contra hnot
        exact houtside ⟨atom, hcomponent, hnot⟩
      obtain ⟨entry, exit, hne, hpR, hqR, hcD, hdD, hsameD⟩ :=
        M.toy_cycle_component_repeated_attachment orientation A middle D
          ((data.toyUpperAtoms_disjoint_lower lower upper).mono_left hmiddleU)
          hMforest hDforest
          (fun parent hp child hc => data.toyLower_not_parent_upper hdata.parentLayersMonotone lower upper hp (hmiddleU hc))
          anchor component hcycle hcontained
      obtain ⟨hpM, hpSame⟩ := (M.mem_connectedComponentAtomsAt middle anchor _).mp hpR
      obtain ⟨hqM, _⟩ := (M.mem_connectedComponentAtomsAt middle anchor _).mp hqR
      have horigin : data.ToyEntryFromCrossing orientation lower upper line entry :=
        Or.inr ⟨hpM, anchor, ((M.inducedBondMultigraph orientation middle).componentOf_eq_iff _ _).mpr
          ((M.inducedBondMultigraph_sameComponent_iff orientation middle _ _).mpr hpSame), hanchorLine⟩
      obtain ⟨last, hwalk⟩ := data.toy_avoiding_continuation_of_paired_cross_bonds orientation lower upper
        entry exit hne.symm (hmiddleU hpM) (hmiddleU hqM) hcD hdD hsameD
      exact ⟨entry, (M.mem_toyCrossBonds _ _ _ _).mpr ⟨hmiddleU hpM, hcD⟩,
        horigin, hcD, last, hwalk⟩
  · exact data.toy_entry_route_of_cycle_no_middle hdata hpath orientation lower upper horder hDforest line
      (fun atom hatom hline => hmiddleLine ⟨⟨atom, hatom⟩, hline⟩)
      component hmeets hcycle upperAtom hupperAtom

end
end Boltzmann.Molecule.LayerData
