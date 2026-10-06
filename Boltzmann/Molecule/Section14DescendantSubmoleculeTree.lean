module

public import Boltzmann.Molecule.Section14DescendantSubmolecule

/-!
# Proposition 14.4: the actual descendant branch remains a tree

The branch's primitive incidences reflect to the original edges and atoms.
This gives an injective bond-graph map and retains both multigraph clauses:
no loops and no parallel bonds. Original zero recollision number therefore
produces zero recollision number for the actual standalone child, and its
particle count is its original descendant count plus one.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantSubmolecule
open Classical
noncomputable section
attribute [local instance 2000] Fintype.ofFinite

variable (source : MoleculeData) (hWF : source.WellFormed) (child : source.incidence.Atom)

/-- Every local branch incidence is exactly its retained original incidence. -/
theorem edgeAt_iff
    (atom : RetainedSubmoleculeAtom source (source.incidence.descendantsOf child))
    (side : Side) (edge : RetainedSubmoleculeEdge source (source.incidence.descendantsOf child)) :
    (molecule source hWF child).incidence.EdgeAtAtomOnSide
      (atomEquiv source hWF child atom) side (edgeEquiv source hWF child edge) ↔
        source.incidence.EdgeAtAtomOnSide atom.1 side edge.1 := by
  rw [RawIncidence.edgeAtAtomOnSide_iff, RawIncidence.edgeAtAtomOnSide_iff]
  constructor
  · rintro ⟨port, atAtom, atSide, atEdge⟩
    obtain ⟨original, rfl⟩ := (portEquiv source hWF child).surjective port
    have readers := port_readers source hWF child original
    have atomEqual := (atomEquiv source hWF child).injective (readers.1.symm.trans atAtom)
    have edgeEqual := (edgeEquiv source hWF child).injective (readers.2.1.symm.trans atEdge)
    exact ⟨original.1, congrArg Subtype.val atomEqual, readers.2.2.symm.trans atSide,
      congrArg Subtype.val edgeEqual⟩
  · rintro ⟨port, atAtom, atSide, atEdge⟩
    let retained : RetainedSubmoleculePort source (source.incidence.descendantsOf child) :=
      ⟨port, atAtom ▸ atom.2⟩
    have readers := port_readers source hWF child retained
    have atomEqual : retained.atom = atom := Subtype.ext atAtom
    have edgeEqual : retained.edge = edge := Subtype.ext atEdge
    refine ⟨portEquiv source hWF child retained, ?_, readers.2.2.trans atSide, ?_⟩
    · exact readers.1.trans (congrArg (atomEquiv source hWF child) atomEqual)
    · exact readers.2.1.trans (congrArg (edgeEquiv source hWF child) edgeEqual)

/-- Every actual branch parent bond is the same original oriented bond. -/
theorem parentVia_reflect
    (edge : (molecule source hWF child).incidence.Edge)
    (parent descendant : (molecule source hWF child).incidence.Atom)
    (via : (molecule source hWF child).incidence.ParentVia edge parent descendant) :
    source.incidence.ParentVia ((edgeEquiv source hWF child).symm edge).1
      ((atomEquiv source hWF child).symm parent).1
      ((atomEquiv source hWF child).symm descendant).1 := by
  obtain ⟨originalEdge, rfl⟩ := (edgeEquiv source hWF child).surjective edge
  obtain ⟨originalParent, rfl⟩ := (atomEquiv source hWF child).surjective parent
  obtain ⟨originalChild, rfl⟩ := (atomEquiv source hWF child).surjective descendant
  simp only [Equiv.symm_apply_apply]
  have spec := edgeForm source hWF child originalEdge
  have originalBond : source.incidence.edgeForm originalEdge.1 = .bond := by
    have ofSpec : ∀ form, AtomSubmoleculeInducedEdgeForm source
        (source.incidence.descendantsOf child) originalEdge.1 form →
        form = .bond → source.incidence.edgeForm originalEdge.1 = .bond := by
      intro form relation equal
      cases relation with
      | internalBond internal => exact internal.1
      | crossingBond _ => cases equal
      | inheritedEnd notBond _ => exact False.elim (notBond equal)
    exact ofSpec _ spec via.1
  exact ⟨originalBond, (edgeAt_iff source hWF child originalParent .bottom originalEdge).mp via.2.1,
    (edgeAt_iff source hWF child originalChild .top originalEdge).mp via.2.2⟩

/-- All three original forest clauses pass to the ACTUAL standalone branch. -/
theorem forest (originalForest : source.incidence.NoBondCycle) :
    (molecule source hWF child).incidence.NoBondCycle := by
  let N := (molecule source hWF child).incidence
  let decodeAtom := fun atom : N.Atom => ((atomEquiv source hWF child).symm atom).1
  let decodeEdge := fun edge : N.Edge => ((edgeEquiv source hWF child).symm edge).1
  have atomInjective : Function.Injective decodeAtom :=
    Subtype.val_injective.comp (atomEquiv source hWF child).symm.injective
  have edgeInjective : Function.Injective decodeEdge :=
    Subtype.val_injective.comp (edgeEquiv source hWF child).symm.injective
  have bonds (edge : N.Edge) (first second : N.Atom) (related : N.BondBetween edge first second) :
      source.incidence.BondBetween (decodeEdge edge) (decodeAtom first) (decodeAtom second) := by
    rcases related with forward | backward
    · exact Or.inl (parentVia_reflect source hWF child edge first second forward)
    · exact Or.inr (parentVia_reflect source hWF child edge second first backward)
  let graphMap : N.bondGraph →g source.incidence.bondGraph :=
    { toFun := decodeAtom
      map_rel' := by
        intro first second adjacent
        obtain ⟨different, edge, related⟩ := (N.bondGraph_adj_iff first second).mp adjacent
        exact (source.incidence.bondGraph_adj_iff _ _).mpr
          ⟨fun equal => different (atomInjective equal), decodeEdge edge, bonds edge first second related⟩ }
  refine ⟨SimpleGraph.IsAcyclic.comap graphMap atomInjective originalForest.1, ?_, ?_⟩
  · intro edge atom related
    exact originalForest.2.1 (decodeEdge edge) (decodeAtom atom) (bonds edge atom atom related)
  · intro first second parent descendant firstBond secondBond
    apply edgeInjective
    exact originalForest.2.2 (decodeEdge first) (decodeEdge second) (decodeAtom parent) (decodeAtom descendant)
      (bonds first parent descendant firstBond) (bonds second parent descendant secondBond)

private theorem ovConnected : (molecule source hWF child).incidence.IsOvConnected Finset.univ := by
  let N := (molecule source hWF child).incidence
  have rootConnected (atom : N.Atom) : N.OvConnected (root source hWF child) atom := by
    have below := (N.mem_descendantsOf (root source hWF child) atom).mp
      (show atom ∈ N.descendantsOf (root source hWF child) by
        rw [allDescendants source hWF child]; exact Finset.mem_univ _)
    exact Relation.ReflTransGen.mono (fun parent descendant step =>
      N.ovAdjacent_of_ovParent (N.ovParent_of_parent step)) _ _ below
  intro first _ second _
  exact N.ovConnected_trans (N.ovConnected_symm (rootConnected first)) (rootConnected second)

/-- Original tree geometry produces the child's zero recollision number. -/
theorem recollisionZero (originalRoot : source.incidence.Atom)
    (originalDescendants : source.incidence.descendantsOf originalRoot = Finset.univ)
    (originalRho : source.incidence.recollisionNumber hWF.bondOrientation Finset.univ = 0) :
    (molecule source hWF child).incidence.recollisionNumber
      (wellFormed source hWF child).bondOrientation Finset.univ = 0 := by
  let N := (molecule source hWF child).incidence
  have originalForest := source.incidence.section14_descendantTree_forest hWF.linePathWellFormed
    originalRoot originalDescendants originalRho
  have notCyclic := (N.mgcNoBondCycle_iff_not_isCyclic (wellFormed source hWF child).linePathWellFormed
    (wellFormed source hWF child).bondOrientation ⟨root source hWF child⟩
    (ovConnected source hWF child)).mp (forest source hWF child originalForest)
  exact le_antisymm (le_of_not_gt notCyclic)
    (N.recollisionNumber_nonneg (wellFormed source hWF child).bondOrientation Finset.univ)

/-- The branch has precisely one more particle than original descendant atoms. -/
theorem lineCount (originalRoot : source.incidence.Atom)
    (originalDescendants : source.incidence.descendantsOf originalRoot = Finset.univ)
    (originalRho : source.incidence.recollisionNumber hWF.bondOrientation Finset.univ = 0) :
    (molecule source hWF child).incidence.lineCount =
      (source.incidence.descendantsOf child).card + 1 := by
  let N := (molecule source hWF child).incidence
  have originalForest := source.incidence.section14_descendantTree_forest hWF.linePathWellFormed
    originalRoot originalDescendants originalRho
  have tree : N.IsTreeMolecule :=
    ⟨⟨root source hWF child⟩, ovConnected source hWF child, forest source hWF child originalForest⟩
  have bonds := (N.bondCount_add_one_eq_card_iff_isTree (wellFormed source hWF child).linePathWellFormed
    (ovConnected source hWF child)).mpr tree
  have empty : N.emptyEndEdges = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro edge member
    exact noEmpty source hWF child edge ((N.mem_emptyEndEdges edge).mp member)
  have particles := N.card_bondEdges_add_card_line (wellFormed source hWF child).linePathWellFormed
    (wellFormed source hWF child).atomsHaveTwoTopPorts (wellFormed source hWF child).atomsHaveTwoBottomPorts
  have bondCount : N.bondEdges.card = N.stateBondCount Finset.univ := by
    exact N.bondCount_univ_eq_card_bondEdges.symm
  rw [Finset.card_univ, Identity.card] at bonds
  rw [Identity.card, Identity.card, empty, Finset.card_empty, bondCount] at particles
  have count := atomCount source hWF child
  change N.atomCount = (source.incidence.descendantsOf child).card at count
  change N.lineCount = (source.incidence.descendantsOf child).card + 1
  omega

end
end Boltzmann.Molecule.Section14DescendantSubmolecule
