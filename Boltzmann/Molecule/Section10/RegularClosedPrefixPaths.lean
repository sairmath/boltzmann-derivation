module

public import Boltzmann.Molecule.Cutting.ToyLayerBottomCyclePaths
public import Boltzmann.Molecule.Section10.IntervalCarriers

/-!
# Literal closed bottom prefixes and their retained line bonds

Source: Proposition 10.4(9), printed pages 97--98. The upper layer is
included, including the physical top layer. All paths retain original
bond identities; they do not replace a repeated vertex by a cycle.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- The original atoms in the closed bottom prefix, including its top endpoint. -/
def regularClosedPrefixAtoms (data : LayerData M) (upper : AtomLayer data.bounds) :
    Finset M.Atom :=
  data.section10IntervalAtoms (Set.Iic upper.1)

@[simp] theorem mem_regularClosedPrefixAtoms (data : LayerData M)
    (upper : AtomLayer data.bounds) (atom : M.Atom) :
    atom ∈ data.regularClosedPrefixAtoms upper ↔ (data.atomLayer atom).1 ≤ upper.1 := by
  simp [regularClosedPrefixAtoms, mem_section10IntervalAtoms]

/-- Inclusion of genuine physical layers in the closed prefix. -/
theorem regularClosedPrefixAtoms_contains_layer (data : LayerData M)
    {layer upper : AtomLayer data.bounds} (ordered : layer.1 ≤ upper.1) :
    data.atomsAt layer ⊆ data.regularClosedPrefixAtoms upper := by
  intro atom member
  apply (data.mem_regularClosedPrefixAtoms _ _).mpr
  rw [(data.mem_atomsAt _ _).mp member]
  exact ordered

/-- Monotonicity on the literal atom carrier. -/
theorem regularClosedPrefixAtoms_mono (data : LayerData M)
    {lower upper : AtomLayer data.bounds} (ordered : lower.1 ≤ upper.1) :
    data.regularClosedPrefixAtoms lower ⊆ data.regularClosedPrefixAtoms upper := by
  intro atom member
  exact (data.mem_regularClosedPrefixAtoms _ _).mpr
    (((data.mem_regularClosedPrefixAtoms _ _).mp member).trans ordered)

/-- The whole molecule is the closed prefix at the regular top endpoint. -/
theorem regularClosedPrefixAtoms_top (data : LayerData M) :
    data.regularClosedPrefixAtoms data.bounds.top = M.atomFinset := by
  ext atom
  simp [regularClosedPrefixAtoms, mem_section10IntervalAtoms, LayerBounds.top]

private theorem regular_start_layer_le (data : LayerData M)
    (hdata : data.WellFormed) {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    {atom : M.Atom} (hatom : atom ∈ walk.atoms) :
    (data.atomLayer start).1 ≤ (data.atomLayer atom).1 := by
  obtain ⟨tail, htail⟩ := walk.exists_atoms_tail
  have hpairs := walk.atoms_layerPairwise data hdata.parentLayersMonotone
  rw [htail, List.pairwise_cons] at hpairs
  rw [htail, List.mem_cons] at hatom
  rcases hatom with rfl | htailAtom
  · exact le_rfl
  · exact hpairs.1 atom htailAtom

private theorem regular_traversal_prefix_kept_connected (data : LayerData M)
    (hdata : data.WellFormed) (orientation : M.BondOrientationWellFormed)
    (upper : AtomLayer data.bounds) (line : M.Line)
    (kept : Finset (M.BondIn orientation (data.regularClosedPrefixAtoms upper)))
    (hkept : ∀ bond : M.BondIn orientation (data.regularClosedPrefixAtoms upper),
      M.lineOfEdge bond.1.1 = line → bond ∈ kept)
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (howner : M.lineOfEdge incoming = line)
    {last : M.Atom} (hlast : last ∈ walk.atoms)
    (hstartA : start ∈ data.regularClosedPrefixAtoms upper)
    (hlastA : last ∈ data.regularClosedPrefixAtoms upper) :
    ((M.inducedBondMultigraph orientation (data.regularClosedPrefixAtoms upper)).edgeSubgraph kept).SameComponent
      ⟨start, hstartA⟩ ⟨last, hlastA⟩ := by
  induction walk with
  | @finish incoming top atom serial =>
      have heq : last = atom := by simpa using hlast
      subst last
      exact Relation.EqvGen.refl _
  | @step incoming bond top child parent serial via rest ih =>
      rcases List.mem_cons.mp hlast with heq | hrest
      · subst last
        exact Relation.EqvGen.refl _
      · have hparentA : parent ∈ data.regularClosedPrefixAtoms upper := by
          apply (data.mem_regularClosedPrefixAtoms _ _).mpr
          exact (data.regular_start_layer_le hdata rest hrest).trans
            ((data.mem_regularClosedPrefixAtoms _ _).mp hlastA)
        let actual : M.BondEdge := ⟨bond, via.1⟩
        have hparent : orientation.parentAtom actual = parent :=
          (orientation.eq_parentAtom_of_parentVia via).symm
        have hchild : orientation.childAtom actual = child :=
          (orientation.eq_childAtom_of_parentVia via).symm
        let internal : M.BondIn orientation (data.regularClosedPrefixAtoms upper) :=
          ⟨actual, (M.mem_bondsWithin _ _ _).mpr ⟨hparent ▸ hparentA, hchild ▸ hstartA⟩⟩
        have hbondOwner : M.lineOfEdge bond = line := serial.2.2.symm.trans howner
        have hstep :
            ((M.inducedBondMultigraph orientation (data.regularClosedPrefixAtoms upper)).edgeSubgraph kept).Adjacent
              ⟨child, hstartA⟩ ⟨parent, hparentA⟩ := by
          refine ⟨⟨internal, hkept internal hbondOwner⟩, ?_⟩
          apply (M.inducedBondMultigraph_connects_iff orientation _ internal _ _).mpr
          exact Or.inr ⟨hparent, hchild⟩
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep)
          (ih hbondOwner hrest hparentA)

/-- Same-line connectivity in a bottom prefix uses only original bonds
owned by that line. In particular it survives deletion of a bond owned by a
different line. The complete traversal and its actual edges supply the path. -/
theorem regularClosedPrefix_sameLine_kept_connected (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (upper : AtomLayer data.bounds) (line : M.Line)
    (kept : Finset (M.BondIn orientation (data.regularClosedPrefixAtoms upper)))
    (hkept : ∀ bond : M.BondIn orientation (data.regularClosedPrefixAtoms upper),
      M.lineOfEdge bond.1.1 = line → bond ∈ kept)
    (first second : M.AtomIn (data.regularClosedPrefixAtoms upper))
    (hfirst : M.AtomOnLine first.1 line) (hsecond : M.AtomOnLine second.1 line) :
    ((M.inducedBondMultigraph orientation (data.regularClosedPrefixAtoms upper)).edgeSubgraph kept).SameComponent
      first second := by
  rcases hpath.formsPath line with hempty | ⟨_, _, start, walk, _, _, hwalk⟩
  · have hf := (M.mem_atomsOnLine line first.1).mpr hfirst
    rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line hempty.1] at hf
    exact False.elim (Finset.notMem_empty _ hf)
  · have hfirstWalk : first.1 ∈ walk.atoms := List.mem_toFinset.mp
      (M.atomsOnLine_subset_traversal_atoms hpath line walk hwalk
        ((M.mem_atomsOnLine line first.1).mpr hfirst))
    have hsecondWalk : second.1 ∈ walk.atoms := List.mem_toFinset.mp
      (M.atomsOnLine_subset_traversal_atoms hpath line walk hwalk
        ((M.mem_atomsOnLine line second.1).mpr hsecond))
    have hstartA : start ∈ data.regularClosedPrefixAtoms upper := by
      apply (data.mem_regularClosedPrefixAtoms _ _).mpr
      exact (data.regular_start_layer_le hdata walk hfirstWalk).trans
          ((data.mem_regularClosedPrefixAtoms _ _).mp first.2)
    have hstartFirst := data.regular_traversal_prefix_kept_connected hdata orientation upper line
      kept hkept walk (hpath.lineEnds.lineOfEdge_bottomEndOf line) hfirstWalk hstartA first.2
    have hstartSecond := data.regular_traversal_prefix_kept_connected hdata orientation upper line
      kept hkept walk (hpath.lineEnds.lineOfEdge_bottomEndOf line) hsecondWalk hstartA second.2
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hstartFirst) hstartSecond

end
end Boltzmann.Molecule.LayerData
