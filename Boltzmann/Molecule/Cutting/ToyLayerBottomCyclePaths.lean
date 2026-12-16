module

public import Boltzmann.Molecule.Cutting.ToyLayerBottomCycleGraph
public import Boltzmann.Molecule.Cutting.ToyLayerPaths
public import Boltzmann.Molecule.LayerTraversalIntervals

/-!
# Actual line bonds across a prefix boundary

The existing complete oriented traversal and layer monotonicity expose a
literal boundary bond. Edge-subgraph paths below retain each original edge
and its original particle-line owner.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

open Boltzmann.Combinatorics

noncomputable section
attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}

private theorem toy_start_layer_le (data : LayerData M)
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

private theorem toy_traversal_boundary_bond (data : LayerData M)
    (hdata : data.WellFormed) (current : AtomLayer data.bounds)
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (hstart : (data.atomLayer start).1 < current.1)
    {last : M.Atom} (hlast : last ∈ walk.atoms)
    (hlastLayer : data.atomLayer last = current) :
    ∃ bond parent child, M.ParentVia bond parent child ∧
      M.lineOfEdge bond = M.lineOfEdge incoming ∧
      data.atomLayer parent = current ∧ (data.atomLayer child).1 < current.1 := by
  induction walk with
  | @finish incoming top atom serial =>
      have heq : last = atom := by simpa using hlast
      have hlt : (data.atomLayer last).1 < current.1 := heq.symm ▸ hstart
      rw [hlastLayer] at hlt
      exact False.elim ((lt_irrefl _) hlt)
  | @step incoming bond top child parent serial via rest ih =>
      have hlastRest : last ∈ rest.atoms := by
        rcases List.mem_cons.mp hlast with heq | hrest
        · have hcontra : ¬ (data.atomLayer child).1 < current.1 := by
            rw [← heq, hlastLayer]
            exact lt_irrefl _
          exact False.elim (hcontra hstart)
        · exact hrest
      have howner : M.lineOfEdge bond = M.lineOfEdge incoming := serial.2.2.symm
      by_cases hparent : (data.atomLayer parent).1 < current.1
      · obtain ⟨edge, upper, lower, hvia, hline, hup, hlo⟩ := ih hparent hlastRest
        exact ⟨edge, upper, lower, hvia, hline.trans howner, hup, hlo⟩
      · refine ⟨bond, parent, child, via, howner, ?_, hstart⟩
        apply Subtype.ext
        have hbound := data.toy_start_layer_le hdata rest hlastRest
        rw [hlastLayer] at hbound
        omega

/-- A line meeting both the strict lower prefix and the current layer has
an actual bond from a lower atom to a current-layer atom, owned by that same
line. No occurrence without an atom is substituted for either hypothesis. -/
theorem toy_line_boundary_bond (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (current : AtomLayer data.bounds) (line : M.Line)
    (lower higher : M.Atom)
    (hlower : M.AtomOnLine lower line) (hhigher : M.AtomOnLine higher line)
    (hlowerLayer : (data.atomLayer lower).1 < current.1)
    (hhigherLayer : data.atomLayer higher = current) :
    ∃ bond : M.BondEdge, M.lineOfEdge bond.1 = line ∧
      data.atomLayer (orientation.parentAtom bond) = current ∧
      (data.atomLayer (orientation.childAtom bond)).1 < current.1 := by
  rcases hpath.formsPath line with hempty | ⟨_, _, start, walk, _, _, hwalk⟩
  · have hf := (M.mem_atomsOnLine line lower).mpr hlower
    rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line hempty.1] at hf
    exact False.elim (Finset.notMem_empty _ hf)
  · have hlowWalk : lower ∈ walk.atoms := List.mem_toFinset.mp
      (M.atomsOnLine_subset_traversal_atoms hpath line walk hwalk
        ((M.mem_atomsOnLine line lower).mpr hlower))
    have hhighWalk : higher ∈ walk.atoms := List.mem_toFinset.mp
      (M.atomsOnLine_subset_traversal_atoms hpath line walk hwalk
        ((M.mem_atomsOnLine line higher).mpr hhigher))
    obtain ⟨edge, parent, child, hvia, howner, hp, hc⟩ :=
      data.toy_traversal_boundary_bond hdata current walk
        ((data.toy_start_layer_le hdata walk hlowWalk).trans_lt hlowerLayer)
        hhighWalk hhigherLayer
    refine ⟨⟨edge, hvia.1⟩, howner.trans (hpath.lineEnds.lineOfEdge_bottomEndOf line), ?_, ?_⟩
    · exact (orientation.eq_parentAtom_of_parentVia hvia) ▸ hp
    · exact (orientation.eq_childAtom_of_parentVia hvia) ▸ hc

private theorem toy_traversal_prefix_kept_connected (data : LayerData M)
    (hdata : data.WellFormed) (orientation : M.BondOrientationWellFormed)
    (upper : AtomLayer data.bounds) (line : M.Line)
    (kept : Finset (M.BondIn orientation (data.toyConnectionAtoms data.bounds.bottom upper)))
    (hkept : ∀ bond : M.BondIn orientation (data.toyConnectionAtoms data.bounds.bottom upper),
      M.lineOfEdge bond.1.1 = line → bond ∈ kept)
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (howner : M.lineOfEdge incoming = line)
    {last : M.Atom} (hlast : last ∈ walk.atoms)
    (hstartA : start ∈ data.toyConnectionAtoms data.bounds.bottom upper)
    (hlastA : last ∈ data.toyConnectionAtoms data.bounds.bottom upper) :
    ((M.inducedBondMultigraph orientation (data.toyConnectionAtoms data.bounds.bottom upper)).edgeSubgraph kept).SameComponent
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
      · have hparentA : parent ∈ data.toyConnectionAtoms data.bounds.bottom upper := by
          apply (data.mem_toyConnectionAtoms _ _ _).mpr
          refine ⟨(data.atomLayer parent).lower_le, ?_⟩
          exact (data.toy_start_layer_le hdata rest hrest).trans_lt
            ((data.mem_toyConnectionAtoms _ _ _).mp hlastA).2
        let actual : M.BondEdge := ⟨bond, via.1⟩
        have hparent : orientation.parentAtom actual = parent :=
          (orientation.eq_parentAtom_of_parentVia via).symm
        have hchild : orientation.childAtom actual = child :=
          (orientation.eq_childAtom_of_parentVia via).symm
        let internal : M.BondIn orientation (data.toyConnectionAtoms data.bounds.bottom upper) :=
          ⟨actual, (M.mem_bondsWithin _ _ _).mpr ⟨hparent ▸ hparentA, hchild ▸ hstartA⟩⟩
        have hbondOwner : M.lineOfEdge bond = line := serial.2.2.symm.trans howner
        have hstep :
            ((M.inducedBondMultigraph orientation (data.toyConnectionAtoms data.bounds.bottom upper)).edgeSubgraph kept).Adjacent
              ⟨child, hstartA⟩ ⟨parent, hparentA⟩ := by
          refine ⟨⟨internal, hkept internal hbondOwner⟩, ?_⟩
          apply (M.inducedBondMultigraph_connects_iff orientation _ internal _ _).mpr
          exact Or.inr ⟨hparent, hchild⟩
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep)
          (ih hbondOwner hrest hparentA)

/-- Same-line connectivity in a bottom prefix uses only original bonds
owned by that line. In particular it survives deletion of a bond owned by a
different line. The complete traversal and its actual edges supply the path. -/
theorem toyConnection_sameLine_kept_connected (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (upper : AtomLayer data.bounds) (line : M.Line)
    (kept : Finset (M.BondIn orientation (data.toyConnectionAtoms data.bounds.bottom upper)))
    (hkept : ∀ bond : M.BondIn orientation (data.toyConnectionAtoms data.bounds.bottom upper),
      M.lineOfEdge bond.1.1 = line → bond ∈ kept)
    (first second : M.AtomIn (data.toyConnectionAtoms data.bounds.bottom upper))
    (hfirst : M.AtomOnLine first.1 line) (hsecond : M.AtomOnLine second.1 line) :
    ((M.inducedBondMultigraph orientation (data.toyConnectionAtoms data.bounds.bottom upper)).edgeSubgraph kept).SameComponent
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
    have hstartA : start ∈ data.toyConnectionAtoms data.bounds.bottom upper := by
      apply (data.mem_toyConnectionAtoms _ _ _).mpr
      exact ⟨(data.atomLayer start).lower_le,
        (data.toy_start_layer_le hdata walk hfirstWalk).trans_lt
          ((data.mem_toyConnectionAtoms _ _ _).mp first.2).2⟩
    have hstartFirst := data.toy_traversal_prefix_kept_connected hdata orientation upper line
      kept hkept walk (hpath.lineEnds.lineOfEdge_bottomEndOf line) hfirstWalk hstartA first.2
    have hstartSecond := data.toy_traversal_prefix_kept_connected hdata orientation upper line
      kept hkept walk (hpath.lineEnds.lineOfEdge_bottomEndOf line) hsecondWalk hstartA second.2
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hstartFirst) hstartSecond

end
end Boltzmann.Molecule.LayerData
