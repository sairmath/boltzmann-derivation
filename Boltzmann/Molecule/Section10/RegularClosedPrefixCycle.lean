module

public import Boltzmann.Molecule.Section10.RegularClosedPrefixPaths
public import Boltzmann.Molecule.Cutting.ToyLayerBottomTransport

/-!
# Closing a cycle across two disjoint layer regions

The two source line connections provide lower and upper paths. The complete
line traversal supplies an actual boundary bond on the first line and a path
on the distinct second line. These paths avoid the first bond by either
layer separation or original line ownership, so they close a cycle in its
actual ambient component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Boltzmann.Combinatorics

noncomputable section
attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}

private theorem regular_sameBondComponent_avoids_noninternal
    (orientation : M.BondOrientationWellFormed) {S A : Finset M.Atom}
    (hsubset : S ⊆ A) (removed : M.BondIn orientation A)
    (hremoved : removed.1 ∉ M.bondsWithin orientation S)
    (first second : M.AtomIn S) (hsame : M.SameBondComponentWithin S first second) :
    ((M.inducedBondMultigraph orientation A).edgeSubgraph (Finset.univ.erase removed)).SameComponent
      ⟨first.1, hsubset first.2⟩ ⟨second.1, hsubset second.2⟩ := by
  induction hsame with
  | rel a b hadj =>
      obtain ⟨edge, hconnects⟩ :=
        (M.bondAdjacent_iff_exists_bondIn_connects orientation S a b).mp hadj
      have hendpoints := (M.mem_bondsWithin orientation S edge.1).mp edge.2
      let ambient : M.BondIn orientation A :=
        ⟨edge.1, (M.mem_bondsWithin orientation A edge.1).mpr
          ⟨hsubset hendpoints.1, hsubset hendpoints.2⟩⟩
      have hne : ambient ≠ removed := by
        intro heq
        exact hremoved ((congrArg Subtype.val heq) ▸ edge.2)
      refine Relation.EqvGen.rel _ _ ⟨⟨ambient, by simp [hne]⟩, ?_⟩
      apply (M.inducedBondMultigraph_connects_iff orientation A ambient _ _).mpr
      exact hconnects
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.LayerData

open Boltzmann.Combinatorics

noncomputable section
attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}

/-- Distinct lines connected both below a layer and within that layer close
a cycle in the actual ambient prefix component they meet. This derives the
local cycle step used in Proposition 11.24's bottom descent. -/
theorem regularClosedPrefix_cycle_of_separated_line_connections (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (current upper : AtomLayer data.bounds) (horder : current.1 ≤ upper.1)
    (first second : M.Line) (hne : first ≠ second)
    (hlow : M.LinesConnectedVia (data.toyConnectionAtoms data.bounds.bottom current) first second)
    (hhigh : M.LinesConnectedVia (data.atomsAt current) first second) :
    ∃ component : (M.inducedBondMultigraph orientation
        (data.regularClosedPrefixAtoms upper)).Component,
      data.LineMeetsToyComponent orientation
        (data.regularClosedPrefixAtoms upper) component first ∧
      0 < ((M.inducedBondMultigraph orientation
        (data.regularClosedPrefixAtoms upper)).componentSubgraph component).circuitRank := by
  obtain ⟨lowFirst, lowSecond, hlf, hls, hlfLine, hlsLine, hlowPath⟩ := hlow
  obtain ⟨highFirst, highSecond, hhf, hhs, hhfLine, hhsLine, hhighPath⟩ := hhigh
  have hlfLayer := ((data.mem_toyConnectionAtoms _ _ _).mp hlf).2
  have hhfLayer := (data.mem_atomsAt _ _).mp hhf
  obtain ⟨bond, howner, hparentLayer, hchildLayer⟩ :=
    data.toy_line_boundary_bond hdata hpath orientation current first
      lowFirst highFirst hlfLine hhfLine hlfLayer hhfLayer
  let A := data.regularClosedPrefixAtoms upper
  let L := data.toyConnectionAtoms data.bounds.bottom current
  let C := data.atomsAt current
  have hLA : L ⊆ A := by
    intro atom hatom
    have ha := (data.mem_toyConnectionAtoms _ _ _).mp hatom
    exact (data.mem_regularClosedPrefixAtoms _ _).mpr (ha.2.le.trans horder)
  have hCA : C ⊆ A := by
    intro atom hatom
    have ha := (data.mem_atomsAt _ _).mp hatom
    exact (data.mem_regularClosedPrefixAtoms _ _).mpr (ha ▸ horder)
  have hpC : orientation.parentAtom bond ∈ C := (data.mem_atomsAt _ _).mpr hparentLayer
  have hcL : orientation.childAtom bond ∈ L :=
    (data.mem_toyConnectionAtoms _ _ _).mpr ⟨(data.atomLayer _).lower_le, hchildLayer⟩
  let removed : M.BondIn orientation A :=
    ⟨bond, (M.mem_bondsWithin orientation A bond).mpr ⟨hCA hpC, hLA hcL⟩⟩
  have hnotL : bond ∉ M.bondsWithin orientation L := by
    intro hmem
    have hlt := ((data.mem_toyConnectionAtoms _ _ _).mp
      ((M.mem_bondsWithin orientation L bond).mp hmem).1).2
    rw [hparentLayer] at hlt
    exact (lt_irrefl _) hlt
  have hnotC : bond ∉ M.bondsWithin orientation C := by
    intro hmem
    have heq := (data.mem_atomsAt _ _).mp
      ((M.mem_bondsWithin orientation C bond).mp hmem).2
    exact (lt_irrefl _) (heq ▸ hchildLayer)
  have hlineAtoms := M.parentVia_atomsOnLine (orientation.parentVia_endpoints bond)
  have hpLine : M.AtomOnLine (orientation.parentAtom bond) first := howner ▸ hlineAtoms.1
  have hcLine : M.AtomOnLine (orientation.childAtom bond) first := howner ▸ hlineAtoms.2
  have hchildLow := data.toyConnection_sameLine_connected hdata hpath data.bounds.bottom current
    first ⟨orientation.childAtom bond, hcL⟩ ⟨lowFirst, hlf⟩ hcLine hlfLine
  have hlowAvoid := RawIncidence.regular_sameBondComponent_avoids_noninternal orientation hLA removed
    hnotL ⟨orientation.childAtom bond, hcL⟩ ⟨lowSecond, hls⟩
    (Relation.EqvGen.trans _ _ _ hchildLow hlowPath)
  have hparentHigh := data.toy_sameLine_connected_of_layer_convex hdata hpath C
    (by
      intro a b d ha hb hlo hhi
      apply (data.mem_atomsAt _ _).mpr
      apply Subtype.ext
      have hla := congrArg Subtype.val ((data.mem_atomsAt _ _).mp ha)
      have hlb := congrArg Subtype.val ((data.mem_atomsAt _ _).mp hb)
      omega)
    first ⟨highFirst, hhf⟩ ⟨orientation.parentAtom bond, hpC⟩ hhfLine hpLine
  have hhighAvoid := RawIncidence.regular_sameBondComponent_avoids_noninternal orientation hCA removed
    hnotC ⟨highSecond, hhs⟩ ⟨orientation.parentAtom bond, hpC⟩
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hhighPath) hparentHigh)
  have hsecondAvoid := data.regularClosedPrefix_sameLine_kept_connected hdata hpath orientation upper second
    (Finset.univ.erase removed)
    (by
      intro edge hedgeOwner
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_univ _⟩
      intro heq
      have heqOwner : M.lineOfEdge edge.1.1 = first := by rw [heq]; exact howner
      exact hne (heqOwner.symm.trans hedgeOwner))
    ⟨lowSecond, hLA hls⟩ ⟨highSecond, hCA hhs⟩ hlsLine hhsLine
  let G := M.inducedBondMultigraph orientation A
  let parent : M.AtomIn A := ⟨orientation.parentAtom bond, hCA hpC⟩
  let child : M.AtomIn A := ⟨orientation.childAtom bond, hLA hcL⟩
  have hclosed : (G.edgeSubgraph (Finset.univ.erase removed)).SameComponent parent child :=
    Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ hlowAvoid
      (Relation.EqvGen.trans _ _ _ hsecondAvoid hhighAvoid))
  exact ⟨G.componentOf parent, ⟨parent, rfl, hpLine⟩,
    G.toy_component_circuitRank_pos_of_erase_connected removed parent child rfl hclosed⟩

end
end Boltzmann.Molecule.LayerData
