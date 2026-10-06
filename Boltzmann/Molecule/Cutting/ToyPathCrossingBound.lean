module

public import Boltzmann.Molecule.Cutting.ToyLayerBonds
public import Boltzmann.Molecule.Cutting.ToyLayerIncidence

/-!
# Actual excluded-line bound for adjacent-layer cross bonds

A cross bond between adjacent physical layers has one original particle
line as owner. The existing unique layer-cut bottom end makes this owner
map injective. Lines having no incident upper atom are outside its image,
so their original cardinality is a genuine loss in the cross-bond count.
The same bound holds for the existing paired-bond subcarrier.

This is an upper bound on actual bonds, not a replacement for the printed
lower bound or for the original counted crossing-line carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- The owner of a cross bond between adjacent layers uniquely determines
that actual bond, by the original layer-cut end selector. -/
theorem toy_adjacent_crossBond_owner_injective
    (data : MoleculeData) (hdata : data.WellFormed)
    (orientation : data.incidence.BondOrientationWellFormed)
    (lower upper : AtomLayer data.layers.bounds) (hadj : upper.1 = lower.1 + 1) :
    Set.InjOn (fun bond : data.incidence.BondEdge => data.incidence.lineOfEdge bond.1)
      (data.incidence.toyCrossBonds orientation
        (data.layers.toyUpperAtoms lower upper) (data.layers.atomsAt lower)) := by
  intro first hfirst second hsecond heq
  have hf := (data.incidence.mem_toyCrossBonds orientation _ _ first).mp hfirst
  have hs := (data.incidence.mem_toyCrossBonds orientation _ _ second).mp hsecond
  have hfupper := (data.layers.mem_toyUpperAtoms lower upper _).mp hf.1
  have hsupper := (data.layers.mem_toyUpperAtoms lower upper _).mp hs.1
  have hflower := (data.layers.mem_atomsAt lower _).mp hf.2
  have hslower := (data.layers.mem_atomsAt lower _).mp hs.2
  apply data.toy_top_attachment_bond_unique hdata orientation upper first second
  · apply (data.layers.mem_atomsAt upper _).mpr
    exact Subtype.ext (by omega)
  · apply (data.layers.mem_atomsAt upper _).mpr
    exact Subtype.ext (by omega)
  · rw [hflower]
    omega
  · rw [hslower]
    omega
  · exact heq

/-- Actual excluded particle lines and the injective cross-bond owner image
are disjoint subsets of the same original line carrier. -/
theorem toy_adjacent_crossBonds_add_excluded_le_lineCount
    (data : MoleculeData) (hdata : data.WellFormed)
    (orientation : data.incidence.BondOrientationWellFormed)
    (lower upper : AtomLayer data.layers.bounds) (hadj : upper.1 = lower.1 + 1)
    (excluded : Finset data.incidence.Line)
    (hnoUpper : ∀ line ∈ excluded, ∀ atom ∈ data.layers.toyUpperAtoms lower upper,
      ¬ data.incidence.AtomOnLine atom line) :
    (data.incidence.toyCrossBonds orientation
      (data.layers.toyUpperAtoms lower upper) (data.layers.atomsAt lower)).card +
        excluded.card ≤ data.incidence.lineCount := by
  classical
  let bonds := data.incidence.toyCrossBonds orientation
    (data.layers.toyUpperAtoms lower upper) (data.layers.atomsAt lower)
  let owners := bonds.image (fun bond => data.incidence.lineOfEdge bond.1)
  have hcard : owners.card = bonds.card := Finset.card_image_iff.mpr
    (data.toy_adjacent_crossBond_owner_injective hdata orientation lower upper hadj)
  have hdisjoint : Disjoint owners excluded := by
    apply Finset.disjoint_left.mpr
    intro line howner hexcluded
    obtain ⟨bond, hbond, rfl⟩ := Finset.mem_image.mp howner
    have hupper := ((data.incidence.mem_toyCrossBonds orientation _ _ bond).mp hbond).1
    exact hnoUpper _ hexcluded _ hupper
      (data.incidence.parentVia_atomsOnLine (orientation.parentVia_endpoints bond)).1
  have hbound : (owners ∪ excluded).card ≤ data.incidence.lineFinset.card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisjoint, hcard, data.incidence.card_lineFinset] at hbound
  exact hbound

/-- Filtering to actual paired cross bonds preserves the excluded-line
loss without altering either carrier or the adjacency assumption. -/
theorem toy_adjacent_pairedCrossBonds_add_excluded_le_lineCount
    (data : MoleculeData) (hdata : data.WellFormed)
    (orientation : data.incidence.BondOrientationWellFormed)
    (lower upper : AtomLayer data.layers.bounds) (hadj : upper.1 = lower.1 + 1)
    (excluded : Finset data.incidence.Line)
    (hnoUpper : ∀ line ∈ excluded, ∀ atom ∈ data.layers.toyUpperAtoms lower upper,
      ¬ data.incidence.AtomOnLine atom line) :
    (data.layers.toyPairedCrossBonds orientation lower upper).card + excluded.card ≤
      data.incidence.lineCount := by
  classical
  have hsubset : data.layers.toyPairedCrossBonds orientation lower upper ⊆
      data.incidence.toyCrossBonds orientation
        (data.layers.toyUpperAtoms lower upper) (data.layers.atomsAt lower) :=
    Finset.filter_subset _ _
  exact (Nat.add_le_add_right (Finset.card_le_card hsubset) excluded.card).trans
    (data.toy_adjacent_crossBonds_add_excluded_le_lineCount hdata orientation
      lower upper hadj excluded hnoUpper)

end

end Boltzmann.Molecule.MoleculeData
