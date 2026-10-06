module

public import Boltzmann.HardSphere.ExactDefinition320RawCarrierBounds
public import Boltzmann.Molecule.LayerCutRawParentAcyclic

/-!
# Original induced-bond counting for a genuine temporal layer

Source: Definition 3.20(4) and equation (3.20), with Definitions 3.13 and
3.18. Every bond of the actual temporal cut is precisely one original
bond with both endpoint atoms retained. Its real edge identity is kept;
synthetic empty-line slots cannot be bonds. The existing four-port line
counting identity then bounds layer atoms by occurring particle lines
plus the ORIGINAL induced-atom recollision number. No all-C assumption,
simple-graph approximation, rank correspondence hypothesis or final
truncation-enumeration conclusion is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical

/-- Keep each original internal bond as that same edge in the real cut. -/
def section15ExactLayerBond (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (bond : data.incidence.BondIn h.bondOrientation (data.layers.atomsAt layer)) :
    (data.layerCutMoleculeData h layer).incidence.BondEdge := by
  let ends := (data.incidence.mem_bondsWithin h.bondOrientation _ bond.1).mp bond.2
  let retained : data.LayerIncidentEdge layer :=
    ⟨bond.1.1, h.bondOrientation.portOnSide bond.1 .bottom,
      h.bondOrientation.portEdge_portOnSide bond.1 .bottom, ends.1⟩
  refine ⟨data.layerCutEdgeEquivIdentity layer (.inl retained), ?_⟩
  exact ((data.layerCutRawIncidence_parentVia_naming_iff h layer
    (data.layerCutInitialLinkCount layer) retained
    ⟨h.bondOrientation.parentAtom bond.1, ends.1⟩
    ⟨h.bondOrientation.childAtom bond.1, ends.2⟩).mpr
      (h.bondOrientation.parentVia_endpoints bond.1)).1

theorem section15ExactLayerBond_bijective (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) :
    Function.Bijective (data.section15ExactLayerBond h layer) := by
  constructor
  · intro first second equal
    apply Subtype.ext
    apply Subtype.ext
    have named := (data.layerCutEdgeEquivIdentity layer).injective (congrArg Subtype.val equal)
    exact congrArg (fun edge : data.LayerCutEdge layer =>
      match edge with | .inl retained => some retained.1 | .inr _ => none) named |>
        Option.some.inj
  · intro bond
    let cutWF := data.layerCutMoleculeData_wellFormed h layer
    obtain ⟨retained, decoded, via⟩ := data.layerCutRawIncidence_parentVia_decode h layer
      (data.layerCutInitialLinkCount layer) bond.1
      (cutWF.bondOrientation.parentAtom bond) (cutWF.bondOrientation.childAtom bond)
      (cutWF.bondOrientation.parentVia_endpoints bond)
    let old : data.incidence.BondEdge := ⟨retained.1, via.1⟩
    have parentMem : h.bondOrientation.parentAtom old ∈ data.layers.atomsAt layer := by
      rw [← h.bondOrientation.eq_parentAtom_of_parentVia via]
      exact ((data.layerCutAtomEquivIdentity layer).symm
        (cutWF.bondOrientation.parentAtom bond)).2
    have childMem : h.bondOrientation.childAtom old ∈ data.layers.atomsAt layer := by
      rw [← h.bondOrientation.eq_childAtom_of_parentVia via]
      exact ((data.layerCutAtomEquivIdentity layer).symm
        (cutWF.bondOrientation.childAtom bond)).2
    refine ⟨⟨old, (data.incidence.mem_bondsWithin h.bondOrientation _ old).mpr
      ⟨parentMem, childMem⟩⟩, ?_⟩
    apply Subtype.ext
    have named := congrArg (data.layerCutEdgeEquivIdentity layer) decoded
    rw [Equiv.apply_symm_apply] at named
    exact named.symm

/-- Exact cardinality, retaining every parallel original bond. -/
theorem section15ExactLayer_bond_count (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) :
    (data.layerCutMoleculeData h layer).incidence.bondEdges.card =
      data.incidence.bondNumberWithin h.bondOrientation (data.layers.atomsAt layer) := by
  rw [← RawIncidence.card_bondEdge]
  have equal := Fintype.card_congr (Equiv.ofBijective (data.section15ExactLayerBond h layer)
    (data.section15ExactLayerBond_bijective h layer))
  simpa only [RawIncidence.BondIn, Fintype.card_coe, RawIncidence.bondNumberWithin] using equal.symm

/-- The actual line/bond incidence identity controls the raw layer atom
count by its original induced rank, even when the layer has O-atoms. -/
theorem section15ExactLayer_atom_count_le_lines_add_rank (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    ((data.layers.atomsAt layer).card : ℤ) ≤
      ((data.layers.linesOccurringAt layer).card : ℤ) +
        data.incidence.recollisionNumber h.bondOrientation (data.layers.atomsAt layer) := by
  let cut := data.layerCutMoleculeData h layer
  let wf := data.layerCutMoleculeData_wellFormed h layer
  have counts := cut.incidence.card_bondEdges_add_card_line wf.linePathWellFormed
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
  have atoms : Fintype.card cut.incidence.Atom = (data.layers.atomsAt layer).card := by
    exact Fintype.card_congr (data.layerCutAtomEquivIdentity layer).symm |>.trans (Fintype.card_coe _)
  have lines : Fintype.card cut.incidence.Line = (data.layers.linesOccurringAt layer).card := by
    exact Fintype.card_congr (data.layerCutLineEquivIdentity layer).symm |>.trans (Fintype.card_coe _)
  rw [data.section15ExactLayer_bond_count h layer, atoms, lines] at counts
  unfold RawIncidence.recollisionNumber
  have components := Int.natCast_nonneg (data.incidence.bondComponentNumber (data.layers.atomsAt layer))
  omega

end
end Boltzmann.Molecule.MoleculeData
