module

public import Boltzmann.Molecule.Cutting.ToyLayerComponentClosure
public import Boltzmann.Molecule.Cutting.ToyFreePieceGraph
public import Boltzmann.Molecule.Cutting.ToyTwoConnFour

/-!
# Nonempty connected free pieces of original layer components

The atom carrier is exactly the pullback used by
`toy_layerComponent_freePiece_linePath`. Original component paths are
transported by the native layer-cut atom naming map, restricted using
actual adjacency closure, then transported through the existing free-piece
bond graph isomorphism. No cardinality or forest argument is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Each original layer component has a nonempty actual atom pullback and
its actual free piece is ov-connected. All path and incidence facts are
derived from the original component and native cut maps. -/
theorem toy_layerComponent_freePiece_connected (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (layer : AtomLayer data.layers.bounds) (component : data.LayerComponent layer) :
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈
        data.incidence.toyBondComponentAtoms (data.layers.atomsAt layer) component
    A.Nonempty ∧ (F.toyFreePiece A).IsOvConnected Finset.univ := by
  classical
  let F := (data.layerCutMoleculeData hdata layer).incidence
  let C := data.incidence.toyBondComponentAtoms (data.layers.atomsAt layer) component
  let A := Finset.univ.filter fun atom : F.Atom =>
    ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
  change A.Nonempty ∧ (F.toyFreePiece A).IsOvConnected Finset.univ
  have hne : A.Nonempty := by
    let atom := Quotient.out component
    have hmem : atom.1 ∈ C :=
      (data.incidence.toy_mem_bondComponentAtoms (data.layers.atomsAt layer)
        component atom).mpr (Quotient.out_eq component)
    refine ⟨data.layerCutAtomEquivIdentity layer atom, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ?_⟩⟩
    simpa only [Equiv.symm_apply_apply] using hmem
  have hclosed : ∀ atom ∈ A, ∀ other : F.Atom,
      F.BondAdjacent atom other → other ∈ A := by
    intro atom hatom other hadj
    have hsource : data.incidence.BondAdjacent
        ((data.layerCutAtomEquivIdentity layer).symm atom).1
        ((data.layerCutAtomEquivIdentity layer).symm other).1 := by
      rcases hadj with hparent | hparent
      · exact Or.inl (data.layerCutRawIncidence_parent_decode hdata layer
          (data.layerCutInitialLinkCount layer) atom other hparent)
      · exact Or.inr (data.layerCutRawIncidence_parent_decode hdata layer
          (data.layerCutInitialLinkCount layer) other atom hparent)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      data.incidence.toyBondComponentAtoms_closed (data.layers.atomsAt layer)
        component (Finset.mem_filter.mp hatom).2
        ((data.layerCutAtomEquivIdentity layer).symm other).2 hsource⟩
  have hpre : (F.bondSimpleGraph A).Preconnected := by
    intro first second
    let firstOriginal := (data.layerCutAtomEquivIdentity layer).symm first.1
    let secondOriginal := (data.layerCutAtomEquivIdentity layer).symm second.1
    have hf : firstOriginal.1 ∈ C := (Finset.mem_filter.mp first.2).2
    have hs : secondOriginal.1 ∈ C := (Finset.mem_filter.mp second.2).2
    have hsource := data.incidence.toyBondComponentAtoms_preconnected
      (data.layers.atomsAt layer) component ⟨firstOriginal.1, hf⟩ ⟨secondOriginal.1, hs⟩
    have hsourcePath := (data.incidence.bondSimpleGraph_reachable_iff C _ _).mp hsource
    have hwholePath := RawIncidence.toy_sameBondComponent_mono
      (data.incidence.toyBondComponentAtoms_subset (data.layers.atomsAt layer) component)
      hsourcePath
    have hcut := data.layerCutSameBondComponentWithin_toCut hdata layer
      firstOriginal secondOriginal hwholePath
    have hfirst : (data.layerCutLayerAtomEquiv hdata layer firstOriginal).1 ∈ A := by
      simpa only [layerCutLayerAtomEquiv_val, firstOriginal,
        Equiv.apply_symm_apply] using first.2
    have hsecond : (data.layerCutLayerAtomEquiv hdata layer secondOriginal).1 ∈ A := by
      simpa only [layerCutLayerAtomEquiv_val, secondOriginal,
        Equiv.apply_symm_apply] using second.2
    have hrestricted := F.toy_sameBondComponent_restrict_closed
      (fun atom hatom other _ hadj => hclosed atom hatom other hadj)
      hcut hfirst hsecond
    apply (F.bondSimpleGraph_reachable_iff A first second).mpr
    simpa only [layerCutLayerAtomEquiv_val, firstOriginal, secondOriginal,
      Equiv.apply_symm_apply] using hrestricted
  have hFC : F.IsCMolecule := data.toy_layerCut_isCMolecule hdata hC layer
  have hFpath := (data.layerCutMoleculeData_wellFormed hdata layer).linePathWellFormed
  have hfreePath := (data.toy_layerComponent_freePiece_linePath hdata hC layer component).2
  have hfreePre := (F.toyFreePiece_bondGraphIso hFpath hFC A).preconnected_iff.mpr hpre
  exact ⟨hne, (F.toyFreePiece A).toy_isOvConnected_of_bond_preconnected
    hfreePath (F.toyFreePiece_isCMolecule hFC A) hfreePre⟩

end Boltzmann.Molecule.MoleculeData
