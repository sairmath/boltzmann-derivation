module

public import Boltzmann.Molecule.Cutting.ToyLayerCutStructure
public import Boltzmann.Molecule.LayerCutAtomComponents
public import Boltzmann.Molecule.Cutting.ToyThreeCompOne
public import Boltzmann.Molecule.Cutting.ToyFreePiecePath

/-!
# Original lower-layer components inside the actual native layer cut

An original atom-bond component is lower-closed inside the existing native
one-layer cut. The atom carrier is pulled back through the existing literal
atom naming equivalence; every target parent is decoded to its original
parent. Consequently the existing lower-closed free-piece path theorem
applies to this actual component piece.

This does not reset end statuses after Definition 12.14 Option 1(ii),
construct a preprocessing trace, or prove any cutting-count inequality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- An original layer component gives a globally lower-closed actual atom
carrier in the native layer cut, and its actual free piece has complete
oriented line paths. No full, forest, NoTwo or root-count premise is used. -/
theorem toy_layerComponent_freePiece_linePath (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (layer : AtomLayer data.layers.bounds) (component : data.LayerComponent layer) :
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈
        data.incidence.toyBondComponentAtoms (data.layers.atomsAt layer) component
    F.ToyNoBottom A ∧ (F.toyFreePiece A).LinePathWellFormed := by
  classical
  let F := (data.layerCutMoleculeData hdata layer).incidence
  let A := Finset.univ.filter fun atom : F.Atom =>
    ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈
      data.incidence.toyBondComponentAtoms (data.layers.atomsAt layer) component
  change F.ToyNoBottom A ∧ (F.toyFreePiece A).LinePathWellFormed
  have hclosed : F.ToyNoBottom A := by
    intro parent hparent child hrelation
    have hsourceParent := data.layerCutRawIncidence_parent_decode hdata layer
      (data.layerCutInitialLinkCount layer) parent child hrelation
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    exact data.incidence.toyBondComponentAtoms_closed (data.layers.atomsAt layer)
      component (Finset.mem_filter.mp hparent).2
      ((data.layerCutAtomEquivIdentity layer).symm child).2 (Or.inl hsourceParent)
  have hFC : F.IsCMolecule := data.toy_layerCut_isCMolecule hdata hC layer
  exact ⟨hclosed, F.toyFreePiece_linePath
    (data.layerCutMoleculeData_wellFormed hdata layer).linePathWellFormed hFC hclosed⟩

end Boltzmann.Molecule.MoleculeData
