module

public import Boltzmann.Molecule.LayerCutAtomComponents
public import Boltzmann.Molecule.Cutting.ToyModels
public import Boltzmann.Molecule.Cutting.ToyFreePiece

/-!
# Original atoms and ports of a native temporal component free piece

These equivalences compose the existing free-piece identity enumeration with
the existing native temporal-layer naming maps. Their inverses take the same
original atom or port, prove membership in the selected layer, and name it
back in the component free piece. No cardinality equality constructs a map.
The component and every raw incidence are the existing ones. Neither C,
fullness, nor NoTwo is needed for these carrier identifications.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- The actual atoms of a native layer-component free piece are exactly the
original atoms of that component. The inverse preserves each original atom
through native layer naming and the existing free-piece enumeration. -/
def toy_layerComponent_freeAtomEquiv (data : MoleculeData)
    (hdata : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (component : data.LayerComponent layer) :
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let C := data.incidence.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    (F.toyFreePiece A).Atom ≃ data.incidence.AtomIn C := by
  classical
  let F := (data.layerCutMoleculeData hdata layer).incidence
  let C := data.incidence.toyBondComponentAtoms (data.layers.atomsAt layer) component
  let A := Finset.univ.filter fun atom : F.Atom =>
    ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
  change (F.toyFreePiece A).Atom ≃ data.incidence.AtomIn C
  refine (F.toyFreeAtomEquiv A).trans
    { toFun := fun atom =>
        ⟨((data.layerCutAtomEquivIdentity layer).symm atom.1).1,
          (Finset.mem_filter.mp atom.2).2⟩
      invFun := fun atom =>
        ⟨data.layerCutAtomEquivIdentity layer
          ⟨atom.1, data.incidence.toyBondComponentAtoms_subset
            (data.layers.atomsAt layer) component atom.2⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by simpa only [Equiv.symm_apply_apply] using atom.2⟩
  · intro atom
    apply Subtype.ext
    exact (data.layerCutAtomEquivIdentity layer).apply_symm_apply atom.1
  · intro atom
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply]

/-- The atom equivalence reads the original identity by the two actual
inverse naming maps, with no change to the original atom carrier. -/
@[simp] theorem toy_layerComponent_freeAtomEquiv_val (data : MoleculeData)
    (hdata : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (component : data.LayerComponent layer) :
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let C := data.incidence.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    ∀ atom : (F.toyFreePiece A).Atom,
      (data.toy_layerComponent_freeAtomEquiv hdata layer component atom).1 =
        ((data.layerCutAtomEquivIdentity layer).symm (F.toyFreeAtomEquiv A atom).1).1 := by
  intro F C A atom
  rfl

/-- The actual ports of a native layer-component free piece are exactly the
original ports incident to its original component atoms. The explicit inverse
uses the original port's layer membership and the native port naming map. -/
def toy_layerComponent_freePortEquiv (data : MoleculeData)
    (hdata : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (component : data.LayerComponent layer) :
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let C := data.incidence.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    (F.toyFreePiece A).Port ≃ ↥(data.incidence.toyFreePiecePorts C) := by
  classical
  let F := (data.layerCutMoleculeData hdata layer).incidence
  let C := data.incidence.toyBondComponentAtoms (data.layers.atomsAt layer) component
  let A := Finset.univ.filter fun atom : F.Atom =>
    ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
  change (F.toyFreePiece A).Port ≃ ↥(data.incidence.toyFreePiecePorts C)
  refine (F.toyFreePortEquiv A).trans
    { toFun := fun port =>
        ⟨((data.layerCutPortEquivIdentity layer).symm port.1).1, ?_⟩
      invFun := fun port =>
        ⟨data.layerCutPortEquivIdentity layer
          ⟨port.1, (data.layers.mem_atomsAt layer _).mp
            (data.incidence.toyBondComponentAtoms_subset (data.layers.atomsAt layer)
              component ((data.incidence.mem_toyFreePiecePorts C port.1).mp port.2))⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply (data.incidence.mem_toyFreePiecePorts C _).mpr
    have hmem := (Finset.mem_filter.mp ((F.mem_toyFreePiecePorts A _).mp port.2)).2
    change ((data.layerCutAtomEquivIdentity layer).symm
      (data.layerCutAtomEquivIdentity layer
        (data.layerPortAtom layer ((data.layerCutPortEquivIdentity layer).symm port.1)))).1 ∈ C
      at hmem
    simpa only [Equiv.symm_apply_apply, layerPortAtom_val] using hmem
  · apply (F.mem_toyFreePiecePorts A _).mpr
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change ((data.layerCutAtomEquivIdentity layer).symm
      ((data.layerCutRawIncidence hdata layer (data.layerCutInitialLinkCount layer)).portAtom
        (data.layerCutPortEquivIdentity layer _))).1 ∈ C
    rw [data.layerCutRawIncidence_portAtom_naming, Equiv.symm_apply_apply]
    exact (data.incidence.mem_toyFreePiecePorts C port.1).mp port.2
  · intro port
    apply Subtype.ext
    exact (data.layerCutPortEquivIdentity layer).apply_symm_apply port.1
  · intro port
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply]

/-- The port equivalence reads the same original port as the native cut
decoder after the existing free-piece port enumeration. -/
@[simp] theorem toy_layerComponent_freePortEquiv_val (data : MoleculeData)
    (hdata : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (component : data.LayerComponent layer) :
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let C := data.incidence.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    ∀ port : (F.toyFreePiece A).Port,
      (data.toy_layerComponent_freePortEquiv hdata layer component port).1 =
        ((data.layerCutPortEquivIdentity layer).symm (F.toyFreePortEquiv A port).1).1 := by
  intro F C A port
  rfl

end
end Boltzmann.Molecule.MoleculeData
