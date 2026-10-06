module

public import Boltzmann.Molecule.Cutting.ToyLayerComponentCarriers
public import Boltzmann.Molecule.Cutting.ToyFreePieceIncidence

/-!
# Exact port incidence under the original component carrier maps

The existing atom and port equivalences commute with actual atom incidence
and preserve the original top/bottom side. Equality of two incident edges
is reflected through the free-piece edge injection and the native layer
cut's retained `Sum.inl` edge identities. No cardinality construction or
C/full/NoTwo hypothesis is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- The original component carrier maps preserve the atom and side of every
actual port and preserve and reflect equality of the actual incident edges. -/
theorem toy_layerComponent_port_incidence (data : MoleculeData)
    (hdata : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (component : data.LayerComponent layer) :
    let M := data.incidence
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    let G := F.toyFreePiece A
    let Eatom := data.toy_layerComponent_freeAtomEquiv hdata layer component
    let Eport := data.toy_layerComponent_freePortEquiv hdata layer component
    ∀ p q : G.Port,
      (Eatom (G.portAtom p)).1 = M.portAtom (Eport p).1 ∧
      G.portSide p = M.portSide (Eport p).1 ∧
      (G.portEdge p = G.portEdge q ↔ M.portEdge (Eport p).1 = M.portEdge (Eport q).1) := by
  classical
  let M := data.incidence
  let F := (data.layerCutMoleculeData hdata layer).incidence
  let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
  let A := Finset.univ.filter fun atom : F.Atom =>
    ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
  let G := F.toyFreePiece A
  change ∀ p q : G.Port, _
  intro p q
  refine ⟨?_, ?_, ?_⟩
  · rw [data.toy_layerComponent_freeAtomEquiv_val,
      data.toy_layerComponent_freePortEquiv_val, F.toyFreePiece_portAtom]
    exact congrArg Subtype.val ((data.layerCutAtomEquivIdentity layer).symm_apply_apply
      (data.layerPortAtom layer
        ((data.layerCutPortEquivIdentity layer).symm (F.toyFreePortEquiv A p).1)))
  · rfl
  · rw [data.toy_layerComponent_freePortEquiv_val,
      data.toy_layerComponent_freePortEquiv_val]
    rw [← (F.toyFreeEdge_injective A).eq_iff,
      F.toyFreePiece_portEdge, F.toyFreePiece_portEdge]
    change data.layerCutEdgeEquivIdentity layer
        (data.layerPortCutEdge layer
          ((data.layerCutPortEquivIdentity layer).symm (F.toyFreePortEquiv A p).1)) =
      data.layerCutEdgeEquivIdentity layer
        (data.layerPortCutEdge layer
          ((data.layerCutPortEquivIdentity layer).symm (F.toyFreePortEquiv A q).1)) ↔ _
    rw [(data.layerCutEdgeEquivIdentity layer).injective.eq_iff]
    simp only [layerPortCutEdge, Sum.inl.injEq, Subtype.ext_iff]
    rfl

end Boltzmann.Molecule.MoleculeData
