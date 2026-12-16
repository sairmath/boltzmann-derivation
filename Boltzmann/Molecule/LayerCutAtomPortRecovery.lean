module

public import Boltzmann.Molecule.LayerCutMolecule

/-!
# Complete original atom and port recovery from actual layer cuts

Every original atom and port belongs to exactly its stored physical atom
layer. The disjoint union of ALL actual cut atoms and ports is therefore
explicitly equivalent to the full original carriers. The maps decode the
fixed actual finite names, preserve kind and side, and commute with the
port-to-atom map. No count comparison or choice of a representative is used.

Source: Definitions 3.1 and 3.18, printed pages 25--27 and 31, and the
actual layer decomposition preceding (5.88), pages 57--58. These carrier
and incidence squares do not assert edge/end recovery, a raw incidence
isomorphism, a gluing inverse, source-class descent or equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- The complete sum of actual layer-cut atom carriers recovers every
original atom exactly once, at its original physical layer. -/
def layerCutAtomSigmaEquiv (data : MoleculeData) (h : data.WellFormed) :
    (Σ layer : AtomLayer data.layers.bounds,
      (data.layerCutMoleculeData h layer).incidence.Atom) ≃ data.incidence.Atom :=
  (Equiv.sigmaCongrRight fun layer =>
    (data.layerCutAtomEquivIdentity layer).symm.trans
      (Equiv.subtypeEquivRight fun atom => data.layers.mem_atomsAt layer atom)).trans
    (Equiv.sigmaFiberEquiv data.layers.atomLayer)

/-- The recovery map is exactly the existing finite atom decoder. -/
@[simp] theorem layerCutAtomSigmaEquiv_mk (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : (data.layerCutMoleculeData h layer).incidence.Atom) :
    data.layerCutAtomSigmaEquiv h ⟨layer, atom⟩ =
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 := rfl

/-- The inverse names the original atom in its actual stored layer. -/
@[simp] theorem layerCutAtomSigmaEquiv_symm (data : MoleculeData)
    (h : data.WellFormed) (atom : data.incidence.Atom) :
    (data.layerCutAtomSigmaEquiv h).symm atom =
      ⟨data.layers.atomLayer atom,
        data.layerCutAtomEquivIdentity (data.layers.atomLayer atom)
          ⟨atom, (data.layers.mem_atomsAt _ atom).mpr rfl⟩⟩ := rfl

/-- Actual recovery retains the stored physical atom layer, not just order. -/
@[simp] theorem layerCutAtomSigmaEquiv_layer (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : (data.layerCutMoleculeData h layer).incidence.Atom) :
    data.layers.atomLayer (data.layerCutAtomSigmaEquiv h ⟨layer, atom⟩) = layer :=
  (data.layers.mem_atomsAt layer _).mp
    ((data.layerCutAtomEquivIdentity layer).symm atom).2

/-- Atom kind is preserved on every actual tagged atom. -/
@[simp] theorem layerCutAtomSigmaEquiv_kind (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : (data.layerCutMoleculeData h layer).incidence.Atom) :
    data.incidence.atomKind (data.layerCutAtomSigmaEquiv h ⟨layer, atom⟩) =
      (data.layerCutMoleculeData h layer).incidence.atomKind atom := by
  obtain ⟨original, rfl⟩ := (data.layerCutAtomEquivIdentity layer).surjective atom
  change data.incidence.atomKind
      (((data.layerCutAtomEquivIdentity layer).symm
        (data.layerCutAtomEquivIdentity layer original)).1) =
    (data.layerCutRawIncidence h layer (data.layerCutInitialLinkCount layer)).atomKind
      (data.layerCutAtomEquivIdentity layer original)
  rw [Equiv.symm_apply_apply]
  exact (data.layerCutRawIncidence_atomKind_naming h layer
    (data.layerCutInitialLinkCount layer) original).symm

/-- The full actual cut port sum recovers all original ports exactly once,
including every branch on both sides of every retained atom. -/
def layerCutPortSigmaEquiv (data : MoleculeData) (h : data.WellFormed) :
    (Σ layer : AtomLayer data.layers.bounds,
      (data.layerCutMoleculeData h layer).incidence.Port) ≃ data.incidence.Port :=
  (Equiv.sigmaCongrRight fun layer => (data.layerCutPortEquivIdentity layer).symm).trans
    (Equiv.sigmaFiberEquiv fun port => data.layers.atomLayer (data.incidence.portAtom port))

/-- Port recovery is the literal inverse finite port name. -/
@[simp] theorem layerCutPortSigmaEquiv_mk (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (port : (data.layerCutMoleculeData h layer).incidence.Port) :
    data.layerCutPortSigmaEquiv h ⟨layer, port⟩ =
      ((data.layerCutPortEquivIdentity layer).symm port).1 := rfl

/-- The port inverse names the original port in its original atom's layer. -/
@[simp] theorem layerCutPortSigmaEquiv_symm (data : MoleculeData)
    (h : data.WellFormed) (port : data.incidence.Port) :
    (data.layerCutPortSigmaEquiv h).symm port =
      ⟨data.layers.atomLayer (data.incidence.portAtom port),
        data.layerCutPortEquivIdentity
          (data.layers.atomLayer (data.incidence.portAtom port)) ⟨port, rfl⟩⟩ := rfl

/-- Both physical sides of every original port are retained literally. -/
@[simp] theorem layerCutPortSigmaEquiv_side (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (port : (data.layerCutMoleculeData h layer).incidence.Port) :
    data.incidence.portSide (data.layerCutPortSigmaEquiv h ⟨layer, port⟩) =
      (data.layerCutMoleculeData h layer).incidence.portSide port := by
  obtain ⟨original, rfl⟩ := (data.layerCutPortEquivIdentity layer).surjective port
  change data.incidence.portSide
      (((data.layerCutPortEquivIdentity layer).symm
        (data.layerCutPortEquivIdentity layer original)).1) =
    (data.layerCutRawIncidence h layer (data.layerCutInitialLinkCount layer)).portSide
      (data.layerCutPortEquivIdentity layer original)
  rw [Equiv.symm_apply_apply]
  exact (data.layerCutRawIncidence_portSide_naming h layer
    (data.layerCutInitialLinkCount layer) original).symm

/-- The full atom and port recovery maps commute with actual port incidence. -/
@[simp] theorem layerCutPortSigmaEquiv_atom (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (port : (data.layerCutMoleculeData h layer).incidence.Port) :
    data.layerCutAtomSigmaEquiv h
        ⟨layer, (data.layerCutMoleculeData h layer).incidence.portAtom port⟩ =
      data.incidence.portAtom (data.layerCutPortSigmaEquiv h ⟨layer, port⟩) := by
  obtain ⟨original, rfl⟩ := (data.layerCutPortEquivIdentity layer).surjective port
  change ((data.layerCutAtomEquivIdentity layer).symm
      ((data.layerCutRawIncidence h layer (data.layerCutInitialLinkCount layer)).portAtom
        (data.layerCutPortEquivIdentity layer original))).1 =
    data.incidence.portAtom (((data.layerCutPortEquivIdentity layer).symm
      (data.layerCutPortEquivIdentity layer original)).1)
  rw [data.layerCutRawIncidence_portAtom_naming, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  rfl

end

end Boltzmann.Molecule.MoleculeData
