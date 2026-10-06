module

public import Boltzmann.Molecule.LayerCutEdgeArity

/-!
# Explicit finite naming of literal temporal-layer incidence

The literal atom, port, edge, and occurring-line carriers are named through
actual equivalences to the four tagged finite Identity carriers. The raw
incidence fields are conjugated by these equivalences, and all six naming
laws and both inverse laws for each carrier are explicit.

The initial-link count remains a supplied natural number. Definition 5.7
on printed page 41, read with complete pages 40--42, does not impose a
no-initial-link condition. The existing single-layer predicate only fixes
the layer bounds. Definition 3.1(3) forces well-formed links above layer one
to be absent, but does not remove links from the first piece. Thus no
universal zero-link conclusion is inserted here. RawIncidence stores only
the link carrier count; its endpoint realization is a later obligation.

The original well-formedness certificate is used for occurrence of retained
edge owners. No target path, layer data, initial-link endpoint data, target
well-formedness, standalone cut molecule, or reverse coverage is assumed
or claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Finiteness of the complete literal edge sum, including all empty slots. -/
noncomputable instance layerCutEdgeFintype (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) : Fintype (data.LayerCutEdge layer) :=
  Fintype.ofFinite _

/-- Explicit finite naming of the existing literal layer-atom subtype. -/
def layerCutAtomEquivIdentity (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :
    {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer} ≃
      Identity .atom (Fintype.card
        {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer}) :=
  (Fintype.equivFin _).trans Identity.equivFin.symm

/-- Explicit finite naming of every actual retained layer port. -/
def layerCutPortEquivIdentity (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :
    data.LayerPort layer ≃ Identity .port (Fintype.card (data.LayerPort layer)) :=
  (Fintype.equivFin _).trans Identity.equivFin.symm

/-- Explicit finite naming of the WHOLE two-branch layer edge carrier. -/
def layerCutEdgeEquivIdentity (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :
    data.LayerCutEdge layer ≃ Identity .edge (Fintype.card (data.LayerCutEdge layer)) :=
  (Fintype.equivFin _).trans Identity.equivFin.symm

/-- Explicit finite naming of all occurring raw lines, including layer-empty ones. -/
def layerCutLineEquivIdentity (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :
    data.ExactLayerLine layer ≃ Identity .line (Fintype.card (data.ExactLayerLine layer)) :=
  (Fintype.equivFin _).trans Identity.equivFin.symm

@[simp] theorem layerCutAtomEquivIdentity_symm_apply (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer}) :
    (data.layerCutAtomEquivIdentity layer).symm
        (data.layerCutAtomEquivIdentity layer atom) = atom :=
  (data.layerCutAtomEquivIdentity layer).symm_apply_apply atom

@[simp] theorem layerCutAtomEquivIdentity_apply_symm (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (atom : Identity .atom (Fintype.card
      {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer})) :
    data.layerCutAtomEquivIdentity layer
        ((data.layerCutAtomEquivIdentity layer).symm atom) = atom :=
  (data.layerCutAtomEquivIdentity layer).apply_symm_apply atom

@[simp] theorem layerCutPortEquivIdentity_symm_apply (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (port : data.LayerPort layer) :
    (data.layerCutPortEquivIdentity layer).symm
        (data.layerCutPortEquivIdentity layer port) = port :=
  (data.layerCutPortEquivIdentity layer).symm_apply_apply port

@[simp] theorem layerCutPortEquivIdentity_apply_symm (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (port : Identity .port (Fintype.card (data.LayerPort layer))) :
    data.layerCutPortEquivIdentity layer
        ((data.layerCutPortEquivIdentity layer).symm port) = port :=
  (data.layerCutPortEquivIdentity layer).apply_symm_apply port

@[simp] theorem layerCutEdgeEquivIdentity_symm_apply (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerCutEdge layer) :
    (data.layerCutEdgeEquivIdentity layer).symm
        (data.layerCutEdgeEquivIdentity layer edge) = edge :=
  (data.layerCutEdgeEquivIdentity layer).symm_apply_apply edge

@[simp] theorem layerCutEdgeEquivIdentity_apply_symm (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (edge : Identity .edge (Fintype.card (data.LayerCutEdge layer))) :
    data.layerCutEdgeEquivIdentity layer
        ((data.layerCutEdgeEquivIdentity layer).symm edge) = edge :=
  (data.layerCutEdgeEquivIdentity layer).apply_symm_apply edge

@[simp] theorem layerCutLineEquivIdentity_symm_apply (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (line : data.ExactLayerLine layer) :
    (data.layerCutLineEquivIdentity layer).symm
        (data.layerCutLineEquivIdentity layer line) = line :=
  (data.layerCutLineEquivIdentity layer).symm_apply_apply line

@[simp] theorem layerCutLineEquivIdentity_apply_symm (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (line : Identity .line (Fintype.card (data.ExactLayerLine layer))) :
    data.layerCutLineEquivIdentity layer
        ((data.layerCutLineEquivIdentity layer).symm line) = line :=
  (data.layerCutLineEquivIdentity layer).apply_symm_apply line

/-- Raw incidence obtained by explicit finite renaming of the exact four
layer carriers and all stored incidence fields. The link count is an
independent supplied carrier size, not an asserted paper-domain choice. -/
def layerCutRawIncidence (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) : RawIncidence where
  atomCount := Fintype.card
    {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer}
  edgeCount := Fintype.card (data.LayerCutEdge layer)
  portCount := Fintype.card (data.LayerPort layer)
  lineCount := Fintype.card (data.ExactLayerLine layer)
  linkCount := linkCount
  atomKind atom := data.incidence.atomKind
    ((data.layerCutAtomEquivIdentity layer).symm atom).1
  edgeForm edge := data.layerCutEdgeForm layer
    ((data.layerCutEdgeEquivIdentity layer).symm edge)
  portEdge port := data.layerCutEdgeEquivIdentity layer
    (data.layerPortCutEdge layer ((data.layerCutPortEquivIdentity layer).symm port))
  portAtom port := data.layerCutAtomEquivIdentity layer
    (data.layerPortAtom layer ((data.layerCutPortEquivIdentity layer).symm port))
  portSide port := data.incidence.portSide
    ((data.layerCutPortEquivIdentity layer).symm port).1
  lineOfEdge edge := data.layerCutLineEquivIdentity layer
    (data.layerCutEdgeLine h layer ((data.layerCutEdgeEquivIdentity layer).symm edge))

@[simp] theorem layerCutRawIncidence_atomCount (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutRawIncidence h layer linkCount).atomCount = Fintype.card
      {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer} := rfl

@[simp] theorem layerCutRawIncidence_edgeCount (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutRawIncidence h layer linkCount).edgeCount =
      Fintype.card (data.LayerCutEdge layer) := rfl

@[simp] theorem layerCutRawIncidence_portCount (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutRawIncidence h layer linkCount).portCount =
      Fintype.card (data.LayerPort layer) := rfl

@[simp] theorem layerCutRawIncidence_lineCount (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutRawIncidence h layer linkCount).lineCount =
      Fintype.card (data.ExactLayerLine layer) := rfl

/-- No zero-link condition is inferred: the raw count is exactly the supplied one. -/
@[simp] theorem layerCutRawIncidence_linkCount (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutRawIncidence h layer linkCount).linkCount = linkCount := rfl

/-- Encoded atoms retain the original atom kind. -/
@[simp] theorem layerCutRawIncidence_atomKind_naming (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer}) :
    (data.layerCutRawIncidence h layer linkCount).atomKind
        (data.layerCutAtomEquivIdentity layer atom) = data.incidence.atomKind atom.1 := by
  simp [layerCutRawIncidence]

/-- Encoded edges retain the complete proved source-determined layer form. -/
@[simp] theorem layerCutRawIncidence_edgeForm_naming (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (edge : data.LayerCutEdge layer) :
    (data.layerCutRawIncidence h layer linkCount).edgeForm
        (data.layerCutEdgeEquivIdentity layer edge) = data.layerCutEdgeForm layer edge := by
  simp [layerCutRawIncidence]

/-- The port-to-edge square commutes through the actual carrier equivalences. -/
@[simp] theorem layerCutRawIncidence_portEdge_naming (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (port : data.LayerPort layer) :
    (data.layerCutRawIncidence h layer linkCount).portEdge
        (data.layerCutPortEquivIdentity layer port) =
      data.layerCutEdgeEquivIdentity layer (data.layerPortCutEdge layer port) := by
  simp [layerCutRawIncidence]

/-- The port-to-atom square commutes on every actual original layer port. -/
@[simp] theorem layerCutRawIncidence_portAtom_naming (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (port : data.LayerPort layer) :
    (data.layerCutRawIncidence h layer linkCount).portAtom
        (data.layerCutPortEquivIdentity layer port) =
      data.layerCutAtomEquivIdentity layer (data.layerPortAtom layer port) := by
  simp [layerCutRawIncidence]

/-- Local top/bottom side is unchanged for every encoded original port. -/
@[simp] theorem layerCutRawIncidence_portSide_naming (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (port : data.LayerPort layer) :
    (data.layerCutRawIncidence h layer linkCount).portSide
        (data.layerCutPortEquivIdentity layer port) = data.incidence.portSide port.1 := by
  simp [layerCutRawIncidence]

/-- Every encoded edge keeps its actual occurring-line owner. -/
@[simp] theorem layerCutRawIncidence_lineOfEdge_naming (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (edge : data.LayerCutEdge layer) :
    (data.layerCutRawIncidence h layer linkCount).lineOfEdge
        (data.layerCutEdgeEquivIdentity layer edge) =
      data.layerCutLineEquivIdentity layer (data.layerCutEdgeLine h layer edge) := by
  simp [layerCutRawIncidence]

end

end Boltzmann.Molecule.MoleculeData
