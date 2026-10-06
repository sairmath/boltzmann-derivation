module

public import Boltzmann.Molecule.ExactDefinition320

/-!
# Literal atom and port fibers of one physical layer

The atoms are the existing literal `atomsAt` subtype. A layer port is an
original port whose original atom belongs to the chosen layer. Restricting
the atom map does not discard any port at a retained atom, on either side.
The explicit fiber equivalences below therefore transport the pointwise
two-top-port and two-bottom-port laws of Definition 3.1 without inferring
pointwise information from an aggregate identity.

Every retained port also owns a literal line occurring in the chosen layer,
by the original atom-lifespan condition. No edge splitting, synthetic end,
standalone cut molecule, or reverse equation-(5.88) construction is claimed.
-/

@[expose] public section

/-!
Source: Definitions 3.1 and 3.18--3.20, printed pages 25--27 and
31--32, and the layer merge preceding (5.88), pages 57--58 with Figure 11,
of the locked arXiv:2408.07818v3 paper. This is an exact structural helper;
it does not assert a standalone cut molecule or the full (5.88) identity.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace MoleculeData

noncomputable section

/-- Original ports incident to an atom of the selected physical layer. -/
abbrev LayerPort (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :=
  {port : data.incidence.Port //
    data.layers.atomLayer (data.incidence.portAtom port) = layer}

/-- Restriction of the original atom map to the literal layer carriers. -/
def layerPortAtom (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (port : data.LayerPort layer) :
    {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer} :=
  ⟨data.incidence.portAtom port.1,
    (data.layers.mem_atomsAt layer _).mpr port.2⟩

/-- The restricted atom map preserves the original raw atom identity. -/
@[simp] theorem layerPortAtom_val (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (port : data.LayerPort layer) :
    (data.layerPortAtom layer port).1 = data.incidence.portAtom port.1 := rfl

/-- Forgetting only the layer proof identifies the entire port fiber at
each actual layer atom with its entire original port fiber. -/
def layerPortAtomFiberEquiv (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer}) :
    {port : data.LayerPort layer //
      data.layerPortAtom layer port = atom} ≃
      {port : data.incidence.Port // port ∈ data.incidence.portsAtAtom atom.1} where
  toFun port := ⟨port.1.1,
    (data.incidence.mem_portsAtAtom atom.1 _).mpr
      (congrArg Subtype.val port.2)⟩
  invFun port := by
    have hatom := (data.incidence.mem_portsAtAtom atom.1 port.1).mp port.2
    have hlayer : data.layers.atomLayer (data.incidence.portAtom port.1) = layer := by
      rw [hatom]
      exact (data.layers.mem_atomsAt layer atom.1).mp atom.2
    exact ⟨⟨port.1, hlayer⟩, Subtype.ext hatom⟩
  left_inv port := by
    apply Subtype.ext
    exact Subtype.ext rfl
  right_inv port := Subtype.ext rfl

/-- The full port-fiber equivalence is identity on actual raw ports. -/
@[simp] theorem layerPortAtomFiberEquiv_val (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer})
    (port : {port : data.LayerPort layer //
      data.layerPortAtom layer port = atom}) :
    (data.layerPortAtomFiberEquiv layer atom port).1 = port.1.1 := rfl

/-- The inverse full fiber equivalence also preserves raw port identity. -/
@[simp] theorem layerPortAtomFiberEquiv_symm_val (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer})
    (port : {port : data.incidence.Port //
      port ∈ data.incidence.portsAtAtom atom.1}) :
    ((data.layerPortAtomFiberEquiv layer atom).symm port).1.1 = port.1 := rfl

/-- The same literal restriction retains the entire port fiber at a fixed
atom and fixed side; no choice of a branch port is made. -/
def layerPortAtomSideFiberEquiv (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer})
    (side : Side) :
    {port : data.LayerPort layer //
      data.layerPortAtom layer port = atom ∧
        data.incidence.portSide port.1 = side} ≃
      {port : data.incidence.Port //
        port ∈ data.incidence.portsAtAtomOnSide atom.1 side} where
  toFun port := ⟨port.1.1,
    (data.incidence.mem_portsAtAtomOnSide atom.1 side _).mpr
      ⟨congrArg Subtype.val port.2.1, port.2.2⟩⟩
  invFun port := by
    have hatom := (data.incidence.mem_portsAtAtomOnSide atom.1 side port.1).mp port.2
    have hlayer : data.layers.atomLayer (data.incidence.portAtom port.1) = layer := by
      rw [hatom.1]
      exact (data.layers.mem_atomsAt layer atom.1).mp atom.2
    exact ⟨⟨port.1, hlayer⟩, Subtype.ext hatom.1, hatom.2⟩
  left_inv port := by
    apply Subtype.ext
    exact Subtype.ext rfl
  right_inv port := Subtype.ext rfl

/-- The side-resolved fiber equivalence preserves raw port identity. -/
@[simp] theorem layerPortAtomSideFiberEquiv_val (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer})
    (side : Side)
    (port : {port : data.LayerPort layer //
      data.layerPortAtom layer port = atom ∧
        data.incidence.portSide port.1 = side}) :
    (data.layerPortAtomSideFiberEquiv layer atom side port).1 = port.1.1 := rfl

/-- Inverse side-resolved transport also preserves raw port identity. -/
@[simp] theorem layerPortAtomSideFiberEquiv_symm_val (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer})
    (side : Side)
    (port : {port : data.incidence.Port //
      port ∈ data.incidence.portsAtAtomOnSide atom.1 side}) :
    ((data.layerPortAtomSideFiberEquiv layer atom side).symm port).1.1 =
      port.1 := rfl

/-- Pointwise full port cardinality follows from the literal fiber equivalence. -/
theorem card_layerPortAtomFiber (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer}) :
    Fintype.card {port : data.LayerPort layer //
      data.layerPortAtom layer port = atom} =
      (data.incidence.portsAtAtom atom.1).card := by
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (data.layerPortAtomFiberEquiv layer atom)

/-- Pointwise side-resolved cardinality follows from its literal fiber
equivalence, independently of any molecule well-formedness premise. -/
theorem card_layerPortAtomSideFiber (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer})
    (side : Side) :
    Fintype.card {port : data.LayerPort layer //
      data.layerPortAtom layer port = atom ∧
        data.incidence.portSide port.1 = side} =
      (data.incidence.portsAtAtomOnSide atom.1 side).card := by
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (data.layerPortAtomSideFiberEquiv layer atom side)

/-- Each retained atom has exactly two retained top ports, using the
original law for that same atom rather than a total port count. -/
theorem card_layerPortAtomTopFiber (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer}) :
    Fintype.card {port : data.LayerPort layer //
      data.layerPortAtom layer port = atom ∧
        data.incidence.portSide port.1 = .top} = 2 := by
  rw [data.card_layerPortAtomSideFiber layer atom .top]
  exact h.atomsHaveTwoTopPorts atom.1

/-- Each retained atom has exactly two retained bottom ports, using the
original law for that same atom. -/
theorem card_layerPortAtomBottomFiber (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer}) :
    Fintype.card {port : data.LayerPort layer //
      data.layerPortAtom layer port = atom ∧
        data.incidence.portSide port.1 = .bottom} = 2 := by
  rw [data.card_layerPortAtomSideFiber layer atom .bottom]
  exact h.atomsHaveTwoBottomPorts atom.1

/-- A retained port owns the original particle line, which occurs in the
selected layer by the original atom-lifespan condition. -/
def layerPortLine (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (port : data.LayerPort layer) :
    data.ExactLayerLine layer :=
  data.exactLayerLineOfAtomOnLine h layer (data.incidence.portAtom port.1)
    port.2 (data.incidence.lineOfEdge (data.incidence.portEdge port.1))
    ⟨port.1, rfl, rfl⟩

/-- Restricting a port's owner to the layer does not rename its raw line. -/
@[simp] theorem layerPortLine_val (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (port : data.LayerPort layer) :
    (data.layerPortLine h layer port).1 =
      data.incidence.lineOfEdge (data.incidence.portEdge port.1) := rfl

/-- The layer port remains an actual incidence between its restricted atom
and its restricted occurring line. -/
theorem layerPortAtom_on_line (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (port : data.LayerPort layer) :
    data.incidence.AtomOnLine (data.layerPortAtom layer port).1
      (data.layerPortLine h layer port).1 :=
  ⟨port.1, rfl, rfl⟩

end

end MoleculeData

end Boltzmann.Molecule
