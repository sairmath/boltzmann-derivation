module

public import Boltzmann.HardSphere.Proposition72FullLayerGraphDecoding

/-!
# Complete primitive carriers when every atom belongs to the selected layer

The actual complete layer-code decoder acts on all atoms, ports and bonds
when the selected layer contains every original atom. This is the case for
the already constructed temporal one-layer cuts. The original edge forms
are read from that actual input molecule, so using this file on a cut reads
the cut's true end forms rather than the uncut molecule's crossing bonds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

/-- All original atoms as members of the actual selected layer. -/
def proposition72AllLayerAtomEquiv (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    (allAtoms : ∀ atom, atom ∈ M.data.layers.atomsAt layer) :
    M.data.incidence.Atom ≃ M.data.incidence.AtomIn (M.data.layers.atomsAt layer) :=
  (Equiv.subtypeUnivEquiv allAtoms).symm

/-- All original ports, with their exact original atom ownership retained. -/
def proposition72AllLayerPortEquiv (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    (allAtoms : ∀ atom, atom ∈ M.data.layers.atomsAt layer) :
    M.data.incidence.Port ≃ Proposition72LayerPort M layer where
  toFun port := ⟨⟨M.data.incidence.portAtom port, allAtoms _⟩,
    ⟨port, (M.data.incidence.mem_portsAtAtom _ _).mpr rfl⟩⟩
  invFun port := port.2.1
  left_inv _ := rfl
  right_inv _ := proposition72LayerPort_raw_injective M layer rfl

/-- Every original bond belongs to the full layer because both of its
original endpoint atoms belong to that layer. -/
def proposition72AllLayerBondEquiv (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    (allAtoms : ∀ atom, atom ∈ M.data.layers.atomsAt layer) :
    M.data.incidence.BondEdge ≃
      M.data.incidence.BondIn M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) :=
  (Equiv.subtypeUnivEquiv (fun bond =>
    (M.data.incidence.mem_bondsWithin M.wellFormed.bondOrientation
      (M.data.layers.atomsAt layer) bond).mpr ⟨allAtoms _, allAtoms _⟩)).symm

variable (M N : LabeledMolecule)
variable (layerM : AtomLayer M.data.layers.bounds) (layerN : AtomLayer N.data.layers.bounds)
variable (allM : ∀ atom, atom ∈ M.data.layers.atomsAt layerM)
variable (allN : ∀ atom, atom ∈ N.data.layers.atomsAt layerN)
variable (same : proposition72ActualSizedExtraBondCode M layerM =
  proposition72ActualSizedExtraBondCode N layerN)

private abbrev coloredSame := proposition72ExtraCode_colored_eq M N layerM layerN same
private abbrev forestIso :=
  (proposition72ActualDecoratedLayerForestIsoOfCodeEq M N layerM layerN
    (coloredSame M N layerM layerN same)).1

/-- The actual code decodes every original atom of the one-layer input. -/
def proposition72SingleLayerAtomEquiv : M.data.incidence.Atom ≃ N.data.incidence.Atom :=
  (proposition72AllLayerAtomEquiv M layerM allM).trans
    ((forestIso M N layerM layerN same).vertexEquiv.trans
      (proposition72AllLayerAtomEquiv N layerN allN).symm)

/-- The actual code decodes every original port of the one-layer input. -/
def proposition72SingleLayerPortEquiv : M.data.incidence.Port ≃ N.data.incidence.Port :=
  (proposition72AllLayerPortEquiv M layerM allM).trans
    ((proposition72DecoratedLayerPortEquiv M N layerM layerN
      (coloredSame M N layerM layerN same)).trans
      (proposition72AllLayerPortEquiv N layerN allN).symm)

/-- The actual code decodes all original bond identities of this input. -/
def proposition72SingleLayerBondEquiv : M.data.incidence.BondEdge ≃ N.data.incidence.BondEdge :=
  (proposition72AllLayerBondEquiv M layerM allM).trans
    ((proposition72FullLayerBondEquiv M N layerM layerN same).trans
      (proposition72AllLayerBondEquiv N layerN allN).symm)

/-- The decoded global port has precisely the decoded original atom. -/
theorem proposition72SingleLayerPortEquiv_atom (port : M.data.incidence.Port) :
    N.data.incidence.portAtom (proposition72SingleLayerPortEquiv M N layerM layerN allM allN same port) =
      proposition72SingleLayerAtomEquiv M N layerM layerN allM allN same (M.data.incidence.portAtom port) :=
  (N.data.incidence.mem_portsAtAtom _ _).mp
    (proposition72DecoratedLayerPortEquiv M N layerM layerN
      (coloredSame M N layerM layerN same) (proposition72AllLayerPortEquiv M layerM allM port)).2.2

/-- Both physical port sides are read from the actual input decoration. -/
theorem proposition72SingleLayerPortEquiv_side (port : M.data.incidence.Port) :
    N.data.incidence.portSide (proposition72SingleLayerPortEquiv M N layerM layerN allM allN same port) =
      M.data.incidence.portSide port :=
  proposition72DecoratedLayerPortEquiv_side M N layerM layerN
    (coloredSame M N layerM layerN same) (proposition72AllLayerPortEquiv M layerM allM port)

/-- Fixed/free end status and bond status of the actual input are retained. -/
theorem proposition72SingleLayerPortEquiv_edgeForm (port : M.data.incidence.Port) :
    N.data.incidence.edgeForm (N.data.incidence.portEdge
        (proposition72SingleLayerPortEquiv M N layerM layerN allM allN same port)) =
      M.data.incidence.edgeForm (M.data.incidence.portEdge port) :=
  proposition72DecoratedLayerPortEquiv_edgeForm M N layerM layerN
    (coloredSame M N layerM layerN same) (proposition72AllLayerPortEquiv M layerM allM port)

/-- All actual bonds have exact port incidence under the global maps. -/
theorem proposition72SingleLayerBondPort_edge_iff (edge : M.data.incidence.BondEdge)
    (port : M.data.incidence.Port) :
    N.data.incidence.portEdge (proposition72SingleLayerPortEquiv M N layerM layerN allM allN same port) =
        (proposition72SingleLayerBondEquiv M N layerM layerN allM allN same edge).1 ↔
      M.data.incidence.portEdge port = edge.1 :=
  proposition72FullLayerBondPort_edge_iff M N layerM layerN same
    (proposition72AllLayerBondEquiv M layerM allM edge)
    (proposition72AllLayerPortEquiv M layerM allM port)

/-- Same-line pairing at a single original atom follows from the actual
decoration, independently of any global line equivalence. -/
theorem proposition72SingleLayerPortEquiv_sameLineAtAtom
    (first second : M.data.incidence.Port)
    (atSameAtom : M.data.incidence.portAtom first = M.data.incidence.portAtom second) :
    N.data.incidence.lineOfEdge (N.data.incidence.portEdge
        (proposition72SingleLayerPortEquiv M N layerM layerN allM allN same first)) =
        N.data.incidence.lineOfEdge (N.data.incidence.portEdge
          (proposition72SingleLayerPortEquiv M N layerM layerN allM allN same second)) ↔
      M.data.incidence.lineOfEdge (M.data.incidence.portEdge first) =
        M.data.incidence.lineOfEdge (M.data.incidence.portEdge second) := by
  let atom : M.data.incidence.AtomIn (M.data.layers.atomsAt layerM) :=
    ⟨M.data.incidence.portAtom first, allM _⟩
  let firstAt : M.data.incidence.portsAtAtom atom.1 :=
    ⟨first, (M.data.incidence.mem_portsAtAtom _ _).mpr rfl⟩
  let secondAt : M.data.incidence.portsAtAtom atom.1 :=
    ⟨second, (M.data.incidence.mem_portsAtAtom _ _).mpr atSameAtom.symm⟩
  have secondRecord : proposition72AllLayerPortEquiv M layerM allM second =
      (⟨atom, secondAt⟩ : Proposition72LayerPort M layerM) :=
    proposition72LayerPort_raw_injective M layerM rfl
  have paired := proposition72DecoratedLayerPortEquiv_sameLine M N layerM layerN
    (coloredSame M N layerM layerN same) atom firstAt secondAt
  change N.data.incidence.lineOfEdge (N.data.incidence.portEdge
      (proposition72DecoratedLayerPortEquiv M N layerM layerN
        (coloredSame M N layerM layerN same) ⟨atom, firstAt⟩).2.1) =
    N.data.incidence.lineOfEdge (N.data.incidence.portEdge
      (proposition72DecoratedLayerPortEquiv M N layerM layerN
        (coloredSame M N layerM layerN same)
        (proposition72AllLayerPortEquiv M layerM allM second)).2.1) ↔ _
  rw [secondRecord]
  exact paired

end
end Boltzmann.HardSphere
