module

public import Boltzmann.HardSphere.Proposition72ActualShapePortCoordinates
public import Boltzmann.Combinatorics.RankedForestColoredIncidenceReadback

/-!
# Original local port transport produced by equal decorated layer codes

Source: Proposition 7.2, proof part 2. The actual decoded atom equivalence
and the original four-port enumerations construct a complete port
equivalence. The original port sides, bond/fixed/free end forms and local
particle-line pairing relation are proved invariant from the actual
decoration readback. These laws are not extra premises on a chosen map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

/-- Naming and reading one actual atom port returns the original identity. -/
theorem proposition72AtomPort_readback (M : LabeledMolecule) (atom : M.data.incidence.Atom)
    (port : M.data.incidence.portsAtAtom atom) :
    proposition72AtomPort M atom (proposition72AtomPortEquiv M atom port) = port.1 :=
  congrArg Subtype.val ((proposition72AtomPortEquiv M atom).symm_apply_apply port)

variable (M N : LabeledMolecule)
variable (layerM : AtomLayer M.data.layers.bounds) (layerN : AtomLayer N.data.layers.bounds)
variable (same : proposition72ActualDecoratedLayerForestCode M layerM =
  proposition72ActualDecoratedLayerForestCode N layerN)

private abbrev decoded := proposition72ActualDecoratedLayerForestIsoOfCodeEq M N layerM layerN same

/-- The produced atom equivalence and the original local port names recover
every original layer port, in both directions. -/
def proposition72DecoratedLayerPortEquiv :
    Proposition72LayerPort M layerM ≃ Proposition72LayerPort N layerN :=
  Equiv.sigmaCongr (decoded M N layerM layerN same).1.vertexEquiv (fun atom =>
    (proposition72AtomPortEquiv M atom.1).trans
      (proposition72AtomPortEquiv N ((decoded M N layerM layerN same).1.vertexEquiv atom).1).symm)

/-- The mapped port belongs to the actual decoded atom. -/
theorem proposition72DecoratedLayerPortEquiv_atom (port : Proposition72LayerPort M layerM) :
    (proposition72DecoratedLayerPortEquiv M N layerM layerN same port).1 =
      (decoded M N layerM layerN same).1.vertexEquiv port.1 := rfl

/-- The mapped original port uses precisely the same local slot. -/
theorem proposition72DecoratedLayerPortEquiv_port (port : Proposition72LayerPort M layerM) :
    (proposition72DecoratedLayerPortEquiv M N layerM layerN same port).2.1 =
      proposition72AtomPort N ((decoded M N layerM layerN same).1.vertexEquiv port.1).1
        (proposition72AtomPortEquiv M port.1.1 port.2) := rfl

/-- The complete decoded decoration preserves the original C/O atom kind. -/
theorem proposition72DecoratedLayerPortEquiv_kind
    (atom : M.data.incidence.AtomIn (M.data.layers.atomsAt layerM)) :
    N.data.incidence.atomKind ((decoded M N layerM layerN same).1.vertexEquiv atom).1 =
      M.data.incidence.atomKind atom.1 := by
  have code := congrArg Prod.fst ((decoded M N layerM layerN same).2 atom)
  have kind : N.data.incidence.atomKind ((decoded M N layerM layerN same).1.vertexEquiv atom).1 = .C ↔
      M.data.incidence.atomKind atom.1 = .C := by
    rw [← proposition72ActualAtomDecoration_kind N layerN,
      ← proposition72ActualAtomDecoration_kind M layerM, code]
  cases source : M.data.incidence.atomKind atom.1 <;>
    cases target : N.data.incidence.atomKind ((decoded M N layerM layerN same).1.vertexEquiv atom).1 <;>
      simp_all

/-- Every original local top/bottom side is preserved. -/
theorem proposition72DecoratedLayerPortEquiv_side (port : Proposition72LayerPort M layerM) :
    N.data.incidence.portSide (proposition72DecoratedLayerPortEquiv M N layerM layerN same port).2.1 =
      M.data.incidence.portSide port.2.1 := by
  let slot := proposition72AtomPortEquiv M port.1.1 port.2
  have code := congrFun (congrArg (fun decoration : Proposition72AtomDecoration => decoration.2.1)
    ((decoded M N layerM layerN same).2 port.1)) slot
  have sides : N.data.incidence.portSide
        (proposition72AtomPort N ((decoded M N layerM layerN same).1.vertexEquiv port.1).1 slot) = .top ↔
      M.data.incidence.portSide port.2.1 = .top := by
    rw [← proposition72ActualAtomDecoration_side N layerN, code,
      proposition72ActualAtomDecoration_side M layerM, proposition72AtomPort_readback]
  rw [proposition72DecoratedLayerPortEquiv_port]
  change N.data.incidence.portSide
    (proposition72AtomPort N ((decoded M N layerM layerN same).1.vertexEquiv port.1).1 slot) = _
  cases source : M.data.incidence.portSide port.2.1 <;>
    cases target : N.data.incidence.portSide
      (proposition72AtomPort N ((decoded M N layerM layerN same).1.vertexEquiv port.1).1 slot) <;>
      simp_all

/-- The original bond/end form, including fixed/free status, is preserved. -/
theorem proposition72DecoratedLayerPortEquiv_edgeForm (port : Proposition72LayerPort M layerM) :
    N.data.incidence.edgeForm
        (N.data.incidence.portEdge (proposition72DecoratedLayerPortEquiv M N layerM layerN same port).2.1) =
      M.data.incidence.edgeForm (M.data.incidence.portEdge port.2.1) := by
  let slot := proposition72AtomPortEquiv M port.1.1 port.2
  have code := congrFun (congrArg (fun decoration : Proposition72AtomDecoration => decoration.2.2.1)
    ((decoded M N layerM layerN same).2 port.1)) slot
  have forms := (proposition72ActualAtomDecoration_edgeForm_iff N M layerN layerM
    ((decoded M N layerM layerN same).1.vertexEquiv port.1) port.1 slot slot).mp code
  rw [proposition72DecoratedLayerPortEquiv_port]
  simpa only [slot, proposition72AtomPort_readback] using forms

/-- The original local particle-line pairing relation is preserved and
reflected, without retaining arbitrary raw numerical line labels. -/
theorem proposition72DecoratedLayerPortEquiv_sameLine
    (atom : M.data.incidence.AtomIn (M.data.layers.atomsAt layerM))
    (first second : M.data.incidence.portsAtAtom atom.1) :
    N.data.incidence.lineOfEdge (N.data.incidence.portEdge
        (proposition72DecoratedLayerPortEquiv M N layerM layerN same ⟨atom, first⟩).2.1) =
      N.data.incidence.lineOfEdge (N.data.incidence.portEdge
        (proposition72DecoratedLayerPortEquiv M N layerM layerN same ⟨atom, second⟩).2.1) ↔
      M.data.incidence.lineOfEdge (M.data.incidence.portEdge first.1) =
        M.data.incidence.lineOfEdge (M.data.incidence.portEdge second.1) := by
  let firstSlot := proposition72AtomPortEquiv M atom.1 first
  let secondSlot := proposition72AtomPortEquiv M atom.1 second
  have code := congrFun (congrFun
    (congrArg (fun decoration : Proposition72AtomDecoration => decoration.2.2.2.2)
      ((decoded M N layerM layerN same).2 atom)) firstSlot) secondSlot
  rw [proposition72DecoratedLayerPortEquiv_port, proposition72DecoratedLayerPortEquiv_port]
  rw [← proposition72ActualAtomDecoration_sameLine N layerN]
  change (proposition72ActualAtomDecoration N layerN
    ((decoded M N layerM layerN same).1.vertexEquiv atom)).2.2.2.2 firstSlot secondSlot = true ↔ _
  rw [code, proposition72ActualAtomDecoration_sameLine M layerM]
  simp only [firstSlot, secondSlot, proposition72AtomPort_readback]

end
end Boltzmann.HardSphere
