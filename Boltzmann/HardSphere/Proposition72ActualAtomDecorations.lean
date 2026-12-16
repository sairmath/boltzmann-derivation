module

public import Boltzmann.HardSphere.Proposition72ActualForestAddresses
public import Boltzmann.Combinatorics.SlotForestShapeCounting

/-!
# Finite decorations read from every original atom and its four ports

Source: Proposition 7.2, proof part 2. The decoration records the original
C/O kind, all four port sides and edge forms (including fixed/free ends),
the port of any incoming selected forest edge, and the complete equality
relation of the four original particle-line owners. All fields are read
from the original incidence data. The ambient decoration carrier has a
constant size, independent of particle labels, atom count and layer count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

/-- The same naming of the complete actual four-port fiber that supplies
the existing child slots. It retains the original port identities. -/
def proposition72AtomPortEquiv (M : LabeledMolecule) (atom : M.data.incidence.Atom) :
    M.data.incidence.portsAtAtom atom ≃ Fin 4 :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, M.data.incidence.card_portsAtAtom
      M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts])

/-- The complete original port at the displayed local slot. -/
def proposition72AtomPort (M : LabeledMolecule) (atom : M.data.incidence.Atom)
    (slot : Fin 4) : M.data.incidence.Port :=
  ((proposition72AtomPortEquiv M atom).symm slot).1

/-- Existing forest child slots use precisely these original port names. -/
theorem proposition72LayerForestChildSlots_port (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (atom : M.data.incidence.AtomIn (M.data.layers.atomsAt layer))
    (edge : Proposition72LayerForestChildEdges M layer atom) :
    proposition72AtomPortEquiv M atom.1 (proposition72LayerForestChildPortEmbedding M layer atom edge) =
      proposition72LayerForestChildSlots M layer atom edge := rfl

private def edgeFormName : EdgeForm → Fin 4
  | .bond => 0
  | .nonemptyEnd .free => 1
  | .nonemptyEnd .fixed => 2
  | .emptyEnd => 3

private theorem edgeFormName_injective : Function.Injective edgeFormName := by
  intro first second same
  cases first with
  | bond =>
    cases second with
    | bond => rfl
    | emptyEnd => simp [edgeFormName] at same
    | nonemptyEnd status => cases status <;> simp [edgeFormName] at same
  | emptyEnd =>
    cases second with
    | emptyEnd => rfl
    | bond => simp [edgeFormName] at same
    | nonemptyEnd status => cases status <;> simp [edgeFormName] at same
  | nonemptyEnd firstStatus =>
    cases second with
    | bond => cases firstStatus <;> simp_all [edgeFormName]
    | emptyEnd => cases firstStatus <;> simp_all [edgeFormName]
    | nonemptyEnd secondStatus => cases firstStatus <;> cases secondStatus <;> simp_all [edgeFormName]

private abbrev graph (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :=
  M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
    (M.data.layers.atomsAt layer)

private abbrev ForestEdge (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :=
  {edge : M.data.incidence.BondIn M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) //
    edge ∈ (graph M layer).spanningForestEdges}

/-- A C/O bit, four sides, four complete end/bond forms, four incoming
forest-port bits and all sixteen local particle-line equality bits. -/
abbrev Proposition72AtomDecoration :=
  Bool × (Fin 4 → Bool) × (Fin 4 → Fin 4) × (Fin 4 → Bool) × (Fin 4 → Fin 4 → Bool)

/-- The actual complete local decoration; every field comes from the
original atom, port, edge and particle-line identity carriers. -/
def proposition72ActualAtomDecoration (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (atom : M.data.incidence.AtomIn (M.data.layers.atomsAt layer)) :
    Proposition72AtomDecoration :=
  ⟨decide (M.data.incidence.atomKind atom.1 = .C),
    (fun slot => decide (M.data.incidence.portSide (proposition72AtomPort M atom.1 slot) = .top)),
    (fun slot => edgeFormName
      (M.data.incidence.edgeForm (M.data.incidence.portEdge (proposition72AtomPort M atom.1 slot)))),
    (fun slot => decide (∃ edge : ForestEdge M layer,
      (proposition72LayerForestOrientation M layer).edgeChild edge = atom ∧
        M.data.incidence.portEdge (proposition72AtomPort M atom.1 slot) = edge.1.1.1)),
    (fun first second => decide
      (M.data.incidence.lineOfEdge (M.data.incidence.portEdge (proposition72AtomPort M atom.1 first)) =
        M.data.incidence.lineOfEdge (M.data.incidence.portEdge (proposition72AtomPort M atom.1 second))))⟩

/-- The complete ambient local-decoration carrier has a uniform fixed size. -/
theorem proposition72AtomDecoration_card : Nat.card Proposition72AtomDecoration = 2 ^ 33 := by
  simp only [Nat.card_prod, Nat.card_fun]
  norm_num [Nat.card_eq_fintype_card]

/-- The atom-kind field reads the original C/O distinction. -/
theorem proposition72ActualAtomDecoration_kind (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (atom : M.data.incidence.AtomIn (M.data.layers.atomsAt layer)) :
    (proposition72ActualAtomDecoration M layer atom).1 = true ↔ M.data.incidence.atomKind atom.1 = .C := by
  simp only [proposition72ActualAtomDecoration, decide_eq_true_eq]

/-- Every local side bit reads the original port side. -/
theorem proposition72ActualAtomDecoration_side (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (atom : M.data.incidence.AtomIn (M.data.layers.atomsAt layer)) (slot : Fin 4) :
    (proposition72ActualAtomDecoration M layer atom).2.1 slot = true ↔
      M.data.incidence.portSide (proposition72AtomPort M atom.1 slot) = .top := by
  simp only [proposition72ActualAtomDecoration, decide_eq_true_eq]

/-- Equality of edge-form fields is exactly equality of the original forms;
in particular fixed and free ends cannot acquire the same code. -/
theorem proposition72ActualAtomDecoration_edgeForm_iff (M N : LabeledMolecule)
    (layerM : AtomLayer M.data.layers.bounds) (layerN : AtomLayer N.data.layers.bounds)
    (atomM : M.data.incidence.AtomIn (M.data.layers.atomsAt layerM))
    (atomN : N.data.incidence.AtomIn (N.data.layers.atomsAt layerN)) (first second : Fin 4) :
    (proposition72ActualAtomDecoration M layerM atomM).2.2.1 first =
        (proposition72ActualAtomDecoration N layerN atomN).2.2.1 second ↔
      M.data.incidence.edgeForm (M.data.incidence.portEdge (proposition72AtomPort M atomM.1 first)) =
        N.data.incidence.edgeForm (N.data.incidence.portEdge (proposition72AtomPort N atomN.1 second)) :=
  edgeFormName_injective.eq_iff

/-- Each incoming marker names the actual selected incoming edge at that
original port; it is not a freely supplied parent-port witness. -/
theorem proposition72ActualAtomDecoration_incoming (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (atom : M.data.incidence.AtomIn (M.data.layers.atomsAt layer)) (slot : Fin 4) :
    (proposition72ActualAtomDecoration M layer atom).2.2.2.1 slot = true ↔
      ∃ edge : ForestEdge M layer,
        (proposition72LayerForestOrientation M layer).edgeChild edge = atom ∧
          M.data.incidence.portEdge (proposition72AtomPort M atom.1 slot) = edge.1.1.1 := by
  simp only [proposition72ActualAtomDecoration, decide_eq_true_eq]

/-- Local particle-line pairings are recovered without retaining the
arbitrary numerical names of those lines. -/
theorem proposition72ActualAtomDecoration_sameLine (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (atom : M.data.incidence.AtomIn (M.data.layers.atomsAt layer)) (first second : Fin 4) :
    (proposition72ActualAtomDecoration M layer atom).2.2.2.2 first second = true ↔
      M.data.incidence.lineOfEdge (M.data.incidence.portEdge (proposition72AtomPort M atom.1 first)) =
        M.data.incidence.lineOfEdge (M.data.incidence.portEdge (proposition72AtomPort M atom.1 second)) := by
  simp only [proposition72ActualAtomDecoration, decide_eq_true_eq]

end
end Boltzmann.HardSphere
