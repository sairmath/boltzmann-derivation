module

public import Boltzmann.HardSphere.Equation587ExactRegularRepresentativeSequence

/-!
# Structural sequences for the exceptional terminal splice

Source: the merge following (5.88), (5.100), and Definition 3.20(4).
This carrier retains the original parameter, positive layer and literal root
indices. It requires actual well-formed labeled pieces and exact adjacent
root-label inclusion, but deliberately imposes no regular cap or component
root-presence condition on the exceptional terminal. The old regular
sequence is unchanged and forgets to this carrier on identical piece data.
This file constructs only structural input and genuine adjacent interfaces;
it does not assert the final truncation representative or physical support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
noncomputable section
open Classical Boltzmann.Molecule

/-- A structural piece keeps the complete actual labeled molecule; only
its literal layer and root labels are qualified. -/
abbrev Section15StructuralPiece (layer : ℕ) (H : Finset ℕ) :=
  {M : LabeledMolecule // Definition57IsSingleLayerAt layer M ∧
    M.labels.rootLabelSet M.data.layers = H}

/-- The terminal root index is still the literal integer ell, also when
there are no positive layers. The applications have positive ell. -/
def section15StructuralTerminalIndex (ell : ℕ) : CumulantLayerIndex ell :=
  ⟨ell, Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩⟩

/-- Exactly the structural input of the actual gluing algorithm. No
component-root or cap condition is imposed on the terminal piece. -/
structure Section15StructuralSequence (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) where
  roots : CumulantLayerIndex ell.1 → Finset ℕ
  pieces : ∀ k : PositiveCumulantLayerIndex ell.1,
    Section15StructuralPiece k.1 (roots (equation587CurrentRootIndex k))
  previousRoot_subset_labelSet : ∀ k : PositiveCumulantLayerIndex ell.1,
    roots (equation587PreviousRootIndex k) ⊆ (pieces k).1.labels.labelSet
  terminalRoot_eq : roots (section15StructuralTerminalIndex ell.1) = H

namespace Section15StructuralSequence

def ofRegular {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) :
    Section15StructuralSequence parameters ell H where
  roots := sequence.roots
  pieces k := ⟨(sequence.pieces k).1, (sequence.pieces k).2.1.2.1,
    sequence.piece_rootLabelSet_eq k⟩
  previousRoot_subset_labelSet := sequence.previousRoot_subset_labelSet
  terminalRoot_eq := sequence.terminalRoot_eq

/-- The old fully regular sequence remains unchanged; coercion only forgets
regular qualification, without choosing or replacing any piece. -/
instance regularCoe {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ} :
    CoeOut (Equation587ExactRegularRepresentativeSequence parameters ell H)
      (Section15StructuralSequence parameters ell H) := ⟨ofRegular⟩

theorem ofRegular_piece {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (k : PositiveCumulantLayerIndex ell.1) :
    ((ofRegular sequence).pieces k).1 = (sequence.pieces k).1 := rfl

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Section15StructuralSequence parameters ell H)

theorem piece_singleLayer (k : PositiveCumulantLayerIndex ell.1) :
    Definition57IsSingleLayerAt k.1 (sequence.pieces k).1 := (sequence.pieces k).2.1

theorem piece_rootLabelSet (k : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces k).1.labels.rootLabelSet (sequence.pieces k).1.data.layers =
      sequence.roots (equation587CurrentRootIndex k) := (sequence.pieces k).2.2

/-- The existing genuine label-preserving matching works without a
regularity assertion about the upper piece's connected components. -/
def interfaceLineEquiv (current next : PositiveCumulantLayerIndex ell.1)
    (hnext : current.1 + 1 = next.1) :
    RootLine (sequence.pieces current).1.data.layers ≃
      {line : (sequence.pieces next).1.data.incidence.Line //
        line ∈ (sequence.pieces next).1.labels.linesLabeledBy
          (sequence.roots (equation587CurrentRootIndex current))} :=
  LineLabeling.adjacentInterfaceLineEquiv (sequence.pieces current).1 (sequence.pieces next).1
    (sequence.roots (equation587CurrentRootIndex current)) (sequence.piece_rootLabelSet current)
    (by
      rw [equation587CurrentRootIndex_eq_previousRootIndex_of_succ current next hnext]
      exact sequence.previousRoot_subset_labelSet next)

theorem interfaceLineEquiv_label (current next : PositiveCumulantLayerIndex ell.1)
    (hnext : current.1 + 1 = next.1)
    (line : RootLine (sequence.pieces current).1.data.layers) :
    (sequence.pieces next).1.labels ((sequence.interfaceLineEquiv current next hnext line).1) =
      (sequence.pieces current).1.labels line.1 :=
  LineLabeling.adjacentInterfaceLineEquiv_label _ _ _ _ _ line

/-- The actual end-edge interface is reused, not reconstructed from
cardinalities or an arbitrary same-label bijection. -/
def interfaceEndEquiv (current next : PositiveCumulantLayerIndex ell.1)
    (hnext : current.1 + 1 = next.1) :
    RootTopEnd (sequence.pieces current).1 ≃
      LinesLabeledByBottomEnd (sequence.pieces next).1
        (sequence.roots (equation587CurrentRootIndex current)) :=
  adjacentInterfaceEndEquiv (sequence.pieces current).1 (sequence.pieces next).1
    (sequence.roots (equation587CurrentRootIndex current)) (sequence.piece_rootLabelSet current)
    (by
      rw [equation587CurrentRootIndex_eq_previousRootIndex_of_succ current next hnext]
      exact sequence.previousRoot_subset_labelSet next)

theorem interfaceEndEquiv_owner_label (current next : PositiveCumulantLayerIndex ell.1)
    (hnext : current.1 + 1 = next.1) (edge : RootTopEnd (sequence.pieces current).1) :
    (sequence.pieces next).1.labels ((sequence.pieces next).1.data.incidence.lineOfEdge
      (sequence.interfaceEndEquiv current next hnext edge).1) =
        (sequence.pieces current).1.labels ((sequence.pieces current).1.data.incidence.lineOfEdge edge.1) :=
  adjacentInterfaceEndEquiv_owner_label _ _ _ _ _ edge

end Section15StructuralSequence

end
end Boltzmann.HardSphere
