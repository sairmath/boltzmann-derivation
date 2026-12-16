module

public import Boltzmann.HardSphere.Section15ExceptionalSequence
public import Boltzmann.Molecule.Section15RootPadding

/-!
# Actual exceptional terminal sequence

Source: (5.96), (5.100), and Definition 3.20(4). Insert the actual padded
terminal above the supplied original regular lower representatives. The
terminal is never asserted regular; in particular no omitted terminal
Clause B or terminal component-root condition is silently reinstated.
This is a genuine structural sequence, not yet a merged representative or
an indicator/physical-realizability assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
noncomputable section
open Classical Boltzmann.Molecule

section ExceptionalConstructor

variable {parameters : Proposition325Parameters}
  (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ)
  (roots : CumulantLayerIndex ell.1 → Finset ℕ)
  (terminalRoot : roots (section15StructuralTerminalIndex ell.1) = H)
  (lower : ∀ (k : PositiveCumulantLayerIndex ell.1), k.1 < ell.1 →
    Definition57ExactFAtRoot
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell k))
      k.1 (roots (equation587CurrentRootIndex k)))
  (lowerDescends : ∀ (k : PositiveCumulantLayerIndex ell.1) (before : k.1 < ell.1),
    Definition514RootDescendsIntoLabels (lower k before).1
      (roots (equation587PreviousRootIndex k)))
  (terminal : LabeledMolecule)
  (terminalLayer : Definition57IsSingleLayerAt ell.1 terminal)
  (terminalLabels : terminal.labels.rootLabelSet terminal.data.layers = H)
  (terminalPrevious : roots (equation587PreviousRootIndex
    (equation587TerminalPositiveLayer ell)) ⊆ terminal.labels.labelSet)

/-- Insert the actual terminal piece. Only the STRICTLY lower pieces are
required to belong to the original regular classes. -/
def section15ExceptionalPiece (k : PositiveCumulantLayerIndex ell.1) :
    Section15StructuralPiece k.1 (roots (equation587CurrentRootIndex k)) := by
  by_cases before : k.1 < ell.1
  · exact ⟨(lower k before).1, (lower k before).2.1.2.1,
      definition57ExactFAtRoot_rootLabelSet_eq (lower k before)⟩
  · have terminalIndex : k = equation587TerminalPositiveLayer ell := by
      apply Subtype.ext
      have bounded := (Finset.mem_Icc.mp k.2).2
      change k.1 = ell.1
      omega
    subst k
    exact ⟨terminal, terminalLayer, terminalLabels.trans terminalRoot.symm⟩

theorem section15ExceptionalPiece_lower (k : PositiveCumulantLayerIndex ell.1)
    (before : k.1 < ell.1) :
    (section15ExceptionalPiece ell H roots terminalRoot lower terminal terminalLayer terminalLabels k).1 =
      (lower k before).1 := by
  simp only [section15ExceptionalPiece, dite_eq_left before]

theorem section15ExceptionalPiece_terminal :
    (section15ExceptionalPiece ell H roots terminalRoot lower terminal terminalLayer terminalLabels
      (equation587TerminalPositiveLayer ell)).1 = terminal := by
  simp [section15ExceptionalPiece]

/-- Concrete structural sequence containing every supplied lower
representative and the supplied actual exceptional terminal. No final
representative or regular top predicate is a premise. -/
def section15ExceptionalSequence : Section15StructuralSequence parameters ell H where
  roots := roots
  pieces := section15ExceptionalPiece ell H roots terminalRoot lower terminal terminalLayer terminalLabels
  previousRoot_subset_labelSet k := by
    by_cases before : k.1 < ell.1
    · rw [section15ExceptionalPiece_lower ell H roots terminalRoot lower terminal terminalLayer
        terminalLabels k before]
      exact (lowerDescends k before).1
    · have terminalIndex : k = equation587TerminalPositiveLayer ell := by
        apply Subtype.ext
        have bounded := (Finset.mem_Icc.mp k.2).2
        change k.1 = ell.1
        omega
      subst k
      rw [section15ExceptionalPiece_terminal]
      exact terminalPrevious
  terminalRoot_eq := terminalRoot

theorem section15ExceptionalSequence_piece_lower (k : PositiveCumulantLayerIndex ell.1)
    (before : k.1 < ell.1) :
    ((section15ExceptionalSequence ell H roots terminalRoot lower lowerDescends terminal terminalLayer
      terminalLabels terminalPrevious).pieces k).1 = (lower k before).1 :=
  section15ExceptionalPiece_lower ell H roots terminalRoot lower terminal terminalLayer terminalLabels k before

/-- The original, unmodified regular qualification is recovered at each
strictly lower position. There is deliberately no analogous top theorem. -/
theorem section15ExceptionalSequence_lower_regular (k : PositiveCumulantLayerIndex ell.1)
    (before : k.1 < ell.1) :
    Definition57ExactIsFRepresentativeAtRoot
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell k))
      k.1 (roots (equation587CurrentRootIndex k))
      (((section15ExceptionalSequence ell H roots terminalRoot lower lowerDescends terminal terminalLayer
        terminalLabels terminalPrevious).pieces k).1) := by
  rw [section15ExceptionalSequence_piece_lower ell H roots terminalRoot lower lowerDescends
    terminal terminalLayer terminalLabels terminalPrevious k before]
  exact (lower k before).2

theorem section15ExceptionalSequence_piece_terminal :
    ((section15ExceptionalSequence ell H roots terminalRoot lower lowerDescends terminal terminalLayer
      terminalLabels terminalPrevious).pieces (equation587TerminalPositiveLayer ell)).1 = terminal :=
  section15ExceptionalPiece_terminal ell H roots terminalRoot lower terminal terminalLayer terminalLabels

theorem section15ExceptionalSequence_lower_descends (k : PositiveCumulantLayerIndex ell.1)
    (before : k.1 < ell.1) :
    Definition514RootDescendsIntoLabels
      (((section15ExceptionalSequence ell H roots terminalRoot lower lowerDescends terminal terminalLayer
        terminalLabels terminalPrevious).pieces k).1)
      (roots (equation587PreviousRootIndex k)) := by
  rw [section15ExceptionalSequence_piece_lower ell H roots terminalRoot lower lowerDescends
    terminal terminalLayer terminalLabels terminalPrevious k before]
  exact lowerDescends k before

end ExceptionalConstructor

/-- Insert the actual root-padded molecule, with its proved layer and
literal root set. `previous` is only the genuine adjacent label inclusion;
it is not a terminal root-presence, cap, indicator or representative claim. -/
def section15ExceptionalSequence_rootPadding
    {parameters : Proposition325Parameters}
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ)
    (roots : CumulantLayerIndex ell.1 → Finset ℕ)
    (terminalRoot : roots (section15StructuralTerminalIndex ell.1) = H)
    (lower : ∀ (k : PositiveCumulantLayerIndex ell.1), k.1 < ell.1 →
      Definition57ExactFAtRoot
        (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell k))
        k.1 (roots (equation587CurrentRootIndex k)))
    (lowerDescends : ∀ (k : PositiveCumulantLayerIndex ell.1) (before : k.1 < ell.1),
      Definition514RootDescendsIntoLabels (lower k before).1
        (roots (equation587PreviousRootIndex k)))
    (component : LabeledMolecule) (noLinks : component.data.incidence.linkCount = 0)
    (previous : roots (equation587PreviousRootIndex (equation587TerminalPositiveLayer ell)) ⊆
      H ∪ component.labels.labelSet) : Section15StructuralSequence parameters ell H :=
  section15ExceptionalSequence ell H roots terminalRoot lower lowerDescends
    (section15RootPadding component ell.1 H noLinks) ⟨rfl, rfl⟩
    (section15RootPadding_rootLabelSet component ell.1 H noLinks)
    (by simpa only [section15RootPadding_labelSet] using previous)

end
end Boltzmann.HardSphere
