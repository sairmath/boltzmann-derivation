module

public import Boltzmann.HardSphere.SingleCollisionFixedEnd
public import Boltzmann.HardSphere.Equation588CandidateLayerCutConsumedEndObstruction

/-!
# An exact regular sequence with a genuinely consumed fixed endpoint

Every positive piece is the actual kernel-checked one-C molecule. Its two
root labels remain exactly {1,2}; the zero root set is empty, justified by
the actual two-root connection through that C atom. Adjacent first lines
are matched by the genuine label-preserving interface. Both occurrences
are nonempty, so their adjacent pair gives an actual compression bond.

The displayed strict Lambda cap is the numerical condition required for
these representatives. No fixed-end witness, port-form law, compression
existence, label kernel, or isomorphism is assumed. The eventual obstruction
concerns only the prescribed cut-to-piece port equivalence. No full (5.87)
forest-factor membership or equation-(5.88) identity is inferred here.

Source: Definitions 3.1--3.3, pages 25--27; Definition 5.7, pages 40--42;
Definition 5.14 and Remark 5.15, pages 49--50; (5.87)--(5.88), pages 57--58;
and the ordinary submolecule rule Definition 8.1(3), pages 67--68.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open SingleCollisionFixedEnd

noncomputable section

/-- Literal empty zero-root set and the same two labels at each positive index. -/
def fixedEndRootFamily {ell : ℕ} (index : CumulantLayerIndex ell) : Finset ℕ :=
  if index.1 = 0 then ∅ else Finset.Icc 1 2

private theorem fixedEndRootFamily_current {ell : ℕ}
    (piece : PositiveCumulantLayerIndex ell) :
    fixedEndRootFamily (equation587CurrentRootIndex piece) = Finset.Icc 1 2 := by
  have positive := (Finset.mem_Icc.mp piece.2).1
  simp only [fixedEndRootFamily, equation587CurrentRootIndex_value]
  rw [ite_eq_right (by omega)]

/-- A complete exact regular representative sequence, including the first
piece's actual descent into the empty zero-root set. -/
def fixedEndExactSequence
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (hLambda : ∀ piece : PositiveCumulantLayerIndex ell.1,
      1 < parameters.Lambda piece.1) :
    Equation587ExactRegularRepresentativeSequence parameters ell (Finset.Icc 1 2) where
  roots := fixedEndRootFamily
  pieces piece := ⟨singleCollisionFixedBottomMolecule piece.1, by
    rw [fixedEndRootFamily_current]
    exact singleCollisionFixedBottomMolecule_isExactFAtRoot
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
      piece.1 (Finset.mem_Icc.mp piece.2).1 (hLambda piece)⟩
  rootDescends piece := by
    change Definition514RootDescendsIntoLabels
      (singleCollisionFixedBottomMolecule piece.1)
      (fixedEndRootFamily (equation587PreviousRootIndex piece))
    unfold fixedEndRootFamily
    split
    · exact singleCollisionFixedBottomMolecule_rootDescendsEmpty piece.1
    · have root := definition514RootDescendsIntoLabels_rootLabelSet
        (singleCollisionFixedBottomMolecule piece.1)
      rw [singleCollisionFixedBottomMolecule_rootLabelSet] at root
      exact root
  terminalRoot_eq := fixedEndRootFamily_current (equation587TerminalPositiveLayer ell)

/-- The zero root set is genuinely empty; it is not a positive root set. -/
theorem fixedEndExactSequence_zeroRoot
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (hLambda : ∀ piece : PositiveCumulantLayerIndex ell.1,
      1 < parameters.Lambda piece.1) :
    (fixedEndExactSequence parameters ell hLambda).roots
      (equation588ZeroRootIndex ell) = ∅ := by
  simp [fixedEndExactSequence, fixedEndRootFamily,
    equation588ZeroRootIndex]

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (hLambda : ∀ piece : PositiveCumulantLayerIndex ell.1,
  1 < parameters.Lambda piece.1)

/-- Actual label injectivity identifies the interface's image of the first
root with the next piece's first raw line; no matching premise is supplied. -/
theorem fixedEndExactSequence_interface_firstLine
    (current next : PositiveCumulantLayerIndex ell.1)
    (adjacent : current.1 + 1 = next.1) :
    ((fixedEndExactSequence parameters ell hLambda).interfaceLineEquiv
      current next adjacent
      ⟨singleCollisionFixedBottomFirstLine current.1,
        singleCollisionFixedBottomFirstLine_isRoot current.1⟩).1 =
      singleCollisionFixedBottomFirstLine next.1 := by
  apply (singleCollisionFixedBottomMolecule next.1).labels.injective
  exact (fixedEndExactSequence parameters ell hLambda).interfaceLineEquiv_label
    current next adjacent
    ⟨singleCollisionFixedBottomFirstLine current.1,
      singleCollisionFixedBottomFirstLine_isRoot current.1⟩

/-- At every adjacent pair, the next first line's actual FIXED bottom end
is genuinely consumed by the global compression construction. -/
theorem fixedEndExactSequence_firstBottom_consumed
    (current next : PositiveCumulantLayerIndex ell.1)
    (adjacent : current.1 + 1 = next.1) :
    Equation588TaggedEdgeConsumed
      (sequence := fixedEndExactSequence parameters ell hLambda)
      ⟨next, ((singleCollisionFixedBottomMolecule next.1).wellFormed.lineEndWellFormed.bottomEndOf
          (singleCollisionFixedBottomFirstLine next.1)).1⟩ := by
  let sequence := fixedEndExactSequence parameters ell hLambda
  let owner := equation588PushoutLineMk sequence
    ⟨current, singleCollisionFixedBottomFirstLine current.1⟩
  let lower : Equation588PushoutLineOccurrence sequence owner :=
    ⟨⟨current, singleCollisionFixedBottomFirstLine current.1⟩, rfl⟩
  let upper : Equation588PushoutLineOccurrence sequence owner :=
    ⟨⟨next, singleCollisionFixedBottomFirstLine next.1⟩, by
      have equal := equation588PushoutLineMk_interface_eq sequence current next adjacent
        ⟨singleCollisionFixedBottomFirstLine current.1,
          singleCollisionFixedBottomFirstLine_isRoot current.1⟩
      rw [fixedEndExactSequence_interface_firstLine parameters ell hLambda
        current next adjacent] at equal
      exact equal.symm⟩
  let run : Equation588MaximalEmptyRunCompression sequence owner :=
    { lower := lower
      upper := upper
      lower_lt_upper := by change current.1 < next.1; omega
      lower_nonempty := by
        dsimp only [Equation588PushoutLineOccurrenceIsEmpty,
          Section15StructuralEngine.Equation588PushoutLineOccurrenceIsEmpty,
          equation588TaggedEdgeForm, equation588PushoutLineOccurrenceBottomEdge,
          Section15StructuralEngine.equation588TaggedEdgeForm,
          Section15StructuralEngine.equation588PushoutLineOccurrenceBottomEdge,
          Section15StructuralSequence.ofRegular,
          lower, sequence, fixedEndExactSequence]
        with_reducible exact (ne_of_eq_of_ne
          (singleCollisionFixedBottomFirstLine_bottomForm current.1) (by decide))
      upper_nonempty := by
        dsimp only [Equation588PushoutLineOccurrenceIsEmpty,
          Section15StructuralEngine.Equation588PushoutLineOccurrenceIsEmpty,
          equation588TaggedEdgeForm, equation588PushoutLineOccurrenceBottomEdge,
          Section15StructuralEngine.equation588TaggedEdgeForm,
          Section15StructuralEngine.equation588PushoutLineOccurrenceBottomEdge,
          Section15StructuralSequence.ofRegular,
          upper, sequence, fixedEndExactSequence]
        with_reducible exact (ne_of_eq_of_ne
          (singleCollisionFixedBottomFirstLine_bottomForm next.1) (by decide))
      interior_empty := by
        intro middle after before
        change current.1 < middle.1.1.1 at after
        change middle.1.1.1 < next.1 at before
        omega }
  let bond : Equation588GlobalCompressionBond sequence :=
    ⟨owner, equation588CompressionToMaximalEmptyGap sequence owner run⟩
  have runEqual : equation588GlobalCompressionBondRun bond = run :=
    (equation588MaximalEmptyGapEquivCompression sequence owner).apply_symm_apply run
  refine ⟨bond, .rightBottom, ?_⟩
  change equation588PushoutLineOccurrenceBottomEdge
    (equation588GlobalCompressionBondRun bond).upper = _
  rw [runEqual]
  rfl

/-- With at least two actual layers the displayed sequence really HAS a
consumed fixed endpoint, specifically on the first line in layer two. -/
theorem fixedEndExactSequence_exists_consumed_fixed
    (atLeastTwo : 2 ≤ ell.1) :
    ∃ (piece : PositiveCumulantLayerIndex ell.1)
      (edge : ((fixedEndExactSequence parameters ell hLambda).pieces piece).1.data.incidence.Edge),
      Equation588TaggedEdgeConsumed
        (sequence := fixedEndExactSequence parameters ell hLambda) ⟨piece, edge⟩ ∧
      ((fixedEndExactSequence parameters ell hLambda).pieces piece).1.data.incidence.edgeForm
        edge = .nonemptyEnd .fixed := by
  let second : PositiveCumulantLayerIndex ell.1 :=
    ⟨2, Finset.mem_Icc.mpr ⟨by omega, atLeastTwo⟩⟩
  refine ⟨second, ((singleCollisionFixedBottomMolecule 2).wellFormed.lineEndWellFormed.bottomEndOf
    (singleCollisionFixedBottomFirstLine 2)).1, ?_,
      singleCollisionFixedBottomFirstLine_bottomForm 2⟩
  exact fixedEndExactSequence_firstBottom_consumed parameters ell hLambda
    (equation588FirstPositiveLayer ell) second rfl

/-- A derived fixed consumed endpoint obstructs the prescribed port map at
every non-first piece; no endpoint witness is an additional hypothesis. -/
theorem fixedEndExactSequence_no_prescribedRawIso
    (current next : PositiveCumulantLayerIndex ell.1)
    (adjacent : current.1 + 1 = next.1) :
    ¬ ∃ iso : RawIncidenceIso
      ((equation588CandidateMoleculeData
        (fixedEndExactSequence parameters ell hLambda)).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed
          (fixedEndExactSequence parameters ell hLambda))
        (equation588CandidatePieceLayer next)).incidence
      (singleCollisionFixedBottomMolecule next.1).data.incidence,
      iso.portEquiv = equation588CandidateLayerCutPortEquiv
        (fixedEndExactSequence parameters ell hLambda) next :=
  equation588CandidateLayerCut_no_rawIso_with_prescribedPortEquiv_of_fixed_consumed
    (fixedEndExactSequence parameters ell hLambda) next _
    (fixedEndExactSequence_firstBottom_consumed parameters ell hLambda
      current next adjacent)
    (singleCollisionFixedBottomFirstLine_bottomForm next.1)

end

end Boltzmann.HardSphere
