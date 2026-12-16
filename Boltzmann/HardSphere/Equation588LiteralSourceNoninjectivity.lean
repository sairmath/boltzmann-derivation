module

public import Boltzmann.HardSphere.Equation588LiteralForestRepresentativeCoverage
public import Boltzmann.HardSphere.Equation588FixedEndPieceClassObstruction
public import Boltzmann.HardSphere.Equation588FixedEndConcreteParameters

/-!
# Different literal source classes can have the same glued target

Source: Definition 3.3, printed pages 25--27; the Definition-5.11
root-label quotient, pages 47--48; equations (5.87)--(5.88), pages 57--58.

The domain is exactly the existing admissible representative-input Sigma.
For every such input, canonical ordinary cuts of its actual qualified
candidate give another admissible input with the same glued root-fiber
value. A consumed fixed endpoint makes the two selected source classes
different, after explicit transport to the SAME literal root set.

This is non-injectivity across source piece classes on that precise domain.
It is not failure of same-source-class representative independence, a
counterexample to the weighted equation (5.88), or a nonzero physical
support assertion. No fixed end is altered in the given input, no fullness
restriction is added, and no root-fiber finiteness is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private def reindexInput {K : Finset ℕ} (equal : H = K)
    (input : Equation588LiteralForestRepresentativeInput parameters ell H) :
    Equation588LiteralForestRepresentativeInput parameters ell K := equal ▸ input

private theorem reindexInput_piece {K : Finset ℕ} (equal : H = K)
    (input : Equation588LiteralForestRepresentativeInput parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    ((reindexInput equal input).1.pieces piece).1 = (input.1.pieces piece).1 := by
  cases equal
  rfl

private theorem reindexInput_output_class {K : Finset ℕ} (equal : H = K)
    (input : Equation588LiteralForestRepresentativeInput parameters ell H) :
    (equation588LiteralForestRepresentativeInput_toRootFiber
      (reindexInput equal input)).1 =
      (equation588LiteralForestRepresentativeInput_toRootFiber input).1 := by
  cases equal
  rfl

private theorem cast_pieceClass_eq_iff
    (caps : Definition57Parameters) (layer : ℕ) (firstRoots secondRoots : Finset ℕ)
    (equal : firstRoots = secondRoots)
    (first : Definition57ExactFAtRoot caps layer firstRoots)
    (second : Definition57ExactFAtRoot caps layer secondRoots) :
    cast (congrArg (Definition511FAtRoot caps layer) equal)
        (definition511FAtRootClass caps layer firstRoots first) =
      definition511FAtRootClass caps layer secondRoots second ↔
        LabeledMoleculeEquivalent first.1 second.1 := by
  subst secondRoots
  exact definition511FAtRootClass_eq_iff caps layer firstRoots first second

/-- The exact labeled molecule already constructed from this admissible input. -/
def equation588LiteralSourceCandidate
    (input : Equation588LiteralForestRepresentativeInput parameters ell H) :
    LabeledMolecule :=
  equation588CandidateLabeledMolecule input.1 input.2.2.1

/-- Admissibility derives the complete corrected-F predicate of the candidate. -/
theorem equation588LiteralSourceCandidate_exactF
    (input : Equation588LiteralForestRepresentativeInput parameters ell H) :
    MoleculeData.ExactIsFRepresentative (parameters.fParameters ell)
      (equation588LiteralSourceCandidate input) :=
  equation588Candidate_exactIsFRepresentative_of_literalInitialForest
    input.1 input.2.2.1 input.2.2.2.1 input.2.1 input.2.2.2.2

/-- Canonically cut and reassemble the actual candidate, transporting only
the proved equality of its terminal root finset back to the same input type. -/
def equation588LiteralSourceCanonicalCut
    (input : Equation588LiteralForestRepresentativeInput parameters ell H) :
    Equation588LiteralForestRepresentativeInput parameters ell H :=
  reindexInput (equation588CandidateLabeledMolecule_rootLabelSet_eq input.1 input.2.2.1)
    (layerCutLiteralForestRepresentativeInput parameters ell
      (equation588LiteralSourceCandidate input)
      (equation588LiteralSourceCandidate_exactF input))

/-- The canonical second input has exactly the same genuine target value. -/
theorem equation588LiteralSourceCanonicalCut_output
    (input : Equation588LiteralForestRepresentativeInput parameters ell H) :
    equation588LiteralForestRepresentativeInput_toRootFiber
        (equation588LiteralSourceCanonicalCut input) =
      equation588LiteralForestRepresentativeInput_toRootFiber input := by
  apply Subtype.ext
  unfold equation588LiteralSourceCanonicalCut
  rw [reindexInput_output_class]
  have reconstructed := congrArg Subtype.val
    (layerCutLiteralForestSourceExactFRootFiber_eq_original parameters ell
      (equation588LiteralSourceCandidate input)
      (equation588LiteralSourceCandidate_exactF input))
  exact reconstructed

/-- Each selected representative of the canonical second input is literally
the ordinary cut of the first input's candidate, with the same absolute layer. -/
theorem equation588LiteralSourceCanonicalCut_piece
    (input : Equation588LiteralForestRepresentativeInput parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    ((equation588LiteralSourceCanonicalCut input).1.pieces piece).1 =
      (equation588LiteralSourceCandidate input).layerCut
        (equation588CandidatePieceLayer piece) := by
  unfold equation588LiteralSourceCanonicalCut
  rw [reindexInput_piece]
  change (equation588LiteralSourceCandidate input).layerCut
      (layerCutSourcePhysicalLayer parameters ell
        (equation588LiteralSourceCandidate input)
        (equation588LiteralSourceCandidate_exactF input) piece) = _
  congr 1

/-- The selected source classes have the same literal root finset even when
fixed-end loss prevents all structural isomorphisms between their pieces. -/
theorem equation588LiteralSourceCanonicalCut_currentRoots
    (input : Equation588LiteralForestRepresentativeInput parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (equation588LiteralSourceCanonicalCut input).1.roots
        (equation587CurrentRootIndex piece) =
      input.1.roots (equation587CurrentRootIndex piece) := by
  rw [← (equation588LiteralSourceCanonicalCut input).1.piece_rootLabelSet_eq piece,
    equation588LiteralSourceCanonicalCut_piece]
  exact equation588CandidateLayerCut_rootLabelSet_eq input.1 piece input.2.2.1

/-- A consumed fixed endpoint separates the two ACTUAL selected piece
classes, explicitly transported to one unchanged literal root carrier. -/
theorem equation588LiteralSourceCanonicalCut_pieceClass_ne_of_fixed_consumed
    (input : Equation588LiteralForestRepresentativeInput parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (edge : (input.1.pieces piece).1.data.incidence.Edge)
    (consumed : Equation588TaggedEdgeConsumed (sequence := input.1) ⟨piece, edge⟩)
    (fixed : (input.1.pieces piece).1.data.incidence.edgeForm edge = .nonemptyEnd .fixed) :
    cast (congrArg
        (Definition511FAtRoot
          (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
          piece.1)
        (equation588LiteralSourceCanonicalCut_currentRoots input piece))
      ((equation588LiteralSourceCanonicalCut input).1.pieceClass piece) ≠
        input.1.pieceClass piece := by
  intro equal
  have equivalent := (cast_pieceClass_eq_iff _ _ _ _
    (equation588LiteralSourceCanonicalCut_currentRoots input piece)
    ((equation588LiteralSourceCanonicalCut input).1.pieces piece)
    (input.1.pieces piece)).mp equal
  rw [equation588LiteralSourceCanonicalCut_piece] at equivalent
  obtain ⟨iso⟩ := equivalent
  exact equation588CandidateLayerCut_no_rawIso_of_fixed_consumed
    input.1 piece edge consumed fixed ⟨iso.dataIso.incidenceIso⟩

/-- The forward map is not injective whenever an admitted source input has
a consumed fixed end. The two inputs differ even at a source piece class. -/
theorem equation588LiteralSource_not_injective_of_fixed_consumed
    (input : Equation588LiteralForestRepresentativeInput parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (edge : (input.1.pieces piece).1.data.incidence.Edge)
    (consumed : Equation588TaggedEdgeConsumed (sequence := input.1) ⟨piece, edge⟩)
    (fixed : (input.1.pieces piece).1.data.incidence.edgeForm edge = .nonemptyEnd .fixed) :
    ¬ Function.Injective
      (equation588LiteralForestRepresentativeInput_toRootFiber
        (parameters := parameters) (ell := ell) (H := H)) := by
  intro injective
  have equal := injective (equation588LiteralSourceCanonicalCut_output input)
  have piecesEqual := congrArg
    (fun source : Equation588LiteralForestRepresentativeInput parameters ell H ↦
      (source.1.pieces piece).1) equal
  rw [equation588LiteralSourceCanonicalCut_piece] at piecesEqual
  apply equation588CandidateLayerCut_no_rawIso_of_fixed_consumed
    input.1 piece edge consumed fixed
  change Nonempty (RawIncidenceIso
    ((equation588LiteralSourceCandidate input).layerCut
      (equation588CandidatePieceLayer piece)).data.incidence
    (input.1.pieces piece).1.data.incidence)
  rw [piecesEqual]
  exact ⟨RawIncidenceIso.refl _⟩

/-- The genuine fixed-end sequence is an admissible input, with its kernel,
cap, literal forest and complete realization all derived from the source. -/
def fixedEndLiteralSourceInput
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (hLambda : ∀ piece : PositiveCumulantLayerIndex ell.1,
      1 < parameters.Lambda piece.1) :
    Equation588LiteralForestRepresentativeInput parameters ell (Finset.Icc 1 2) :=
  ⟨fixedEndExactSequence parameters ell hLambda,
    fixedEndExactSequence_initialForest parameters ell hLambda,
    fixedEndExactSequence_inheritedLabelKernelExact parameters ell hLambda,
    fixedEndExactSequence_terminalCap parameters ell hLambda,
    fixedEndExactSequence_initialForest_realizes parameters ell hLambda⟩

/-- An inhabited fixed-scale window supplies two genuine source inputs with
one identical target and different selected coarse source classes at the SAME
literal root set. No claim about physical support or weighted sums is made. -/
theorem exists_equation588LiteralSource_sameOutput_differentPieceClass :
    ∃ (parameters : Proposition325Parameters)
      (ell : PositiveCumulantLayerIndex parameters.L)
      (source target : Equation588LiteralForestRepresentativeInput
        parameters ell (Finset.Icc 1 2))
      (piece : PositiveCumulantLayerIndex ell.1),
      ∃ equalRoots : target.1.roots (equation587CurrentRootIndex piece) =
          source.1.roots (equation587CurrentRootIndex piece),
        equation588LiteralForestRepresentativeInput_toRootFiber target =
          equation588LiteralForestRepresentativeInput_toRootFiber source ∧
        cast (congrArg
          (Definition511FAtRoot
            (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
            piece.1) equalRoots) (target.1.pieceClass piece) ≠
              source.1.pieceClass piece := by
  obtain ⟨parameters, ell, atLeastTwo, _, hLambda⟩ := exists_fixedEndNumericalWindow
  let source := fixedEndLiteralSourceInput parameters ell hLambda
  let second : PositiveCumulantLayerIndex ell.1 :=
    ⟨2, Finset.mem_Icc.mpr ⟨by omega, atLeastTwo⟩⟩
  refine ⟨parameters, ell, source, equation588LiteralSourceCanonicalCut source,
    second, equation588LiteralSourceCanonicalCut_currentRoots source second,
    equation588LiteralSourceCanonicalCut_output source, ?_⟩
  exact equation588LiteralSourceCanonicalCut_pieceClass_ne_of_fixed_consumed source second _
    (fixedEndExactSequence_firstBottom_consumed parameters ell hLambda
      (equation588FirstPositiveLayer ell) second rfl)
    (SingleCollisionFixedEnd.singleCollisionFixedBottomFirstLine_bottomForm second.1)

end

end Boltzmann.HardSphere
