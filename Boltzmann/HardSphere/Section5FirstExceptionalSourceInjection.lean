module

public import Boltzmann.HardSphere.Section5ExceptionalTerminalClassPrefixFaithfulness
public import Boltzmann.HardSphere.Section5ErrorSpliceLiteralForest
public import Boltzmann.HardSphere.Equation571InitialForestUniqueness
public import Boltzmann.HardSphere.Remark513Equation532Definition511FiniteSummability
public import Boltzmann.HardSphere.ExactDefinition320FErrorRootFiberFinite

/-!
# Original first-layer error sources

The first exceptional layer has the original literal initial forest and no
positive regular prefix. Retain the original error class, every previous
subset, and precisely the literal forests realizing its chosen molecule.
The existing exceptional constructor and literal-forest qualification give
the original bounded exact error root fiber. The complete terminal cut
recovers the class; literal forest support and uniqueness recover the rest.
This is the first-layer counterpart of ExceptionalTerminalSourceInjection,
used by the original error sum in the Chapter 5 recursion. It does not
identify orbit permutations or discard the inverse factorial average.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5FirstExceptionalSourceInjection
open Classical Boltzmann.Molecule
open Section5ExceptionalTerminalClassPrefixFaithfulness
open scoped BigOperators ENNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {s : ℕ}

private abbrev representative (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :=
  definition511FErrorRemark513ChosenNormalizedRepresentative (parameters.definition57ParametersAt ell) ell.1 s cls

private theorem member (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :
    Definition57ExactIsFErrorRepresentativeAtRoot (parameters.definition57ParametersAt ell)
      ell.1 (Finset.Icc 1 s) (representative cls).1 :=
  (definition57ExactIsFErrorRepresentativeAtRoot_Icc_iff
    (parameters.definition57ParametersAt ell) ell.1 s _).mpr (representative cls).2

private abbrev Source :=
  Σ cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s,
    Σ previous : {previous : Finset ℕ // previous ⊆ (representative cls).1.labels.labelSet},
      {forest : Equation571InitialForestSummand previous.1 // forest.Realizes (representative cls).1}

private abbrev FullSource := {source : Source (ell := ell) (s := s) //
  (representative source.1).1.data.IsFull}

local notation "ErrorSource" => Source (ell := ell) (s := s)
local notation "FullErrorSource" => FullSource (ell := ell) (s := s)
local notation "ErrorTarget" => ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s)

variable (first : ell.1 = 1)

private def roots (source : ErrorSource) (index : CumulantLayerIndex ell.1) : Finset ℕ :=
  if index.1 = 0 then source.2.1.1 else Finset.Icc 1 s

include first in
private theorem terminalRoot (source : ErrorSource) :
    roots source (section15StructuralTerminalIndex ell.1) = Finset.Icc 1 s := by
  change (if ell.1 = 0 then _ else _) = _
  simp only [first, Nat.one_ne_zero, ↓reduceIte]

private def lower (source : ErrorSource) (piece : PositiveCumulantLayerIndex ell.1)
    (before : piece.1 < ell.1) :
    Definition57ExactFAtRoot (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
      piece.1 (roots source (equation587CurrentRootIndex piece)) := by
  have bounds := Finset.mem_Icc.mp piece.2
  omega

private theorem lowerDescends (source : ErrorSource) (piece : PositiveCumulantLayerIndex ell.1)
    (before : piece.1 < ell.1) :
    Definition514RootDescendsIntoLabels (lower first source piece before).1
      (roots source (equation587PreviousRootIndex piece)) := by
  have bounds := Finset.mem_Icc.mp piece.2
  omega

include first in
private theorem previousIncluded (source : ErrorSource) :
    roots source (equation587PreviousRootIndex (equation587TerminalPositiveLayer ell)) ⊆
      (representative source.1).1.labels.labelSet := by
  change (if ell.1 - 1 = 0 then source.2.1.1 else _) ⊆ _
  simpa only [first, Nat.sub_self, ↓reduceIte] using source.2.1.2

/-- The original first exceptional source, with the actual terminal and
literal zero-layer carrier. There is no positive regular piece. -/
def firstErrorSequence (source : ErrorSource) : Section15StructuralSequence parameters ell (Finset.Icc 1 s) :=
  section15ExceptionalSequence ell (Finset.Icc 1 s) (roots source)
    (terminalRoot first source) (lower first source) (lowerDescends first source)
    (representative source.1).1 (member source.1).1.2.1 (member source.1).1.2.2.1
    (previousIncluded first source)

private theorem piece_read (source : ErrorSource) (piece : PositiveCumulantLayerIndex ell.1) :
    ((firstErrorSequence first source).pieces piece).1 = (representative source.1).1 := by
  have same : piece = equation587TerminalPositiveLayer ell := by
    apply Subtype.ext
    have bounds := Finset.mem_Icc.mp piece.2
    change piece.1 = ell.1
    omega
  subst piece
  exact section15ExceptionalSequence_piece_terminal ell (Finset.Icc 1 s) (roots source)
    (terminalRoot first source) (lower first source) (lowerDescends first source)
    (representative source.1).1 (member source.1).1.2.1 (member source.1).1.2.2.1
    (previousIncluded first source)

private theorem allFull (source : FullErrorSource) :
    ∀ piece, ((firstErrorSequence first source.1).pieces piece).1.data.IsFull := by
  intro piece
  rw [piece_read]
  exact source.2

variable (terminalCap : s ≤ parameters.A ell.1)

include terminalCap in
private theorem qualifies (source : ErrorSource) :
    MoleculeData.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell)
      (firstErrorSequence first source).terminalAnchoredCandidate := by
  let forest : Equation571InitialForestSummand
      (roots source (equation588ZeroRootIndex ell)) := source.2.2.1
  apply actualErrorTerminalSplice_exactError_of_literalInitialForest
    (roots source) (terminalRoot first source) (lower first source) (lowerDescends first source)
    (representative source.1).1 (member source.1) (previousIncluded first source)
    (by simpa using terminalCap) forest
  · intro piece before
    have bounds := Finset.mem_Icc.mp piece.2
    omega
  · change forest.Realizes ((firstErrorSequence first source).pieces (equation588FirstPositiveLayer ell)).1
    rw [piece_read]
    exact source.2.2.2

/-- First-layer sources land in the SAME complete bounded error root fiber;
the lower-root caps are vacuous and the initial forest is the original one. -/
def firstSourceToErrorRootFiber (source : FullErrorSource) : ErrorTarget :=
  ⟨Quotient.mk _ ⟨(firstErrorSequence first source.1).terminalAnchoredCandidate,
    qualifies first terminalCap source.1⟩,
    (firstErrorSequence first source.1).terminalAnchoredCandidate_rootLabelSet⟩

private theorem source_eq_of_class_eq (left right : ErrorSource) (same : left.1 = right.1) : left = right := by
  rcases left with ⟨leftClass, leftPrevious, leftForest⟩
  rcases right with ⟨rightClass, rightPrevious, rightForest⟩
  dsimp only at same
  subst rightClass
  have previous : leftPrevious = rightPrevious := Subtype.ext
    ((leftForest.1.initialLinkLabelSet_eq_of_realizes _ leftForest.2).symm.trans
      (rightForest.1.initialLinkLabelSet_eq_of_realizes _ rightForest.2))
  subst rightPrevious
  have forests : leftForest = rightForest := Subtype.ext
    (Equation571InitialForestSummand.eq_of_realizes _ _ _ leftForest.2 rightForest.2)
  subst rightForest
  rfl

/-- The class, previous carrier and literal forest are recovered. No orbit
permutation is quotiented out by this source injection. -/
theorem firstSourceToErrorRootFiber_injective :
    Function.Injective (firstSourceToErrorRootFiber first terminalCap) := by
  intro left right equal
  have equivalent : LabeledMoleculeEquivalent
      (firstErrorSequence first left.1).terminalAnchoredCandidate
      (firstErrorSequence first right.1).terminalAnchoredCandidate :=
    Quotient.exact (congrArg Subtype.val equal)
  obtain ⟨globalIso⟩ := equivalent
  have topIso := full_terminalPiece_labeledIso (firstErrorSequence first left.1)
    (firstErrorSequence first right.1) (allFull first left) (allFull first right) globalIso
  have topEquivalent : LabeledMoleculeEquivalent (representative left.1.1).1
      (representative right.1.1).1 := by
    rw [piece_read, piece_read] at topIso
    exact ⟨topIso⟩
  have classes : left.1.1 = right.1.1 :=
    (definition511FErrorClass_chosenNormalizedRepresentative
      (parameters.definition57ParametersAt ell) ell.1 s left.1.1).symm.trans
      (((definition511FErrorClass_eq_iff (parameters.definition57ParametersAt ell) ell.1 s
        (representative left.1.1) (representative right.1.1)).mpr topEquivalent).trans
        (definition511FErrorClass_chosenNormalizedRepresentative
          (parameters.definition57ParametersAt ell) ell.1 s right.1.1))
  exact Subtype.ext (source_eq_of_class_eq left.1 right.1 classes)

private instance marksFintype (labels : Finset ℕ) :
    Fintype {previous : Finset ℕ // previous ⊆ labels} :=
  Fintype.subtype labels.powerset (fun _ => Finset.mem_powerset)

private instance sourceFinite : Finite ErrorSource := by
  letI : Finite (Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :=
    definition511FError_finite
  letI (labels : Finset ℕ) : Finite (Equation571InitialForestSummand labels) :=
    Equation571InitialForestSummand.finite labels
  infer_instance

private instance fullSourceFintype : Fintype FullErrorSource := Fintype.ofFinite _
private instance targetFintype : Fintype ErrorTarget := Fintype.ofFinite _

/-- Original first-layer image enlargement has coefficient one, including
every supported previous subset and its actual literal initial forest. -/
theorem first_full_source_sum_le_errorRootFiber_sum (weight : ErrorTarget → ℝ≥0∞) :
    (∑ source : FullErrorSource, weight (firstSourceToErrorRootFiber first terminalCap source)) ≤
      ∑ target : ErrorTarget, weight target := by
  let embed := firstSourceToErrorRootFiber first terminalCap
  calc
    (∑ source : FullErrorSource, weight (embed source)) =
        ∑ target ∈ Finset.univ.image embed, weight target := by
      symm
      exact Finset.sum_image (fun _ _ _ _ equal =>
        firstSourceToErrorRootFiber_injective first terminalCap equal)
    _ ≤ ∑ target : ErrorTarget, weight target := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro target _ _
      exact bot_le

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5FirstExceptionalSourceInjection
