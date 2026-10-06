module

public import Boltzmann.HardSphere.Section5ExceptionalTerminalClassPrefixFaithfulness
public import Boltzmann.HardSphere.Section5ErrorSpliceLiteralForest
public import Boltzmann.HardSphere.Remark513Equation532Definition511FiniteSummability
public import Boltzmann.HardSphere.ExactDefinition320FErrorRootFiberFinite

/-!
# The original full error sources inject into the exact error root fiber

The source is the original Definition-5.11 error class, EVERY previous-label
subset of its chosen representative, and the original regular SourceChoice.
In the physical dimension, the original error particle bound and hierarchy
derive the previous root cap. The original regular root-cap theorem and the
literal source forest then qualify the existing exceptional splice.

The already proved class/prefix faithfulness gives an injection into the
existing bounded exact error root fiber. Nonnegative image enlargement has
coefficient one. This does not assert surjectivity, injectivity of raw orbit
permutations, or equality between bounded and unbounded error families. The
original orbit average and the actual positive-integral comparison are
separate consumers; neither is replaced here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalSourceInjection
open Classical Boltzmann.Molecule
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
open Section5ExceptionalTerminalPrefixFaithfulness Section5ExceptionalTerminalClassPrefixFaithfulness
open scoped BigOperators ENNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {s : ℕ}
  (selectors : Sections parameters) (two : 2 ≤ ell.1)

private abbrev Source :=
  (Σ cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s,
    Σ previous : {previous : Finset ℕ // previous ⊆
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt ell) ell.1 s cls).1.labels.labelSet},
      SourceChoice selectors (ell.1 - 1) previous.1)

private abbrev FullSource :=
  {source : Source (ell := ell) (s := s) selectors //
    ∀ piece, ((appendErrorClassPrefix selectors two source).pieces piece).1.data.IsFull}

local notation "ErrorSource" => Source (ell := ell) (s := s) selectors
local notation "FullErrorSource" => FullSource (s := s) selectors two

local notation "ErrorTarget" =>
  ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s)

private def previousLayer : PositiveCumulantLayerIndex parameters.L :=
  ⟨ell.1 - 1, Finset.mem_Icc.mpr
    ⟨by omega, (Nat.sub_le _ _).trans (Finset.mem_Icc.mp ell.2).2⟩⟩

private def priorSequence (source : ErrorSource) :
    Equation587ExactRegularRepresentativeSequence parameters (previousLayer two) source.2.1.1 :=
  sequence (ell := previousLayer two) selectors source.2.2

private theorem roots_read (source : ErrorSource) (index : CumulantLayerIndex ell.1)
    (lower : index.1 ≤ ell.1 - 1) :
    (appendErrorClassPrefix selectors two source).roots index =
      (priorSequence selectors two source).roots
        ⟨index.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, lower⟩⟩ := by
  change (if bounded : index.1 ≤ ell.1 - 1 then
    (priorSequence selectors two source).roots
      ⟨index.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, bounded⟩⟩ else Finset.Icc 1 s) = _
  rw [dif_pos lower]

private theorem piece_read (source : ErrorSource)
    (piece : PositiveCumulantLayerIndex ell.1) (before : piece.1 < ell.1) :
    ((appendErrorClassPrefix selectors two source).pieces piece).1 =
      ((priorSequence selectors two source).pieces
        ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, by
          change piece.1 ≤ ell.1 - 1
          omega⟩⟩).1 := by
  unfold appendErrorClassPrefix
  rw [appendErrorTerminal, section15ExceptionalSequence_piece_lower
    _ _ _ _ _ _ _ _ _ _ _ before]
  rfl

private theorem original_forest_realizes (source : ErrorSource) :
    ∃ forest : Equation571InitialForestSummand
        ((appendErrorClassPrefix selectors two source).roots (equation588ZeroRootIndex ell)),
      forest.Realizes
        ((appendErrorClassPrefix selectors two source).pieces (equation588FirstPositiveLayer ell)).1 := by
  have initialRoots :
      (appendErrorClassPrefix selectors two source).roots (equation588ZeroRootIndex ell) =
        (priorSequence selectors two source).roots (equation588ZeroRootIndex (previousLayer two)) :=
    roots_read selectors two source (equation588ZeroRootIndex ell) (Nat.zero_le _)
  have firstPiece :
      ((appendErrorClassPrefix selectors two source).pieces (equation588FirstPositiveLayer ell)).1 =
        ((priorSequence selectors two source).pieces
          (equation588FirstPositiveLayer (previousLayer two))).1 :=
    piece_read selectors two source (equation588FirstPositiveLayer ell) (by
      change 1 < ell.1
      omega)
  rw [initialRoots, firstPiece]
  exact ⟨forest (ell := previousLayer two) selectors source.2.2,
    forest_realizes (ell := previousLayer two) selectors source.2.2⟩

private theorem chosen_member (source : ErrorSource) :
    Definition57ExactIsFErrorRepresentativeAtRoot (parameters.definition57ParametersAt ell)
      ell.1 (Finset.Icc 1 s)
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt ell) ell.1 s source.1).1 :=
  (definition57ExactIsFErrorRepresentativeAtRoot_Icc_iff
    (parameters.definition57ParametersAt ell) ell.1 s _).mpr
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt ell) ell.1 s source.1).2

variable {d : ℕ} (hd : 2 ≤ d) (compatible : parameters.DimensionCompatible d)
  (terminalCap : s ≤ parameters.A ell.1)

include hd compatible terminalCap in
private theorem previous_cap (source : ErrorSource) :
    source.2.1.1.card ≤ parameters.A (ell.1 - 1) := by
  have dimension : 1 ≤ parameters.scaleDimension := by
    change parameters.scaleDimension = d at compatible
    omega
  have bounds := Finset.mem_Icc.mp ell.2
  have ha : 1 ≤ parameters.A ell.1 := parameters.A_positive ell.1 bounds.2
  have hlambda : 1 ≤ parameters.Lambda ell.1 := by
    rw [parameters.Lambda_eq ell.1 bounds.2]
    exact one_le_pow₀ ha
  have haLambda : parameters.A ell.1 ≤ parameters.Lambda ell.1 := by
    rw [parameters.Lambda_eq ell.1 bounds.2]
    calc
      parameters.A ell.1 = parameters.A ell.1 ^ 1 := by simp
      _ ≤ parameters.A ell.1 ^ (10 * parameters.scaleDimension) :=
        pow_le_pow_right' ha (by omega)
  let terminal := definition511FErrorRemark513ChosenNormalizedRepresentative
    (parameters.definition57ParametersAt ell) ell.1 s source.1
  have particleBound : terminal.1.data.incidence.particleLineNumber ≤
      s * parameters.Lambda ell.1 * parameters.Lambda ell.1 := by
    simpa only [definition537Definition511FErrorParticleCount_mk,
      Proposition325Parameters.definition57ParametersAt_Lambda] using
      definition537Definition511FErrorParticleCount_le
        (definition511FErrorClass (parameters.definition57ParametersAt ell) ell.1 s terminal)
  calc
    source.2.1.1.card ≤ terminal.1.labels.labelSet.card := Finset.card_le_card source.2.1.2
    _ = terminal.1.data.incidence.particleLineNumber := LineLabeling.card_labelSet _
    _ ≤ s * parameters.Lambda ell.1 * parameters.Lambda ell.1 := particleBound
    _ ≤ parameters.A ell.1 * parameters.Lambda ell.1 * parameters.Lambda ell.1 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ terminalCap)
    _ ≤ parameters.Lambda ell.1 * parameters.Lambda ell.1 * parameters.Lambda ell.1 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ haLambda)
    _ = parameters.Lambda ell.1 ^ 3 := by ring
    _ ≤ parameters.Lambda ell.1 ^ (10 * parameters.scaleDimension) :=
      pow_le_pow_right' hlambda (by omega)
    _ = parameters.A (ell.1 - 1) :=
      (parameters.A_previous_eq ell.1 bounds.1 bounds.2).symm

include hd compatible terminalCap in
private theorem lower_caps (source : ErrorSource)
    (piece : PositiveCumulantLayerIndex ell.1) (before : piece.1 < ell.1) :
    ((appendErrorClassPrefix selectors two source).roots (equation587CurrentRootIndex piece)).card ≤
      parameters.A piece.1 := by
  have lower : (equation587CurrentRootIndex piece).1 ≤ ell.1 - 1 := by
    change piece.1 ≤ ell.1 - 1
    omega
  rw [roots_read selectors two source (equation587CurrentRootIndex piece) lower]
  exact equation587Sequence_allRootCaps_of_terminalCap (priorSequence selectors two source)
    (previous_cap selectors hd compatible terminalCap source) _

include hd compatible terminalCap in
private theorem append_qualifies (source : ErrorSource) :
    MoleculeData.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell)
      (appendErrorClassPrefix selectors two source).terminalAnchoredCandidate := by
  obtain ⟨literalForest, realizes⟩ := original_forest_realizes selectors two source
  have rootCap : (Finset.Icc 1 s).card ≤ parameters.A ell.1 := by
    simpa using terminalCap
  unfold appendErrorClassPrefix appendErrorTerminal
  exact actualErrorTerminalSplice_exactError_of_literalInitialForest
    _ _ _ _ _ (chosen_member selectors source) _ rootCap literalForest
    (lower_caps selectors two hd compatible terminalCap source) realizes

/-- The original full error source has a concrete value in the existing
exact error root fiber. All qualification and intermediate caps are derived
from the original source, its literal forest and the actual outer cap. -/
def sourceToErrorRootFiber (source : FullErrorSource) : ErrorTarget :=
  ⟨Quotient.mk _ ⟨(appendErrorClassPrefix selectors two source.1).terminalAnchoredCandidate,
    append_qualifies selectors two hd compatible terminalCap source.1⟩,
    (appendErrorClassPrefix selectors two source.1).terminalAnchoredCandidate_rootLabelSet⟩

/-- Each target receives at most one original class/mark/full-prefix source.
The raw nonroot permutations retain their separate original orbit average. -/
theorem sourceToErrorRootFiber_injective :
    Function.Injective (sourceToErrorRootFiber selectors two hd compatible terminalCap) := by
  intro first second equal
  have equivalent : LabeledMoleculeEquivalent
      (appendErrorClassPrefix selectors two first.1).terminalAnchoredCandidate
      (appendErrorClassPrefix selectors two second.1).terminalAnchoredCandidate :=
    Quotient.exact (congrArg Subtype.val equal)
  obtain ⟨iso⟩ := equivalent
  apply Subtype.ext
  exact errorClassPrefixChoice_eq_of_wholeIso selectors two first.1 second.1 first.2 second.2 iso

private instance marksFintype (labels : Finset ℕ) :
    Fintype {previous : Finset ℕ // previous ⊆ labels} :=
  Fintype.subtype labels.powerset (fun _ => Finset.mem_powerset)

private instance priorFinite (layer : ℕ) (roots : Finset ℕ) :
    Finite (SourceChoice selectors layer roots) := sourceChoice_finite selectors layer roots

private instance sourceFinite : Finite ErrorSource := by
  letI : Finite (Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :=
    definition511FError_finite
  infer_instance

private instance fullSourceFintype : Fintype FullErrorSource := Fintype.ofFinite _
private instance targetFintype : Fintype ErrorTarget := Fintype.ofFinite _

/-- Nonnegative weighted image enlargement into the entire existing exact
error root fiber, with coefficient one and without reverse coverage. -/
theorem full_source_sum_le_errorRootFiber_sum (weight : ErrorTarget → ℝ≥0∞) :
    (∑ source : FullErrorSource,
      weight (sourceToErrorRootFiber selectors two hd compatible terminalCap source)) ≤
        ∑ target : ErrorTarget, weight target := by
  let embed := sourceToErrorRootFiber selectors two hd compatible terminalCap
  calc
    (∑ source : FullErrorSource, weight (embed source)) =
        ∑ target ∈ Finset.univ.image embed, weight target := by
      symm
      exact Finset.sum_image (fun _ _ _ _ equal =>
        sourceToErrorRootFiber_injective selectors two hd compatible terminalCap equal)
    _ ≤ ∑ target : ErrorTarget, weight target := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro target _ _
      exact bot_le

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalSourceInjection
