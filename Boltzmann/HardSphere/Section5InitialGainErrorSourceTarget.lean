module

public import Boltzmann.Molecule.InitialGainIsomorphismQuotient
public import Boltzmann.HardSphere.Section5InitialGainErrorSourceFaithfulness
public import Boltzmann.HardSphere.Section5InitialGainErrorPaperBound
public import Boltzmann.HardSphere.Section5ExceptionalTerminalClassPrefixFaithfulness

/-!
# The actual corrected error sources inject with coefficient one

The source is precisely the supported original error class, every previous
subset of its identity retained endpoint, and every full corrected prefix.
The original complete orbit average has already been reduced to this
endpoint by the PAPER consumer. The terminal cut recovers the original
class, and the gain-preserving fixed-terminal recovery then determines
the entire previous set and prefix. No quotient representative is assigned
a coordinate weight here, and no target estimate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorSourceTarget
open Classical Boltzmann.Molecule
open Section5FullSourcePaperHistory (normalizedSections)
open Section5InitialGainRecursiveSource Section5InitialGainFullSourcePaperSum
open Section5InitialGainErrorSource Section5InitialGainErrorSourceFaithfulness
open Section5InitialGainErrorPaperBound (prefixLayer)
open Section15StructuralEngine Section5ExceptionalTerminalClassPrefixFaithfulness
open scoped BigOperators ENNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {s : ℕ}

private abbrev Anchor (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :=
  Definition537PhysicalErrorTailPlacementAnchor cls
    (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount cls - s) cls le_rfl)

/-- Exactly the present, full original error classes in the actual PAPER
row; no additional regularity or gain condition is imposed on the terminal. -/
abbrev SupportedClass :=
  {cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s //
    ∃ present : Nonempty (Anchor cls), (Classical.choice present).representative.1.data.IsFull}

private abbrev present (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :=
  Classical.choose cls.2
private abbrev anchor (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :=
  Classical.choice (present cls)
private theorem anchor_full (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    (anchor cls).representative.1.data.IsFull := Classical.choose_spec cls.2

/-- The same identity retained representative used by the actual class
PAPER bound after its complete sigma/factorial orbit collapse. -/
abbrev identityRetained (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :=
  errorAnchorFullSectorClass cls.1 le_rfl (anchor cls) (anchor_full cls) 1
    (definition537Definition511FErrorParticleCount cls.1 - s) le_rfl

private abbrev terminal (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :=
  (fullErrorRetainedOneLayer (identityRetained cls)).molecule

private theorem terminal_member (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    Definition57ExactIsFErrorRepresentativeAtRoot (parameters.definition57ParametersAt ell)
      ell.1 (Finset.Icc 1 s) (terminal cls) :=
  (fullErrorRetainedRepresentative_conditions (identityRetained cls)).1.1

private def terminalExact (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    Definition57ExactFError (parameters.definition57ParametersAt ell) ell.1 s :=
  ⟨terminal cls, (definition57ExactIsFErrorRepresentativeAtRoot_Icc_iff
    (parameters.definition57ParametersAt ell) ell.1 s _).mp (terminal_member cls)⟩

private theorem terminal_class (cls : SupportedClass (parameters := parameters) (ell := ell) (s := s)) :
    definition511FErrorClass (parameters.definition57ParametersAt ell) ell.1 s (terminalExact cls) = cls.1 := by
  let original : Definition57ExactFError (parameters.definition57ParametersAt ell) ell.1 s :=
    ⟨(anchor cls).representative.1, (anchor cls).error.1⟩
  have originalClass : definition511FErrorClass (parameters.definition57ParametersAt ell)
      ell.1 s original = cls.1 := by
    simpa only [original, definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk]
      using (anchor cls).definition511_eq
  obtain ⟨physical⟩ := (errorAnchorFullSectorClass_native cls.1 le_rfl (anchor cls) (anchor_full cls) 1
    (definition537Definition511FErrorParticleCount cls.1 - s) le_rfl).1
  have equivalent : LabeledMoleculeEquivalent (terminalExact cls).1 original.1 :=
    ⟨physical.toLabeledMoleculeIso.trans
      ((anchor cls).representative.1.relabelByNonrootPermutationIso 1).symm⟩
  exact ((definition511FErrorClass_eq_iff (parameters.definition57ParametersAt ell) ell.1 s
    (terminalExact cls) original).mpr equivalent).trans originalClass

variable (two : 2 ≤ ell.1)

/-- The exact three summation indices of the corrected actual error PAPER
consumer. The powerset subtype is kept literally, including its empty set. -/
abbrev Source :=
  Σ cls : SupportedClass (parameters := parameters) (ell := ell) (s := s),
    Σ previous : {H : Finset ℕ // H ∈ (terminal cls).labels.labelSet.powerset},
      FullSource parameters (prefixLayer two) previous.1

private abbrev sourceSequence (source : Source (s := s) two) :=
  errorSourceSequence two (identityRetained source.1) source.2.1.1
    (Finset.mem_powerset.mp source.2.1.2) source.2.2.1
private abbrev sourceMolecule (source : Source (s := s) two) :=
  decoratedErrorSource two (identityRetained source.1) source.2.1.1
    (Finset.mem_powerset.mp source.2.1.2) source.2.2.1

private theorem source_full (source : Source (s := s) two) (piece : PositiveCumulantLayerIndex ell.1) :
    ((sourceSequence two source).pieces piece).1.data.IsFull :=
  errorSourceSequence_isFull two (identityRetained source.1) source.2.1.1
    (Finset.mem_powerset.mp source.2.1.2) source.2.2.1 source.2.2.2 piece

private theorem source_top (source : Source (s := s) two) :
    ((sourceSequence two source).pieces (equation587TerminalPositiveLayer ell)).1 = terminal source.1 :=
  errorSourceSequence_top two (identityRetained source.1) source.2.1.1
    (Finset.mem_powerset.mp source.2.1.2) source.2.2.1

private theorem source_whole_full (source : Source (s := s) two) :
    (sourceMolecule two source).molecule.data.IsFull := by
  change (Section15StructuralEngine.equation588CandidateMoleculeData (sourceSequence two source)).IsFull
  exact Section5ExceptionalTerminalCut.full_structuralCandidate_isFull
    (sourceSequence two source) (source_full two source)

private theorem source_whole_roots (source : Source (s := s) two) :
    (sourceMolecule two source).molecule.labels.rootLabelSet
      (sourceMolecule two source).molecule.data.layers = Finset.Icc 1 s :=
  (sourceSequence two source).terminalAnchoredCandidate_rootLabelSet

variable {d : ℕ} (hd : 2 ≤ d) (compatible : parameters.DimensionCompatible d)
  (terminalCap : s ≤ parameters.A ell.1)

include hd compatible terminalCap in
private theorem previous_cap (source : Source (s := s) two) :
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
      _ ≤ parameters.A ell.1 ^ (10 * parameters.scaleDimension) := pow_le_pow_right' ha (by omega)
  have particles : (terminal source.1).data.incidence.particleLineNumber =
      definition537Definition511FErrorParticleCount source.1.1 :=
    (terminal source.1).data.incidence.particleLineNumber_eq_lineCount.trans
      (errorAnchorFullSectorClass_native source.1.1 le_rfl (anchor source.1) (anchor_full source.1) 1
        (definition537Definition511FErrorParticleCount source.1.1 - s) le_rfl).2
  have particleBound : (terminal source.1).data.incidence.particleLineNumber ≤
      s * parameters.Lambda ell.1 * parameters.Lambda ell.1 := by
    rw [particles]
    exact definition537Definition511FErrorParticleCount_le source.1.1
  calc
    source.2.1.1.card ≤ (terminal source.1).labels.labelSet.card :=
      Finset.card_le_card (Finset.mem_powerset.mp source.2.1.2)
    _ = (terminal source.1).data.incidence.particleLineNumber := LineLabeling.card_labelSet _
    _ ≤ s * parameters.Lambda ell.1 * parameters.Lambda ell.1 := particleBound
    _ ≤ parameters.A ell.1 * parameters.Lambda ell.1 * parameters.Lambda ell.1 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ terminalCap)
    _ ≤ parameters.Lambda ell.1 * parameters.Lambda ell.1 * parameters.Lambda ell.1 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ haLambda)
    _ = parameters.Lambda ell.1 ^ 3 := by ring
    _ ≤ parameters.Lambda ell.1 ^ (10 * parameters.scaleDimension) := pow_le_pow_right' hlambda (by omega)
    _ = parameters.A (ell.1 - 1) := (parameters.A_previous_eq ell.1 bounds.1 bounds.2).symm

/-- The actual decorated splice, with its original top caps and complete
lower support, belongs to the full gain-preserving error target. -/
def identitySourceTargetRepresentative (source : Source (s := s) two) :
    InitialGainExactFErrorRootRepresentative (parameters.fParameters ell) (Finset.Icc 1 s) :=
  ⟨sourceMolecule two source,
    decoratedErrorSource_exactIsFErrorRepresentativeBounded two (identityRetained source.1)
      source.2.1.1 (Finset.mem_powerset.mp source.2.1.2) source.2.2.1 terminalCap
      (previous_cap two hd compatible terminalCap source),
    source_whole_full two source, source_whole_roots two source⟩

/-- The actual whole target retains the entire gain set in its quotient. -/
def identitySourceToRootClass (source : Source (s := s) two) :
    InitialGainExactFErrorRootClass (parameters.fParameters ell) (Finset.Icc 1 s) :=
  Quotient.mk _ (identitySourceTargetRepresentative two hd compatible terminalCap source)

private theorem source_eq_of_decoratedIso (first second : Source (s := s) two)
    (iso : InitialGainMoleculeIso (sourceMolecule two first) (sourceMolecule two second)) :
    first = second := by
  have topEquivalent : LabeledMoleculeEquivalent (terminalExact first.1).1 (terminalExact second.1).1 := by
    have recovered := full_terminalPiece_labeledIso (sourceSequence two first) (sourceSequence two second)
      (source_full two first) (source_full two second) iso.moleculeIso
    rw [source_top two first, source_top two second] at recovered
    exact ⟨recovered⟩
  have classes : first.1 = second.1 := Subtype.ext ((terminal_class first.1).symm.trans
    (((definition511FErrorClass_eq_iff (parameters.definition57ParametersAt ell) ell.1 s
      (terminalExact first.1) (terminalExact second.1)).mpr topEquivalent).trans (terminal_class second.1)))
  rcases first with ⟨firstClass, firstPrevious, first⟩
  rcases second with ⟨secondClass, secondPrevious, second⟩
  dsimp only at classes
  subst secondClass
  have same := fixedRetained_prefixChoice_eq two (identityRetained firstClass)
    ⟨⟨firstPrevious.1, Finset.mem_powerset.mp firstPrevious.2⟩, first.1⟩
    ⟨⟨secondPrevious.1, Finset.mem_powerset.mp secondPrevious.2⟩, second.1⟩
    first.2 second.2 iso
  rcases firstPrevious with ⟨firstH, firstIncluded⟩
  rcases secondPrevious with ⟨secondH, secondIncluded⟩
  have previousEq : firstH = secondH := congrArg (fun value => value.1.1) same
  subst secondH
  have sourceEq : first.1 = second.1 := eq_of_heq (Sigma.mk.inj same).2
  have fullEq : first = second := Subtype.ext sourceEq
  cases fullEq
  rfl

/-- The original terminal class is recovered before the complete H/prefix
recovery, so the injection applies to the whole original outer class sum. -/
theorem identitySourceToRootClass_injective :
    Function.Injective (identitySourceToRootClass (s := s) two hd compatible terminalCap) := by
  intro first second equal
  have equivalent : InitialGainMoleculeEquivalent (sourceMolecule two first) (sourceMolecule two second) :=
    Quotient.exact equal
  exact source_eq_of_decoratedIso two first second (Classical.choice equivalent)

private instance prefixFinite (H : Finset ℕ) : Finite (FullSource parameters (prefixLayer two) H) := by
  letI := sourceChoice_finite (normalizedSections parameters) (ell.1 - 1) H
  infer_instance
private instance sourceFinite : Finite (Source (s := s) two) := by
  letI : Finite (Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) := definition511FError_finite
  infer_instance
private instance sourceFintype : Fintype (Source (s := s) two) := Fintype.ofFinite _

/-- The finite image of precisely the actual supported error sources. -/
def identitySourceTargetImage :
    Finset (InitialGainExactFErrorRootClass (parameters.fParameters ell) (Finset.Icc 1 s)) :=
  Finset.univ.image (identitySourceToRootClass two hd compatible terminalCap)

/-- There is exactly one actual source per attained decorated error class. -/
theorem identitySource_sum_eq_image_sum
    (weight : InitialGainExactFErrorRootClass (parameters.fParameters ell) (Finset.Icc 1 s) → ℝ≥0∞) :
    (∑ source : Source (s := s) two, weight (identitySourceToRootClass two hd compatible terminalCap source)) =
      ∑ target ∈ identitySourceTargetImage two hd compatible terminalCap, weight target := by
  symm
  exact Finset.sum_image (fun _ _ _ _ equal => identitySourceToRootClass_injective two hd compatible terminalCap equal)

/-- Nonnegative enlargement to the full qualified error target has
coefficient one and assumes no target estimate or target finiteness. -/
theorem identitySource_sum_le_rootClass_tsum
    (weight : InitialGainExactFErrorRootClass (parameters.fParameters ell) (Finset.Icc 1 s) → ℝ≥0∞) :
    (∑ source : Source (s := s) two, weight (identitySourceToRootClass two hd compatible terminalCap source)) ≤
      ∑' target : InitialGainExactFErrorRootClass (parameters.fParameters ell) (Finset.Icc 1 s), weight target := by
  rw [identitySource_sum_eq_image_sum two hd compatible terminalCap weight]
  exact ENNReal.sum_le_tsum (identitySourceTargetImage two hd compatible terminalCap)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorSourceTarget
