module

public import Boltzmann.HardSphere.Section5FirstPieceInitialForestSourceInjection
public import Boltzmann.HardSphere.Section5FirstExceptionalSourceInjection

/-!
# Attaching first-layer forests to the original error source

Keep the original normalized error class, every previous-label subset,
and every literal full-support forest. Attachment supplies the initial
links and changes the complete class. The forest then follows the actual
line map to the normalized representative of this new error class.

The previous set is never required to satisfy regular root descent. The
existing exact-error line rigidity, after erasing the newly attached links,
recovers the original class, previous set and forest. The resulting realized
source is precisely the input of the existing first exceptional injection;
its bounded-error qualification and final coefficient-one bound are reused.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5FirstPieceInitialForestErrorSourceInjection

open Classical Boltzmann.Molecule
open Section5FirstPieceInitialForestAttachment Section5InitialForestRelabeling
open scoped BigOperators ENNReal
noncomputable section

variable {caps : Definition57Parameters} {ell s : ℕ}

private abbrev representative (cls : Definition511FError caps ell s) :=
  definition511FErrorRemark513ChosenNormalizedRepresentative caps ell s cls

/-- The original no-initial-link error classes, ALL original previous
subsets, and literal forests. No regular descent condition is added. -/
def Source (caps : Definition57Parameters) (ell s : ℕ) :=
  Σ cls : {cls : Definition511FError caps ell s //
    (representative cls).1.data.incidence.linkCount = 0},
    Σ previous : {previous : Finset ℕ // previous ⊆ (representative cls.1).1.labels.labelSet},
      Equation571InitialForestSummand previous.1

private abbrev RealizedSource (caps : Definition57Parameters) (ell s : ℕ) :=
  Σ cls : Definition511FError caps ell s,
    Σ previous : {previous : Finset ℕ // previous ⊆ (representative cls).1.labels.labelSet},
      {forest : Equation571InitialForestSummand previous.1 // forest.Realizes (representative cls).1}

private def oneLayer (first : ell = 1) (M : Definition57ExactFError caps ell s) :
    Definition57OneLayerMolecule 1 where
  molecule := M.1
  layer_positive := le_rfl
  lowestLayer_eq := M.2.1.2.1.1.trans first
  highestLayer_eq := M.2.1.2.1.2.trans first

private def member (first : ell = 1) (source : Source caps ell s) :
    Definition57ExactFError caps ell s :=
  ⟨(attached (oneLayer first (representative source.1.1)) source.2.2 source.2.1.2 source.1.2).molecule, by
    have original : Definition57ExactIsFErrorRepresentativeAtRoot caps 1 (Finset.Icc 1 s)
        (representative source.1.1).1 := by
      apply (definition57ExactIsFErrorRepresentativeAtRoot_Icc_iff caps 1 s _).mpr
      simpa only [first] using (representative source.1.1).2
    have linked := ((attached_qualifications (oneLayer first (representative source.1.1))
      source.2.2 source.2.1.2 source.1.2 caps (Finset.Icc 1 s)).2.1).mpr original
    simpa only [first] using
      (definition57ExactIsFErrorRepresentativeAtRoot_Icc_iff caps 1 s _).mp linked⟩

private def linkedClass (first : ell = 1) (source : Source caps ell s) : Definition511FError caps ell s :=
  definition511FErrorClass caps ell s (member first source)

private theorem originalClass_eq (first : ell = 1) (left right : Source caps ell s)
    (same : linkedClass first left = linkedClass first right) : left.1.1 = right.1.1 := by
  obtain ⟨iso⟩ := (definition511FErrorClass_eq_iff caps ell s
    (member first left) (member first right)).mp same
  have erased := Section5FirstPieceInitialForestSourceInjection.eraseAttachedIso
    (oneLayer first (representative left.1.1)) (oneLayer first (representative right.1.1))
    left.2.2 right.2.2 left.2.1.2 right.2.1.2 left.1.2 right.1.2 iso
  have classes := (definition511FErrorClass_eq_iff caps ell s
    (representative left.1.1) (representative right.1.1)).mpr ⟨erased⟩
  exact (definition511FErrorClass_chosenNormalizedRepresentative caps ell s left.1.1).symm.trans
    (classes.trans (definition511FErrorClass_chosenNormalizedRepresentative caps ell s right.1.1))

private theorem linkedClass_injective (first : ell = 1) : Function.Injective (linkedClass (caps := caps) (s := s) first) := by
  intro left right same
  have original := originalClass_eq first left right same
  rcases left with ⟨⟨leftClass, leftEmpty⟩, ⟨⟨H, leftIncluded⟩, leftForest⟩⟩
  rcases right with ⟨⟨rightClass, rightEmpty⟩, ⟨⟨K, rightIncluded⟩, rightForest⟩⟩
  change leftClass = rightClass at original
  cases original
  obtain ⟨iso⟩ := (definition511FErrorClass_eq_iff caps ell s _ _).mp same
  let M := oneLayer first (representative leftClass)
  let erased := Section5FirstPieceInitialForestSourceInjection.eraseAttachedIso M M
    leftForest rightForest leftIncluded rightIncluded leftEmpty rightEmpty iso
  have fixed (line : (representative leftClass).1.data.incidence.Line) :
      erased.dataIso.incidenceIso.lineEquiv line = line :=
    rootFixedLineAutomorphismRigidAt_of_exactError (representative leftClass).2 erased.dataIso
      (fun root isRoot => (representative leftClass).1.labels.injective (erased.rootLabel_map root isRoot)) line
  let physical : PhysicalLabeledMoleculeIso
      (attached M leftForest leftIncluded leftEmpty).molecule
      (attached M rightForest rightIncluded rightEmpty).molecule := {
    dataIso := iso.dataIso
    label_map := fun line => congrArg (representative leftClass).1.labels (fixed line) }
  have moved := (leftForest.realizes_iff_of_physicalIso physical).mpr
    (attached_realizes M leftForest leftIncluded leftEmpty)
  have rightRealizes := attached_realizes M rightForest rightIncluded rightEmpty
  have support : H = K := (leftForest.initialLinkLabelSet_eq_of_realizes _ moved).symm.trans
    (rightForest.initialLinkLabelSet_eq_of_realizes _ rightRealizes)
  cases support
  have forests := Equation571InitialForestSummand.eq_of_realizes _ leftForest rightForest moved rightRealizes
  cases forests
  rfl

private def chosenIso (first : ell = 1) (source : Source caps ell s) :
    LabeledMoleculeIso (member first source).1 (representative (linkedClass first source)).1 :=
  Classical.choice ((definition511FErrorClass_eq_iff caps ell s
    (member first source) (representative (linkedClass first source))).mp
      (definition511FErrorClass_chosenNormalizedRepresentative caps ell s (linkedClass first source)).symm)

private def chosenNames (first : ell = 1) (source : Source caps ell s) :
    LineLabeling (member first source).1.data.incidence ℕ :=
  ⟨(chosenIso first source).dataIso.incidenceIso.lineEquiv.toEmbedding.trans
    (representative (linkedClass first source)).1.labels.toEmbedding⟩

private def chosenPrevious (first : ell = 1) (source : Source caps ell s) : Finset ℕ :=
  ((member first source).1.labels.linesLabeledBy source.2.1.1).image (chosenNames first source)

private theorem chosenPrevious_included (first : ell = 1) (source : Source caps ell s) :
    chosenPrevious first source ⊆ (representative (linkedClass first source)).1.labels.labelSet := by
  intro label belongs
  obtain ⟨line, _selected, rfl⟩ := Finset.mem_image.mp belongs
  exact ((representative (linkedClass first source)).1.labels.mem_labelSet _).mpr
    ⟨(chosenIso first source).dataIso.incidenceIso.lineEquiv line, rfl⟩

private theorem chosenPrevious_named (first : ell = 1) (source : Source caps ell s) :
    chosenPrevious first source ⊆ (chosenNames first source).labelSet := by
  intro label belongs
  obtain ⟨line, _selected, rfl⟩ := Finset.mem_image.mp belongs
  exact ((chosenNames first source).mem_labelSet _).mpr ⟨line, rfl⟩

private theorem chosenPrevious_lines (first : ell = 1) (source : Source caps ell s) :
    (chosenNames first source).linesLabeledBy (chosenPrevious first source) =
      (member first source).1.labels.linesLabeledBy source.2.1.1 := by
  ext line
  rw [(chosenNames first source).mem_linesLabeledBy]
  change (chosenNames first source) line ∈
    ((member first source).1.labels.linesLabeledBy source.2.1.1).image (chosenNames first source) ↔ _
  simp only [Finset.mem_image, (chosenNames first source).injective.eq_iff, exists_eq_right]

private def previousEquiv (first : ell = 1) (source : Source caps ell s) :
    Equation571InitialVertex source.2.1.1 ≃ Equation571InitialVertex (chosenPrevious first source) :=
  Section5MarkedCoordinateRelabeling.previousLabelEquiv (member first source).1 (chosenNames first source)
    source.2.1.1 (chosenPrevious first source) source.2.1.2
    (chosenPrevious_named first source) (chosenPrevious_lines first source)

private theorem chosenForest_realizes (first : ell = 1) (source : Source caps ell s) :
    (relabelForest source.2.2 (previousEquiv first source)).Realizes
      (representative (linkedClass first source)).1 := by
  have renamed := relabelForest_realizes (member first source).1 (chosenNames first source)
    source.2.1.2 (chosenPrevious_named first source) (chosenPrevious_lines first source) source.2.2
    (attached_realizes (oneLayer first (representative source.1.1)) source.2.2 source.2.1.2 source.1.2)
  let physical : PhysicalLabeledMoleculeIso
      (Section5MarkedCoordinateRelabeling.relabel (member first source).1 (chosenNames first source))
      (representative (linkedClass first source)).1 := {
    dataIso := (chosenIso first source).dataIso
    label_map := fun _ => rfl }
  exact ((relabelForest source.2.2 (previousEquiv first source)).realizes_iff_of_physicalIso physical).mpr renamed

/-- The actual realized source on the existing chosen normalized error
representative. Its H0 and every forest pair follow the same physical line
map; this has exactly the existing first exceptional source's Sigma type. -/
def chosenSource (first : ell = 1) (source : Source caps ell s) : RealizedSource caps ell s :=
  ⟨linkedClass first source, ⟨chosenPrevious first source, chosenPrevious_included first source⟩,
    ⟨relabelForest source.2.2 (previousEquiv first source), chosenForest_realizes first source⟩⟩

/-- Complete original error sources remain distinct after attachment and
normalization. ALL previous subsets are retained, without root descent. -/
theorem chosenSource_injective (first : ell = 1) :
    Function.Injective (chosenSource (caps := caps) (s := s) first) := by
  intro left right same
  exact linkedClass_injective first (congrArg Sigma.fst same)

/-- Fullness of the actual chosen linked error piece is exactly the original
piece's fullness. The fixed source restriction therefore transports directly. -/
theorem chosenSource_full_iff (first : ell = 1) (source : Source caps ell s) :
    (representative (chosenSource first source).1).1.data.IsFull ↔
      (representative source.1.1).1.data.IsFull :=
  (chosenIso first source).dataIso.isFull_iff.trans
    (attached_full_and_roots (oneLayer first (representative source.1.1))
      source.2.2 source.2.1.2 source.1.2).1

private abbrev FullSource (caps : Definition57Parameters) (ell s : ℕ) :=
  {source : Source caps ell s // (representative source.1.1).1.data.IsFull}

private abbrev FullRealizedSource (caps : Definition57Parameters) (ell s : ℕ) :=
  {source : RealizedSource caps ell s // (representative source.1).1.data.IsFull}

private def fullChosenSource (first : ell = 1) (source : FullSource caps ell s) :
    FullRealizedSource caps ell s :=
  ⟨chosenSource first source.1, (chosenSource_full_iff first source.1).mpr source.2⟩

private theorem fullChosenSource_injective (first : ell = 1) :
    Function.Injective (fullChosenSource (caps := caps) (s := s) first) := by
  intro left right same
  exact Subtype.ext (chosenSource_injective first (congrArg Subtype.val same))

variable {parameters : Proposition325Parameters}
  {layer : PositiveCumulantLayerIndex parameters.L}

/-- Compose with the already proved first exceptional source injection.
The original root cap and exact bounded error root fiber are unchanged. -/
def attachedSourceToErrorRootFiber (first : layer.1 = 1) (rootCap : s ≤ parameters.A layer.1)
    (source : FullSource (parameters.definition57ParametersAt layer) layer.1 s) :
    ExactDefinition320FErrorRootFiber (parameters.fParameters layer) (Finset.Icc 1 s) :=
  Section15StructuralEngine.Section5FirstExceptionalSourceInjection.firstSourceToErrorRootFiber
    first rootCap (fullChosenSource first source)

/-- No new first exceptional injection proof is needed: the two existing
faithful maps compose on the original complete source domain. -/
theorem attachedSourceToErrorRootFiber_injective (first : layer.1 = 1) (rootCap : s ≤ parameters.A layer.1) :
    Function.Injective (attachedSourceToErrorRootFiber (s := s) first rootCap) := by
  intro left right same
  apply fullChosenSource_injective first
  exact Section15StructuralEngine.Section5FirstExceptionalSourceInjection.firstSourceToErrorRootFiber_injective
    first rootCap same

private instance marksFintype (labels : Finset ℕ) : Fintype {previous : Finset ℕ // previous ⊆ labels} :=
  Fintype.subtype labels.powerset (fun _ => Finset.mem_powerset)

private instance sourceFinite : Finite (Source caps ell s) := by
  letI : Finite (Definition511FError caps ell s) := definition511FError_finite
  letI (labels : Finset ℕ) : Finite (Equation571InitialForestSummand labels) :=
    Equation571InitialForestSummand.finite labels
  unfold Source
  infer_instance

private instance realizedSourceFinite : Finite (RealizedSource caps ell s) := by
  letI : Finite (Definition511FError caps ell s) := definition511FError_finite
  letI (labels : Finset ℕ) : Finite (Equation571InitialForestSummand labels) :=
    Equation571InitialForestSummand.finite labels
  unfold RealizedSource
  infer_instance

private instance fullSourceFintype : Fintype (FullSource caps ell s) := Fintype.ofFinite _
private instance fullRealizedSourceFintype : Fintype (FullRealizedSource caps ell s) := Fintype.ofFinite _
private instance targetFintype :
    Fintype (ExactDefinition320FErrorRootFiber (parameters.fParameters layer) (Finset.Icc 1 s)) := Fintype.ofFinite _

/-- The actual no-link class/ALL-H0/forest expansion enlarges with coefficient
one to the original bounded error root-fiber sum. Infinite nonnegative
majorants are allowed; the existing final error-source bound is reused. -/
theorem full_source_sum_le_errorRootFiber_sum (first : layer.1 = 1) (rootCap : s ≤ parameters.A layer.1)
    (weight : ExactDefinition320FErrorRootFiber (parameters.fParameters layer) (Finset.Icc 1 s) → ℝ≥0∞) :
    (∑ source : FullSource (parameters.definition57ParametersAt layer) layer.1 s,
      weight (attachedSourceToErrorRootFiber first rootCap source)) ≤ ∑ target, weight target := by
  let targetWeight := fun source : FullRealizedSource (parameters.definition57ParametersAt layer) layer.1 s =>
    weight (Section15StructuralEngine.Section5FirstExceptionalSourceInjection.firstSourceToErrorRootFiber
      first rootCap source)
  have enlarge : (∑ source : FullSource (parameters.definition57ParametersAt layer) layer.1 s,
      targetWeight (fullChosenSource first source)) ≤ ∑ source, targetWeight source := by
    calc
      _ = ∑ source ∈ Finset.univ.image (fullChosenSource first), targetWeight source := by
        symm
        exact Finset.sum_image (fun _ _ _ _ same => fullChosenSource_injective first same)
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro _ _ _
        exact zero_le
  exact enlarge.trans
    (Section15StructuralEngine.Section5FirstExceptionalSourceInjection.first_full_source_sum_le_errorRootFiber_sum
      first rootCap weight)

end
end Boltzmann.HardSphere.Section5FirstPieceInitialForestErrorSourceInjection
