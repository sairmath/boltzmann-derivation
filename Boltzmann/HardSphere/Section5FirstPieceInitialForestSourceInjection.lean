module

public import Boltzmann.HardSphere.Section5FirstPieceInitialForestAttachment
public import Boltzmann.HardSphere.Equation587OriginalTreeRelabeling
public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailResidualFaithfulnessProved

/-!
# Actual first regular sources after attaching the literal initial forest

The original no-initial-link class, its admissible previous-label subset,
and its literal forest map to the original realized SourceChoice carrier.
The target is chosen in the supplied original representative section.
Attachment changes the complete class; it is not a representative change.

To prove coefficient-one faithfulness, first erase both new link carriers
from a proposed attached isomorphism. The fixed original section then gives
one original molecule. Its rooted-component clause and the existing exact
line rigidity fix every physical line, recovering the whole literal forest
and its support. The final representative change uses the existing actual
choice/forest transport. This regular consumer keeps precisely the original
root-descent condition; it makes no restriction or claim about error marks.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5FirstPieceInitialForestSourceInjection

open Classical Boltzmann.Molecule
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
open Equation587OriginalRootRelabeling Equation587OriginalChoiceNaturality
open Section5InitialForestRelabeling Section5FirstPieceInitialForestAttachment
open scoped BigOperators ENNReal
noncomputable section

variable {caps : Definition57Parameters} {Q : Finset ℕ}

/-- The actual first regular expansion before attachment: an original
no-link class, every original admissible previous subset, and every literal
full-support forest on that subset. -/
def Source (selector : RepresentativeSection caps 1 Q) :=
  Σ cls : {cls : Definition511FAtRoot caps 1 Q //
    (selector.choose cls).1.data.incidence.linkCount = 0},
    Σ previous : {previous : Finset ℕ //
      Definition514RootDescendsIntoLabels (selector.choose cls.1).1 previous},
      Equation571InitialForestSummand previous.1

private def oneLayer (M : Definition57ExactFAtRoot caps 1 Q) :
    Definition57OneLayerMolecule 1 where
  molecule := M.1
  layer_positive := M.2.1.1
  lowestLayer_eq := M.2.1.2.1.1
  highestLayer_eq := M.2.1.2.1.2

private def member (selector : RepresentativeSection caps 1 Q) (source : Source selector) :
    Definition57ExactFAtRoot caps 1 Q :=
  ⟨(attached (oneLayer (selector.choose source.1.1)) source.2.2 source.2.1.2.1 source.1.2).molecule,
    ((attached_qualifications (oneLayer (selector.choose source.1.1)) source.2.2
      source.2.1.2.1 source.1.2 caps Q).1).mpr (selector.choose source.1.1).2⟩

private def linkedClass (selector : RepresentativeSection caps 1 Q) (source : Source selector) :
    Definition511FAtRoot caps 1 Q :=
  definition511FAtRootClass caps 1 Q (member selector source)

/-- Erase only the two newly attached initial-link carriers from a complete
isomorphism. Both original pieces have no links; all physical line, edge,
port, atom and root-label maps are retained. The error first-source consumer
uses this same recovery without a regular root-descent premise. -/
def eraseAttachedIso (M N : Definition57OneLayerMolecule 1)
    {H K : Finset ℕ} (first : Equation571InitialForestSummand H)
    (second : Equation571InitialForestSummand K)
    (firstIncluded : H ⊆ M.molecule.labels.labelSet)
    (secondIncluded : K ⊆ N.molecule.labels.labelSet)
    (firstEmpty : M.molecule.data.incidence.linkCount = 0)
    (secondEmpty : N.molecule.data.incidence.linkCount = 0)
    (iso : LabeledMoleculeIso (attached M first firstIncluded firstEmpty).molecule
      (attached N second secondIncluded secondEmpty).molecule) :
    LabeledMoleculeIso M.molecule N.molecule where
  dataIso := {
    incidenceIso := {
      atomEquiv := iso.dataIso.incidenceIso.atomEquiv
      edgeEquiv := iso.dataIso.incidenceIso.edgeEquiv
      portEquiv := iso.dataIso.incidenceIso.portEquiv
      lineEquiv := iso.dataIso.incidenceIso.lineEquiv
      linkEquiv := Identity.equivFin.trans
        ((finCongr (firstEmpty.trans secondEmpty.symm)).trans Identity.equivFin.symm)
      atomKind_map := iso.dataIso.incidenceIso.atomKind_map
      edgeForm_map := iso.dataIso.incidenceIso.edgeForm_map
      portEdge_map := iso.dataIso.incidenceIso.portEdge_map
      portAtom_map := iso.dataIso.incidenceIso.portAtom_map
      portSide_map := iso.dataIso.incidenceIso.portSide_map
      lineOfEdge_map := iso.dataIso.incidenceIso.lineOfEdge_map }
    bounds_eq := iso.dataIso.bounds_eq
    atomLayer_map := iso.dataIso.atomLayer_map
    startLayer_map := iso.dataIso.startLayer_map
    finishLayer_map := iso.dataIso.finishLayer_map
    linkEnds_map := fun link => (finCongr firstEmpty (Identity.equivFin link)).elim0 }
  rootLabel_map := iso.rootLabel_map

private theorem originalClass_eq (selector : RepresentativeSection caps 1 Q)
    (first second : Source selector) (same : linkedClass selector first = linkedClass selector second) :
    first.1.1 = second.1.1 := by
  obtain ⟨iso⟩ := (definition511FAtRootClass_eq_iff caps 1 Q
    (member selector first) (member selector second)).mp same
  have erased := eraseAttachedIso
    (oneLayer (selector.choose first.1.1)) (oneLayer (selector.choose second.1.1))
    first.2.2 second.2.2 first.2.1.2.1 second.2.1.2.1 first.1.2 second.1.2 iso
  have classes := (definition511FAtRootClass_eq_iff caps 1 Q
    (selector.choose first.1.1) (selector.choose second.1.1)).mpr ⟨erased⟩
  exact (selector.class_choose first.1.1).symm.trans
    (classes.trans (selector.class_choose second.1.1))

private theorem regularLinesFixed (M : Definition57ExactFAtRoot caps 1 Q)
    (iso : LabeledMoleculeIso M.1 M.1) (line : M.1.data.incidence.Line) :
    iso.dataIso.incidenceIso.lineEquiv line = line := by
  obtain ⟨root, rootMem, same⟩ :=
    M.2.1.2.2.2.1 (definition57ExactComponentOfLine M.1 line)
  exact fixedLineActionPropagatesAcrossExactComponent M.1 iso.dataIso root line
    (M.1.labels.injective (iso.rootLabel_map root rootMem)) same

private theorem linkedClass_injective (selector : RepresentativeSection caps 1 Q) :
    Function.Injective (linkedClass selector) := by
  intro first second same
  have original := originalClass_eq selector first second same
  rcases first with ⟨⟨firstClass, firstEmpty⟩, ⟨⟨H, firstDescends⟩, firstForest⟩⟩
  rcases second with ⟨⟨secondClass, secondEmpty⟩, ⟨⟨K, secondDescends⟩, secondForest⟩⟩
  change firstClass = secondClass at original
  cases original
  obtain ⟨iso⟩ := (definition511FAtRootClass_eq_iff caps 1 Q _ _).mp same
  let M := oneLayer (selector.choose firstClass)
  let erased := eraseAttachedIso M M firstForest secondForest
    firstDescends.1 secondDescends.1 firstEmpty secondEmpty iso
  let physical : PhysicalLabeledMoleculeIso
      (attached M firstForest firstDescends.1 firstEmpty).molecule
      (attached M secondForest secondDescends.1 secondEmpty).molecule := {
    dataIso := iso.dataIso
    label_map := fun line => congrArg (selector.choose firstClass).1.labels
      (regularLinesFixed (selector.choose firstClass) erased line) }
  have firstRealizes := attached_realizes M firstForest firstDescends.1 firstEmpty
  have secondRealizes := attached_realizes M secondForest secondDescends.1 secondEmpty
  have moved := (firstForest.realizes_iff_of_physicalIso physical).mpr firstRealizes
  have support : H = K :=
    (firstForest.initialLinkLabelSet_eq_of_realizes _ moved).symm.trans
      (secondForest.initialLinkLabelSet_eq_of_realizes _ secondRealizes)
  cases support
  have forests := Equation571InitialForestSummand.eq_of_realizes _
    firstForest secondForest moved secondRealizes
  cases forests
  rfl

private def localSection (selector : RepresentativeSection caps 1 Q) (source : Source selector) :
    RepresentativeSection caps 1 Q where
  choose cls := if cls = linkedClass selector source then member selector source else selector.choose cls
  class_choose cls := by
    split
    · next same => exact same.symm
    · exact selector.class_choose cls

private theorem localSection_chosen (selector : RepresentativeSection caps 1 Q) (source : Source selector) :
    (localSection selector source).choose (linkedClass selector source) = member selector source := by
  change (if linkedClass selector source = linkedClass selector source then _ else _) = _
  exact ite_eq_left rfl

private theorem literalChoice_exists (selector : RepresentativeSection caps 1 Q)
    (literal : LiteralChoice selector)
    (forest : Equation571InitialForestSummand literal.2.1)
    (realizes : forest.Realizes (selector.choose literal.1).1) :
    ∃ choice : Choice selector,
      ∃ lower : Equation571InitialForestSummand (choiceLiteralEquiv selector choice).2.1,
        lower.Realizes (selector.choose choice.1).1 ∧ choice.1 = literal.1 := by
  obtain ⟨choice, rfl⟩ := (choiceLiteralEquiv selector).surjective literal
  exact ⟨choice, forest, realizes, rfl⟩

private theorem chosenSource_exists {parameters : Proposition325Parameters}
    (selectors : Sections parameters) (Q : Finset ℕ)
    (source : Source (selectors 1 Q)) :
    ∃ target : SourceChoice selectors 1 Q,
      target.1.1.1 = rootClassEquiv (Equiv.refl {label : ℕ // label ∈ Q})
        (linkedClass (selectors 1 Q) source) ∧
      (((selectors 1 Q).choose target.1.1.1).1.data.IsFull ↔
        ((selectors 1 Q).choose source.1.1).1.data.IsFull) := by
  let temporary := localSection (selectors 1 Q) source
  have chosen : temporary.choose (linkedClass (selectors 1 Q) source) = member (selectors 1 Q) source :=
    localSection_chosen (selectors 1 Q) source
  let literal : LiteralChoice temporary :=
    ⟨linkedClass (selectors 1 Q) source, source.2.1.1, by
      rw [chosen]
      exact ((attached_qualifications (oneLayer ((selectors 1 Q).choose source.1.1))
        source.2.2 source.2.1.2.1 source.1.2 (layerCaps parameters 1) Q).2.2).mpr source.2.1.2⟩
  have realizes : source.2.2.Realizes (temporary.choose literal.1).1 := by
    change source.2.2.Realizes (temporary.choose (linkedClass (selectors 1 Q) source)).1
    rw [chosen]
    exact attached_realizes (oneLayer ((selectors 1 Q).choose source.1.1))
      source.2.2 source.2.1.2.1 source.1.2
  obtain ⟨choice, forest, realization, classEq⟩ := literalChoice_exists temporary literal source.2.2 realizes
  let names := Equiv.refl {label : ℕ // label ∈ Q}
  let targetChoice := rootChoiceEquiv temporary (selectors 1 Q) names choice
  let targetForest := relabelForest forest (choicePreviousEquiv temporary (selectors 1 Q) names choice)
  let target : SourceChoice selectors 1 Q :=
    ⟨⟨targetChoice, targetForest⟩,
      (choice_forest_realizes_iff temporary (selectors 1 Q) names choice forest).mpr realization⟩
  refine ⟨target, ?_, ?_⟩
  · exact (rootChoiceEquiv_class temporary (selectors 1 Q) names choice).trans
      (congrArg (rootClassEquiv names) classEq)
  · have originalFull : (temporary.choose choice.1).1.data.IsFull ↔
        ((selectors 1 Q).choose source.1.1).1.data.IsFull := by
      rw [classEq]
      change (temporary.choose (linkedClass (selectors 1 Q) source)).1.data.IsFull ↔ _
      rw [chosen]
      exact (attached_full_and_roots (oneLayer ((selectors 1 Q).choose source.1.1))
        source.2.2 source.2.1.2.1 source.1.2).1
    exact (choiceDataIso temporary (selectors 1 Q) names choice).isFull_iff.trans originalFull

/-- Attach the actual literal forest and transport the new linked class
and its forest into the supplied original first-layer source section. -/
def firstSource {parameters : Proposition325Parameters}
    (selectors : Sections parameters) (Q : Finset ℕ)
    (source : Source (selectors 1 Q)) : SourceChoice selectors 1 Q :=
  Classical.choose (chosenSource_exists selectors Q source)

/-- The complete original class/subset/forest source is recovered from
its chosen linked first source. There is no automorphism multiplicity. -/
theorem firstSource_injective {parameters : Proposition325Parameters}
    (selectors : Sections parameters) (Q : Finset ℕ) :
    Function.Injective (firstSource selectors Q) := by
  intro first second same
  apply linkedClass_injective (selectors 1 Q)
  apply (rootClassEquiv (Equiv.refl {label : ℕ // label ∈ Q})).injective
  exact (Classical.choose_spec (chosenSource_exists selectors Q first)).1.symm.trans
    ((congrArg (fun source : SourceChoice selectors 1 Q => source.1.1.1) same).trans
      (Classical.choose_spec (chosenSource_exists selectors Q second)).1)

/-- The new chosen first piece is full exactly when the original unlinked
piece is full. The actual first-source restriction therefore loses no full
source and introduces none. -/
theorem firstSource_full_iff {parameters : Proposition325Parameters}
    (selectors : Sections parameters) (Q : Finset ℕ) (source : Source (selectors 1 Q)) :
    (((selectors 1 Q).choose (firstSource selectors Q source).1.1.1).1.data.IsFull ↔
      ((selectors 1 Q).choose source.1.1).1.data.IsFull) :=
  (Classical.choose_spec (chosenSource_exists selectors Q source)).2

private instance sourceFinite (selector : RepresentativeSection caps 1 Q) : Finite (Source selector) := by
  letI : Finite (Definition511FAtRoot caps 1 Q) := definition511FAtRoot_finite
  exact Finite.of_injective (linkedClass selector) (linkedClass_injective selector)

private instance sourceFintype (selector : RepresentativeSection caps 1 Q) : Fintype (Source selector) :=
  Fintype.ofFinite _

private instance targetFintype {parameters : Proposition325Parameters}
    (selectors : Sections parameters) (Q : Finset ℕ) : Fintype (SourceChoice selectors 1 Q) := by
  letI := sourceChoice_finite selectors 1 Q
  exact Fintype.ofFinite _

/-- The first-layer expansion enlarges to the entire original realized
source sum with coefficient one. The weight may be an infinite positive
majorant; no integrability or geometric measurability premise is used. -/
theorem source_sum_le_firstSource_sum {parameters : Proposition325Parameters}
    (selectors : Sections parameters) (Q : Finset ℕ)
    (weight : SourceChoice selectors 1 Q → ℝ≥0∞) :
    ∑ source : Source (selectors 1 Q), weight (firstSource selectors Q source) ≤
      ∑ target : SourceChoice selectors 1 Q, weight target := by
  classical
  calc
    _ = ∑ target ∈ Finset.univ.image (firstSource selectors Q), weight target := by
      symm
      exact Finset.sum_image (fun _ _ _ _ equal => firstSource_injective selectors Q equal)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro _ _ _
      exact zero_le

end
end Boltzmann.HardSphere.Section5FirstPieceInitialForestSourceInjection
