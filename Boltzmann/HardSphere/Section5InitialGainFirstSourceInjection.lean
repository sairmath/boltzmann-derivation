module

public import Boltzmann.HardSphere.Section5InitialGainForestRelabeling
public import Boltzmann.HardSphere.Section5InitialGainRecursiveSource
public import Boltzmann.HardSphere.Section5FirstPieceInitialForestSourceInjection
public import Boltzmann.HardSphere.Equation587RegularSequenceTransport

/-!
# Faithful actual first sources with isolated initial gains

Attach the ordinary edges on the nonisolated support, and transport the
entire previous-label carrier into the chosen representative section.
Recovery uses that complete previous subset as well as the ordinary link
pairs. Consequently two sources with identical links but different isolated
gains are never identified. The target is the corrected recursive source
itself, with the original class and previous-line choices.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5InitialGainFirstSourceInjection

open Classical Boltzmann.Molecule
open Equation587OriginalClassSections
open Equation587OriginalRecursiveChoices (Sections layerCaps)
open Section5FirstPieceInitialForestAttachment
open Section5InitialGainForestRelabeling
open Section5InitialGainRecursiveSource (SourceChoice)
open scoped BigOperators ENNReal
noncomputable section

variable {caps : Definition57Parameters} {Q : Finset ℕ}

/-- Every original unlinked class, every admissible full previous subset,
and every corrected forest on that same subset. -/
def Source (selector : RepresentativeSection caps 1 Q) :=
  Σ cls : {cls : Definition511FAtRoot caps 1 Q //
    (selector.choose cls).1.data.incidence.linkCount = 0},
    Σ previous : {previous : Finset ℕ //
      Definition514RootDescendsIntoLabels (selector.choose cls.1).1 previous},
      Equation571InitialGainForest previous.1

private def oneLayer (M : Definition57ExactFAtRoot caps 1 Q) :
    Definition57OneLayerMolecule 1 where
  molecule := M.1
  layer_positive := M.2.1.1
  lowestLayer_eq := M.2.1.2.1.1
  highestLayer_eq := M.2.1.2.1.2

private theorem supportIncluded (selector : RepresentativeSection caps 1 Q)
    (source : Source selector) :
    source.2.2.linkSupport ⊆ (selector.choose source.1.1).1.labels.labelSet :=
  fun _ member => source.2.1.2.1 (Finset.mem_sdiff.mp member).1

private def member (selector : RepresentativeSection caps 1 Q) (source : Source selector) :
    Definition57ExactFAtRoot caps 1 Q :=
  ⟨(attached (oneLayer (selector.choose source.1.1)) source.2.2.linkForest
      (supportIncluded selector source) source.1.2).molecule,
    ((attached_qualifications (oneLayer (selector.choose source.1.1)) source.2.2.linkForest
      (supportIncluded selector source) source.1.2 caps Q).1).mpr
        (selector.choose source.1.1).2⟩

private def linkedClass (selector : RepresentativeSection caps 1 Q) (source : Source selector) :
    Definition511FAtRoot caps 1 Q :=
  definition511FAtRootClass caps 1 Q (member selector source)

private def representativeIso (selector : RepresentativeSection caps 1 Q)
    (source : Source selector) :
    LabeledMoleculeIso (member selector source).1
      (selector.choose (linkedClass selector source)).1 :=
  Classical.choice ((definition511FAtRootClass_eq_iff caps 1 Q _ _).mp
    (selector.class_choose (linkedClass selector source)).symm)

private def imageNames (H : Finset ℕ) (sigma : Equiv.Perm ℕ) :
    Equation571InitialVertex H ≃ Equation571InitialVertex (H.image sigma) :=
  Equiv.ofBijective
    (fun label => ⟨sigma label.1, Finset.mem_image.mpr ⟨label.1, label.2, rfl⟩⟩) (by
      constructor
      · intro first second equal
        exact Subtype.ext (sigma.injective (congrArg Subtype.val equal))
      · intro label
        obtain ⟨original, belongs, equal⟩ := Finset.mem_image.mp label.2
        exact ⟨⟨original, belongs⟩, Subtype.ext equal⟩)

private structure Witness {parameters : Proposition325Parameters}
    (selectors : Sections parameters) (Q : Finset ℕ)
    (source : Source (selectors 1 Q)) (target : SourceChoice selectors 1 Q) where
  iso : LabeledMoleculeIso (member (selectors 1 Q) source).1
    ((selectors 1 Q).choose target.1.1.1).1
  selected : ∀ line, (member (selectors 1 Q) source).1.labels line ∈ source.2.1.1 ↔
    ((selectors 1 Q).choose target.1.1.1).1.labels
      (iso.dataIso.incidenceIso.lineEquiv line) ∈
        (choiceLiteralEquiv (selectors 1 Q) target.1.1).2.1

private theorem liftLiteral {parameters : Proposition325Parameters}
    (selectors : Sections parameters) (Q : Finset ℕ)
    (source : Source (selectors 1 Q)) (literal : LiteralChoice (selectors 1 Q))
    (forest : Equation571InitialGainForest literal.2.1)
    (realizes : forest.linkForest.Realizes ((selectors 1 Q).choose literal.1).1)
    (iso : LabeledMoleculeIso (member (selectors 1 Q) source).1
      ((selectors 1 Q).choose literal.1).1)
    (selected : ∀ line, (member (selectors 1 Q) source).1.labels line ∈ source.2.1.1 ↔
      ((selectors 1 Q).choose literal.1).1.labels
        (iso.dataIso.incidenceIso.lineEquiv line) ∈ literal.2.1) :
    ∃ target : SourceChoice selectors 1 Q, Nonempty (Witness selectors Q source target) := by
  obtain ⟨choice, rfl⟩ := (choiceLiteralEquiv (selectors 1 Q)).surjective literal
  exact ⟨⟨⟨choice, forest⟩, realizes⟩, ⟨⟨iso, selected⟩⟩⟩

private theorem chosenSource_exists {parameters : Proposition325Parameters}
    (selectors : Sections parameters) (Q : Finset ℕ)
    (source : Source (selectors 1 Q)) :
    ∃ target : SourceChoice selectors 1 Q, Nonempty (Witness selectors Q source target) := by
  let selector := selectors 1 Q
  let first := (member selector source).1
  let last := (selector.choose (linkedClass selector source)).1
  let iso : LabeledMoleculeIso first last := representativeIso selector source
  obtain ⟨sigma, naming⟩ := Equiv.Perm.exists_extending_pair _ _ first.labels.injective
    (last.labels.injective.comp iso.dataIso.incidenceIso.lineEquiv.injective)
  let previous := source.2.1.1.image sigma
  let names := imageNames source.2.1.1 sigma
  let physical : PhysicalLabeledMoleculeIso (first.postcomposeLabels sigma) last :=
    ⟨iso.dataIso, fun line => (naming line).symm⟩
  have firstDescends : Definition514RootDescendsIntoLabels first source.2.1.1 :=
    source.2.1.2
  have descends : Definition514RootDescendsIntoLabels last previous :=
    (physical.definition514RootDescendsIntoLabels_iff previous).mpr
      ((definition514RootDescendsIntoLabels_postcomposeLabels_image_iff
        first source.2.1.1 sigma).mpr firstDescends)
  let literal : LiteralChoice selector := ⟨linkedClass selector source, previous, descends⟩
  let forest := relabelForest source.2.2 names
  have realizes : forest.linkForest.Realizes last :=
    (relabelForest_realizes_iff source.2.2 names first last iso.dataIso sigma
      (fun _ => rfl) (fun line => (naming line).symm)).mpr
        (attached_realizes (oneLayer (selector.choose source.1.1)) source.2.2.linkForest
          (supportIncluded selector source) source.1.2)
  apply liftLiteral selectors Q source literal forest realizes iso
  intro line
  change first.labels line ∈ source.2.1.1 ↔
    last.labels (iso.dataIso.incidenceIso.lineEquiv line) ∈ source.2.1.1.image sigma
  have named : sigma (first.labels line) = last.labels (iso.dataIso.incidenceIso.lineEquiv line) :=
    naming line
  rw [← named]
  constructor
  · intro belongs
    exact Finset.mem_image.mpr ⟨first.labels line, belongs, rfl⟩
  · intro belongs
    obtain ⟨label, member, equal⟩ := Finset.mem_image.mp belongs
    exact sigma.injective equal ▸ member

/-- The actual attached class, full previous subset and corrected forest
in the supplied original representative section. -/
def firstSource {parameters : Proposition325Parameters}
    (selectors : Sections parameters) (Q : Finset ℕ)
    (source : Source (selectors 1 Q)) : SourceChoice selectors 1 Q :=
  Classical.choose (chosenSource_exists selectors Q source)

private def witness {parameters : Proposition325Parameters}
    (selectors : Sections parameters) (Q : Finset ℕ)
    (source : Source (selectors 1 Q)) : Witness selectors Q source (firstSource selectors Q source) :=
  Classical.choice (Classical.choose_spec (chosenSource_exists selectors Q source))

/-- The complete physical isomorphism used by the actual source map. -/
def firstSource_iso {parameters : Proposition325Parameters}
    (selectors : Sections parameters) (Q : Finset ℕ) (source : Source (selectors 1 Q)) :
    LabeledMoleculeIso (member (selectors 1 Q) source).1
      ((selectors 1 Q).choose (firstSource selectors Q source).1.1.1).1 :=
  (witness selectors Q source).iso

/-- The same physical line map transports the entire original previous
subset, including every isolated gain vertex. -/
theorem firstSource_selected_iff {parameters : Proposition325Parameters}
    (selectors : Sections parameters) (Q : Finset ℕ) (source : Source (selectors 1 Q))
    (line : (member (selectors 1 Q) source).1.data.incidence.Line) :
    (member (selectors 1 Q) source).1.labels line ∈ source.2.1.1 ↔
      ((selectors 1 Q).choose (firstSource selectors Q source).1.1.1).1.labels
        ((firstSource_iso selectors Q source).dataIso.incidenceIso.lineEquiv line) ∈
          (choiceLiteralEquiv (selectors 1 Q) (firstSource selectors Q source).1.1).2.1 :=
  (witness selectors Q source).selected line

private theorem originalClass_eq (selector : RepresentativeSection caps 1 Q)
    (first second : Source selector)
    (iso : LabeledMoleculeIso (member selector first).1 (member selector second).1) :
    first.1.1 = second.1.1 := by
  let erased := Section5FirstPieceInitialForestSourceInjection.eraseAttachedIso
    (oneLayer (selector.choose first.1.1)) (oneLayer (selector.choose second.1.1))
    first.2.2.linkForest second.2.2.linkForest
    (supportIncluded selector first) (supportIncluded selector second) first.1.2 second.1.2 iso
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

private theorem source_eq_of_iso_selection (selector : RepresentativeSection caps 1 Q)
    (first second : Source selector)
    (iso : LabeledMoleculeIso (member selector first).1 (member selector second).1)
    (selected : ∀ line, (member selector first).1.labels line ∈ first.2.1.1 ↔
      (member selector second).1.labels (iso.dataIso.incidenceIso.lineEquiv line) ∈ second.2.1.1) :
    first = second := by
  have original := originalClass_eq selector first second iso
  rcases first with ⟨⟨firstClass, firstEmpty⟩, ⟨⟨H, firstDescends⟩, firstForest⟩⟩
  rcases second with ⟨⟨secondClass, secondEmpty⟩, ⟨⟨K, secondDescends⟩, secondForest⟩⟩
  change firstClass = secondClass at original
  cases original
  let M := oneLayer (selector.choose firstClass)
  have firstIncluded : firstForest.linkSupport ⊆ M.molecule.labels.labelSet :=
    fun _ belongs => firstDescends.1 (Finset.mem_sdiff.mp belongs).1
  have secondIncluded : secondForest.linkSupport ⊆ M.molecule.labels.labelSet :=
    fun _ belongs => secondDescends.1 (Finset.mem_sdiff.mp belongs).1
  let erased := Section5FirstPieceInitialForestSourceInjection.eraseAttachedIso M M
    firstForest.linkForest secondForest.linkForest firstIncluded secondIncluded firstEmpty secondEmpty iso
  have fixed (line : M.molecule.data.incidence.Line) :
      iso.dataIso.incidenceIso.lineEquiv line = line :=
    regularLinesFixed (selector.choose firstClass) erased line
  have previous : H = K := by
    apply Finset.Subset.antisymm
    · intro label belongs
      obtain ⟨line, naming⟩ := (M.molecule.labels.mem_labelSet label).mp (firstDescends.1 belongs)
      have read := selected line
      change M.molecule.labels line ∈ H ↔
        M.molecule.labels (iso.dataIso.incidenceIso.lineEquiv line) ∈ K at read
      rw [fixed line, naming] at read
      exact read.mp belongs
    · intro label belongs
      obtain ⟨line, naming⟩ := (M.molecule.labels.mem_labelSet label).mp (secondDescends.1 belongs)
      have read := selected line
      change M.molecule.labels line ∈ H ↔
        M.molecule.labels (iso.dataIso.incidenceIso.lineEquiv line) ∈ K at read
      rw [fixed line, naming] at read
      exact read.mpr belongs
  cases previous
  let physical : PhysicalLabeledMoleculeIso
      (attached M firstForest.linkForest firstIncluded firstEmpty).molecule
      (attached M secondForest.linkForest secondIncluded secondEmpty).molecule :=
    ⟨iso.dataIso, fun line => congrArg M.molecule.labels (fixed line)⟩
  have firstRealizes := attached_realizes M firstForest.linkForest firstIncluded firstEmpty
  have secondRealizes := attached_realizes M secondForest.linkForest secondIncluded secondEmpty
  have pairLabels : firstForest.linkForest.labelPairs = secondForest.linkForest.labelPairs :=
    firstRealizes.symm.trans
      ((equation571InitialLinkLabelPairs_eq_of_physicalIso physical).symm.trans secondRealizes)
  rw [linkForest_labelPairs, linkForest_labelPairs] at pairLabels
  have pairs : firstForest.pairs = secondForest.pairs :=
    Finset.image_injective (Sym2.map.injective Subtype.val_injective) pairLabels
  have forests : firstForest = secondForest := by
    cases firstForest
    cases secondForest
    cases pairs
    rfl
  cases forests
  rfl

private theorem recover {parameters : Proposition325Parameters}
    (selectors : Sections parameters) (Q : Finset ℕ)
    (first second : Source (selectors 1 Q)) (target : SourceChoice selectors 1 Q)
    (firstRead : Witness selectors Q first target) (secondRead : Witness selectors Q second target) :
    first = second := by
  apply source_eq_of_iso_selection (selectors 1 Q) first second
    (firstRead.iso.trans secondRead.iso.symm)
  intro line
  rw [firstRead.selected]
  have read := secondRead.selected
    (secondRead.iso.dataIso.incidenceIso.lineEquiv.symm
      (firstRead.iso.dataIso.incidenceIso.lineEquiv line))
  change ((selectors 1 Q).choose target.1.1.1).1.labels
      (firstRead.iso.dataIso.incidenceIso.lineEquiv line) ∈
        (choiceLiteralEquiv (selectors 1 Q) target.1.1).2.1 ↔
    (member (selectors 1 Q) second).1.labels
      (secondRead.iso.dataIso.incidenceIso.lineEquiv.symm
        (firstRead.iso.dataIso.incidenceIso.lineEquiv line)) ∈ second.2.1.1
  simpa only [Equiv.apply_symm_apply] using read.symm

/-- The original class, complete previous subset, and all forest pairs
are recovered from their actual first source with coefficient one. -/
theorem firstSource_injective {parameters : Proposition325Parameters}
    (selectors : Sections parameters) (Q : Finset ℕ) :
    Function.Injective (firstSource selectors Q) := by
  intro first second equal
  exact recover selectors Q first second (firstSource selectors Q second)
    (equal ▸ witness selectors Q first) (witness selectors Q second)

/-- The original fullness restriction survives the actual attachment and
representative change exactly. -/
theorem firstSource_full_iff {parameters : Proposition325Parameters}
    (selectors : Sections parameters) (Q : Finset ℕ) (source : Source (selectors 1 Q)) :
    ((selectors 1 Q).choose (firstSource selectors Q source).1.1.1).1.data.IsFull ↔
      ((selectors 1 Q).choose source.1.1).1.data.IsFull :=
  (firstSource_iso selectors Q source).dataIso.isFull_iff.trans
    (attached_full_and_roots (oneLayer ((selectors 1 Q).choose source.1.1))
      source.2.2.linkForest (supportIncluded (selectors 1 Q) source) source.1.2).1

/-- The corrected first-layer source sum enlarges to the complete actual
recursive source sum with coefficient one, without an integrability premise. -/
theorem source_sum_le_firstSource_sum {parameters : Proposition325Parameters}
    (selectors : Sections parameters) (Q : Finset ℕ)
    (weight : SourceChoice selectors 1 Q → ℝ≥0∞) :
    ∑' source : Source (selectors 1 Q), weight (firstSource selectors Q source) ≤
      ∑' target : SourceChoice selectors 1 Q, weight target := by
  letI : Finite (SourceChoice selectors 1 Q) :=
    Section5InitialGainRecursiveSource.sourceChoice_finite selectors 1 Q
  letI : Finite (Source (selectors 1 Q)) :=
    Finite.of_injective (firstSource selectors Q) (firstSource_injective selectors Q)
  letI : Fintype (SourceChoice selectors 1 Q) := Fintype.ofFinite _
  letI : Fintype (Source (selectors 1 Q)) := Fintype.ofFinite _
  simp only [tsum_fintype]
  calc
    _ = ∑ target ∈ Finset.univ.image (firstSource selectors Q), weight target := by
      symm
      exact Finset.sum_image (fun _ _ _ _ equal => firstSource_injective selectors Q equal)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro _ _ _
      exact zero_le

end
end Boltzmann.HardSphere.Section5InitialGainFirstSourceInjection
