module

public import Boltzmann.HardSphere.Equation587OriginalClassSections
public import Boltzmann.HardSphere.Definition57PostcomposeLabelsCarrierInvariance
public import Mathlib.Logic.Equiv.Fintype

/-!
# Original class transport between actual incoming root carriers

An actual equivalence between finite root-label carriers extends to an
ambient label permutation. Relabel every representative through that map,
preserving all its molecule data, and descend the resulting equivalence
through the EXISTING Definition-3.3 quotient. This is the root-carrier step
needed by recursive change of representative section, not the entire
recursive reindexing or its weight law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalRootRelabeling
open Classical Boltzmann.Molecule
noncomputable section

variable {caps : Definition57Parameters} {layer : ℕ} {roots targetRoots : Finset ℕ}

private theorem qualifies (M : Definition57ExactFAtRoot caps layer roots)
    (sigma : Equiv.Perm ℕ) (rootImage : roots.image sigma = targetRoots) :
    Definition57ExactIsFRepresentativeAtRoot caps layer targetRoots (M.1.postcomposeLabels sigma) := by
  refine ⟨⟨M.2.1.1, M.2.1.2.1, ?_, M.2.1.2.2.2.1,
    M.2.1.2.2.2.2.1, M.2.1.2.2.2.2.2⟩, M.2.2⟩
  rw [LabeledMolecule.postcomposeLabels_rootLabelSet, definition57ExactFAtRoot_rootLabelSet_eq M]
  exact rootImage

private theorem postcompose_inverse (M : LabeledMolecule) (sigma : Equiv.Perm ℕ) :
    (M.postcomposeLabels sigma).postcomposeLabels sigma.symm = M := by
  rcases M with ⟨data, good, labels⟩
  change LabeledMolecule.mk data good _ = LabeledMolecule.mk data good labels
  congr 1
  apply LineLabeling.ext
  intro line
  exact sigma.symm_apply_apply (labels line)

private theorem inverse_rootImage (sigma : Equiv.Perm ℕ)
    (rootImage : roots.image sigma = targetRoots) : targetRoots.image sigma.symm = roots := by
  rw [← rootImage, Finset.image_image, Equiv.symm_comp_self, Finset.image_id]

/-- A bijection on ALL original exact representatives under the supplied
actual ambient label permutation. Molecule data and end forms are untouched. -/
def representativeEquiv (sigma : Equiv.Perm ℕ) (rootImage : roots.image sigma = targetRoots) :
    Definition57ExactFAtRoot caps layer roots ≃ Definition57ExactFAtRoot caps layer targetRoots where
  toFun M := ⟨M.1.postcomposeLabels sigma, qualifies M sigma rootImage⟩
  invFun M := ⟨M.1.postcomposeLabels sigma.symm, qualifies M sigma.symm (inverse_rootImage sigma rootImage)⟩
  left_inv M := Subtype.ext (postcompose_inverse M.1 sigma)
  right_inv M := Subtype.ext (postcompose_inverse M.1 sigma.symm)

private theorem relation_iff (sigma : Equiv.Perm ℕ) (rootImage : roots.image sigma = targetRoots)
    (first second : Definition57ExactFAtRoot caps layer roots) :
    LabeledMoleculeEquivalent (representativeEquiv sigma rootImage first).1
        (representativeEquiv sigma rootImage second).1 ↔
      LabeledMoleculeEquivalent first.1 second.1 := by
  constructor
  · rintro ⟨iso⟩
    refine ⟨⟨iso.dataIso, ?_⟩⟩
    intro line root
    exact sigma.injective (iso.rootLabel_map line root)
  · rintro ⟨iso⟩
    exact ⟨⟨iso.dataIso, fun line root => congrArg sigma (iso.rootLabel_map line root)⟩⟩

/-- The exact original Definition-5.11 class bijection on changed literal
root carriers. The original equivalence relation is preserved and reflected. -/
def classEquiv (sigma : Equiv.Perm ℕ) (rootImage : roots.image sigma = targetRoots) :
    Definition511FAtRoot caps layer roots ≃ Definition511FAtRoot caps layer targetRoots :=
  Quotient.congr (representativeEquiv sigma rootImage)
    (fun first second => (relation_iff sigma rootImage first second).symm)

/-- The class map really sends each representative to its actual relabeling. -/
theorem classEquiv_mk (sigma : Equiv.Perm ℕ) (rootImage : roots.image sigma = targetRoots)
    (M : Definition57ExactFAtRoot caps layer roots) :
    classEquiv sigma rootImage (definition511FAtRootClass caps layer roots M) =
      definition511FAtRootClass caps layer targetRoots (representativeEquiv sigma rootImage M) := rfl

/-- Extend the SPECIFIED root-label bijection, not just a cardinality
equality, to an actual ambient permutation of labels. -/
def rootPermutation (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots}) :
    Equiv.Perm ℕ := names.extendSubtype

/-- Every original root is sent to the prescribed actual new root. -/
theorem rootPermutation_apply
    (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots})
    (label : {label : ℕ // label ∈ roots}) :
    rootPermutation names label.1 = (names label).1 :=
  names.extendSubtype_apply_of_mem label.1 label.2

/-- The literal image is the entire target carrier, including empty carriers. -/
theorem rootPermutation_image
    (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots}) :
    roots.image (rootPermutation names) = targetRoots := by
  ext label
  constructor
  · intro belongs
    obtain ⟨old, oldMem, rfl⟩ := Finset.mem_image.mp belongs
    rw [rootPermutation_apply names ⟨old, oldMem⟩]
    exact (names ⟨old, oldMem⟩).2
  · intro belongs
    let old := names.symm ⟨label, belongs⟩
    refine Finset.mem_image.mpr ⟨old.1, old.2, ?_⟩
    exact (rootPermutation_apply names old).trans (congrArg Subtype.val (names.apply_symm_apply ⟨label, belongs⟩))

/-- Original class transport along the actual incoming-root correspondence.
This handles changed numerical root sets without a new class relation. -/
def rootClassEquiv
    (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots}) :
    Definition511FAtRoot caps layer roots ≃ Definition511FAtRoot caps layer targetRoots :=
  classEquiv (rootPermutation names) (rootPermutation_image names)

open Equation587OriginalClassSections

/-- Relabel an entire representative section through the proved original
class equivalence. Each target class still has exactly one chosen member. -/
def relabeledSection (selector : RepresentativeSection caps layer roots)
    (sigma : Equiv.Perm ℕ) (rootImage : roots.image sigma = targetRoots) :
    RepresentativeSection caps layer targetRoots where
  choose c := representativeEquiv sigma rootImage (selector.choose ((classEquiv sigma rootImage).symm c))
  class_choose c := by
    rw [← classEquiv_mk, selector.class_choose]
    exact (classEquiv sigma rootImage).apply_symm_apply c

/-- Relabel ALL class/subset choices. The original selected physical lines
are retained, since ambient relabeling leaves molecule data unchanged. -/
def choiceRelabelEquiv (selector : RepresentativeSection caps layer roots)
    (sigma : Equiv.Perm ℕ) (rootImage : roots.image sigma = targetRoots) :
    Choice selector ≃ Choice (relabeledSection selector sigma rootImage) :=
  Equiv.sigmaCongr (classEquiv sigma rootImage) (fun c => by
    change {selected : Finset (selector.choose c).1.data.incidence.Line //
        Definition514RootDescendsInto (selector.choose c).1.data selected} ≃
      {selected : Finset (selector.choose ((classEquiv sigma rootImage).symm
          (classEquiv sigma rootImage c))).1.data.incidence.Line //
        Definition514RootDescendsInto (selector.choose ((classEquiv sigma rootImage).symm
          (classEquiv sigma rootImage c))).1.data selected}
    exact Equiv.cast (congrArg (fun q =>
      {selected : Finset (selector.choose q).1.data.incidence.Line //
        Definition514RootDescendsInto (selector.choose q).1.data selected})
      ((classEquiv sigma rootImage).symm_apply_apply c)).symm)

/-- Change both the actual incoming root carrier and the representative
section, retaining every original class and every legal previous subset. -/
def rootChoiceEquiv (first : RepresentativeSection caps layer roots)
    (second : RepresentativeSection caps layer targetRoots)
    (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots}) :
    Choice first ≃ Choice second :=
  (choiceRelabelEquiv first (rootPermutation names) (rootPermutation_image names)).trans
    (choiceEquiv (relabeledSection first (rootPermutation names) (rootPermutation_image names)) second)

/-- The upper class in the transported choice is exactly its original
root-relabeling class image, independent of the new representative section. -/
theorem rootChoiceEquiv_class (first : RepresentativeSection caps layer roots)
    (second : RepresentativeSection caps layer targetRoots)
    (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots})
    (choice : Choice first) :
    (rootChoiceEquiv first second names choice).1 = rootClassEquiv names choice.1 := rfl

private theorem previous_cast (selector : RepresentativeSection caps layer roots)
    {first second : Definition511FAtRoot caps layer roots} (same : first = second)
    (selected : {selected : Finset (selector.choose first).1.data.incidence.Line //
      Definition514RootDescendsInto (selector.choose first).1.data selected}) :
    ((Equiv.cast (congrArg (fun q =>
      {selected : Finset (selector.choose q).1.data.incidence.Line //
        Definition514RootDescendsInto (selector.choose q).1.data selected}) same)) selected).1.image
        (selector.choose second).1.labels = selected.1.image (selector.choose first).1.labels := by
  cases same
  rfl

/-- The relabeled choice's incoming root set is EXACTLY the ambient image
of the original incoming set. The statement includes every selected line. -/
theorem choiceRelabel_previous (selector : RepresentativeSection caps layer roots)
    (sigma : Equiv.Perm ℕ) (rootImage : roots.image sigma = targetRoots) (choice : Choice selector) :
    (choiceLiteralEquiv (relabeledSection selector sigma rootImage)
        (choiceRelabelEquiv selector sigma rootImage choice)).2.1 =
      ((choiceLiteralEquiv selector choice).2.1).image sigma := by
  let index := classEquiv (caps := caps) (layer := layer) sigma rootImage
  let same : choice.1 = index.symm (index choice.1) := (index.symm_apply_apply choice.1).symm
  change ((Equiv.cast (congrArg (fun q =>
    {selected : Finset (selector.choose q).1.data.incidence.Line //
      Definition514RootDescendsInto (selector.choose q).1.data selected}) same)) choice.2).1.image
        (fun line => sigma ((selector.choose (index.symm (index choice.1))).1.labels line)) =
      (choice.2.1.image (selector.choose choice.1).1.labels).image sigma
  exact Finset.image_image.symm.trans
    (congrArg (fun previous : Finset ℕ => previous.image sigma) (previous_cast selector same choice.2))

private def imageEquiv {first second : Type} [DecidableEq first] [DecidableEq second]
    (selected : Finset first) (map : first → second) (injective : Function.Injective map) :
    {line // line ∈ selected} ≃ {label // label ∈ selected.image map} :=
  Equiv.ofBijective (fun line => ⟨map line.1, Finset.mem_image.mpr ⟨line.1, line.2, rfl⟩⟩) (by
    constructor
    · intro a b equal
      exact Subtype.ext (injective (congrArg Subtype.val equal))
    · intro label
      obtain ⟨line, belongs, equal⟩ := Finset.mem_image.mp label.2
      exact ⟨⟨line, belongs⟩, Subtype.ext equal⟩)

/-- Actual incoming-label map for ambient relabeling, through sigma on
every original previous label. -/
def relabeledPreviousEquiv (selector : RepresentativeSection caps layer roots)
    (sigma : Equiv.Perm ℕ) (rootImage : roots.image sigma = targetRoots) (choice : Choice selector) :
    {label : ℕ // label ∈ (choiceLiteralEquiv selector choice).2.1} ≃
      {label : ℕ // label ∈ (choiceLiteralEquiv (relabeledSection selector sigma rootImage)
        (choiceRelabelEquiv selector sigma rootImage choice)).2.1} :=
  (imageEquiv _ sigma sigma.injective).trans
    (Equiv.setCongr (congrArg (fun previous : Finset ℕ => (previous : Set ℕ))
      (choiceRelabel_previous selector sigma rootImage choice)).symm)

/-- Actual incoming-label map for a section change, through the selected
physical lines and the SAME upper molecule isomorphism used by choiceEquiv. -/
def sectionPreviousEquiv (first second : RepresentativeSection caps layer roots) (choice : Choice first) :
    {label : ℕ // label ∈ (choiceLiteralEquiv first choice).2.1} ≃
      {label : ℕ // label ∈ (choiceLiteralEquiv second (choiceEquiv first second choice)).2.1} :=
  (imageEquiv choice.2.1 (first.choose choice.1).1.labels (first.choose choice.1).1.labels.injective).symm.trans
    ((imageEquiv choice.2.1 (sectionPieceIso first second choice.1).dataIso.incidenceIso.lineEquiv
      (sectionPieceIso first second choice.1).dataIso.incidenceIso.lineEquiv.injective).trans
      (imageEquiv _ (second.choose choice.1).1.labels (second.choose choice.1).1.labels.injective))

/-- The actual next recursive root-carrier correspondence for simultaneous
root relabeling and section change. It follows the chosen physical lines;
no arbitrary same-cardinality bijection is used at the next layer. -/
def rootChoicePreviousEquiv (first : RepresentativeSection caps layer roots)
    (second : RepresentativeSection caps layer targetRoots)
    (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots}) (choice : Choice first) :
    {label : ℕ // label ∈ (choiceLiteralEquiv first choice).2.1} ≃
      {label : ℕ // label ∈ (choiceLiteralEquiv second (rootChoiceEquiv first second names choice)).2.1} :=
  (relabeledPreviousEquiv first (rootPermutation names) (rootPermutation_image names) choice).trans
    (sectionPreviousEquiv (relabeledSection first (rootPermutation names) (rootPermutation_image names)) second
      (choiceRelabelEquiv first (rootPermutation names) (rootPermutation_image names) choice))

end
end Boltzmann.HardSphere.Equation587OriginalRootRelabeling
