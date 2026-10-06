module

public import Boltzmann.HardSphere.Equation587OriginalRootRelabeling
public import Boltzmann.HardSphere.Section5InitialForestRelabeling
public import Boltzmann.HardSphere.Equation571InitialForestNaturality

/-!
# Actual physical-line maps for recursive source-choice transport

Recover the complete data isomorphism and selected-line image of the
original class/subset equivalence. Extend its full physical-label map to
an ambient permutation so that both initial links and incoming roots can
be transported by the same map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalChoiceNaturality
open Classical Boltzmann.Molecule
open Equation587OriginalClassSections Equation587OriginalRootRelabeling
open Section5InitialForestRelabeling
noncomputable section

private def dataIsoOfEq {source target : MoleculeData} (same : source = target) :
    MoleculeDataIso source target := by
  cases same
  exact MoleculeDataIso.refl source

private theorem cast_selected_image {caps : Definition57Parameters} {layer : ℕ} {roots : Finset ℕ}
    (selector : RepresentativeSection caps layer roots)
    {first second : Definition511FAtRoot caps layer roots} (same : first = second)
    (selected : {selected : Finset (selector.choose first).1.data.incidence.Line //
      Definition514RootDescendsInto (selector.choose first).1.data selected}) :
    ((Equiv.cast (congrArg (fun c =>
      {selected : Finset (selector.choose c).1.data.incidence.Line //
        Definition514RootDescendsInto (selector.choose c).1.data selected}) same)) selected).1 =
      selected.1.image (dataIsoOfEq (congrArg (fun c => (selector.choose c).1.data) same)).incidenceIso.lineEquiv := by
  cases same
  change selected.1 = selected.1.image id
  exact Finset.image_id.symm

variable {caps : Definition57Parameters} {layer : ℕ} {roots targetRoots : Finset ℕ}
  (first : RepresentativeSection caps layer roots) (second : RepresentativeSection caps layer targetRoots)
  (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots})
  (choice : Choice first)

/-- The complete original data isomorphism behind the root/class/subset
map, including all fixed/free end forms and original initial links. -/
def choiceDataIso : MoleculeDataIso (first.choose choice.1).1.data
    (second.choose (rootChoiceEquiv first second names choice).1).1.data :=
  (dataIsoOfEq (congrArg (fun c => (first.choose c).1.data)
    ((rootClassEquiv names).symm_apply_apply choice.1)).symm).trans
    (sectionPieceIso (relabeledSection first (rootPermutation names) (rootPermutation_image names))
      second (rootClassEquiv names choice.1)).dataIso

/-- The actual selected target lines are exactly the image under that
same complete isomorphism, not an independently chosen subset. -/
theorem choice_selected :
    (rootChoiceEquiv first second names choice).2.1 =
      choice.2.1.image (choiceDataIso first second names choice).incidenceIso.lineEquiv := by
  let index := rootClassEquiv (caps := caps) (layer := layer) names
  let same : choice.1 = index.symm (index choice.1) := (index.symm_apply_apply choice.1).symm
  let middle := relabeledSection first (rootPermutation names) (rootPermutation_image names)
  let iso := (sectionPieceIso middle second (index choice.1)).dataIso.incidenceIso.lineEquiv
  change ((Equiv.cast (congrArg (fun c =>
    {selected : Finset (first.choose c).1.data.incidence.Line //
      Definition514RootDescendsInto (first.choose c).1.data selected}) same)) choice.2).1.image iso =
      choice.2.1.image ((dataIsoOfEq (congrArg (fun c => (first.choose c).1.data) same)).incidenceIso.lineEquiv.trans iso)
  exact (congrArg (fun selected => selected.image iso) (cast_selected_image first same choice.2)).trans
    Finset.image_image

private theorem permutation_exists : ∃ sigma : Equiv.Perm ℕ,
    ∀ line, sigma ((first.choose choice.1).1.labels line) =
      (second.choose (rootChoiceEquiv first second names choice).1).1.labels
        ((choiceDataIso first second names choice).incidenceIso.lineEquiv line) :=
  Equiv.Perm.exists_extending_pair _ _ (first.choose choice.1).1.labels.injective
    ((second.choose (rootChoiceEquiv first second names choice).1).1.labels.injective.comp
      (choiceDataIso first second names choice).incidenceIso.lineEquiv.injective)

/-- An ambient permutation realizing the SAME complete physical-line map.
Every physical source label, not only roots, has its prescribed image. -/
def choicePermutation : Equiv.Perm ℕ := Classical.choose (permutation_exists first second names choice)

/-- The ambient permutation agrees with the actual molecule isomorphism
on every physical line. -/
theorem choicePermutation_label (line : (first.choose choice.1).1.data.incidence.Line) :
    choicePermutation first second names choice ((first.choose choice.1).1.labels line) =
      (second.choose (rootChoiceEquiv first second names choice).1).1.labels
        ((choiceDataIso first second names choice).incidenceIso.lineEquiv line) :=
  Classical.choose_spec (permutation_exists first second names choice) line

/-- The same ambient physical-label map sends the whole actual incoming
root set onto the selected target incoming root set. -/
theorem choicePreviousImage :
    ((choiceLiteralEquiv first choice).2.1).image (choicePermutation first second names choice) =
      (choiceLiteralEquiv second (rootChoiceEquiv first second names choice)).2.1 := by
  change (choice.2.1.image (first.choose choice.1).1.labels).image _ =
    (rootChoiceEquiv first second names choice).2.1.image
      (second.choose (rootChoiceEquiv first second names choice).1).1.labels
  rw [choice_selected, Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro line _
  exact choicePermutation_label first second names choice line

private def imageCarrierEquiv {source target : Finset ℕ} (sigma : Equiv.Perm ℕ)
    (imageEq : source.image sigma = target) :
    {label : ℕ // label ∈ source} ≃ {label : ℕ // label ∈ target} :=
  Equiv.ofBijective (fun label => ⟨sigma label.1, imageEq ▸ Finset.mem_image.mpr ⟨label.1, label.2, rfl⟩⟩) (by
    constructor
    · intro a b equal
      exact Subtype.ext (sigma.injective (congrArg Subtype.val equal))
    · intro label
      have belongs : label.1 ∈ source.image sigma := imageEq.symm ▸ label.2
      obtain ⟨old, oldMem, equal⟩ := Finset.mem_image.mp belongs
      exact ⟨⟨old, oldMem⟩, Subtype.ext equal⟩)

/-- The actual incoming-root map induced by the complete physical-line
permutation. Its values agree with the same molecule data isomorphism. -/
def choicePreviousEquiv :
    {label : ℕ // label ∈ (choiceLiteralEquiv first choice).2.1} ≃
      {label : ℕ // label ∈ (choiceLiteralEquiv second (rootChoiceEquiv first second names choice)).2.1} :=
  imageCarrierEquiv (choicePermutation first second names choice) (choicePreviousImage first second names choice)

/-- Every selected incoming label follows its actual physical-label map. -/
theorem choicePreviousEquiv_apply
    (label : {label : ℕ // label ∈ (choiceLiteralEquiv first choice).2.1}) :
    (choicePreviousEquiv first second names choice label).1 =
      choicePermutation first second names choice label.1 := rfl

private def choicePhysicalIso :
    PhysicalLabeledMoleculeIso
      ((first.choose choice.1).1.postcomposeLabels (choicePermutation first second names choice))
      (second.choose (rootChoiceEquiv first second names choice).1).1 where
  dataIso := choiceDataIso first second names choice
  label_map line := (choicePermutation_label first second names choice line).symm

private theorem pairSet_postcompose (M : LabeledMolecule) (sigma : Equiv.Perm ℕ) :
    equation571InitialLinkLabelPairs (M.postcomposeLabels sigma) =
      (equation571InitialLinkLabelPairs M).image (Sym2.map sigma) := by
  unfold equation571InitialLinkLabelPairs
  rw [Finset.image_image]
  apply Finset.image_congr
  intro link _
  exact (Sym2.map_map (f := M.labels) (g := sigma)
    (M.data.links.linkLines M.wellFormed.lineEndWellFormed link)).symm

private theorem forest_pairSet_image {source target : Finset ℕ}
    (forest : Equation571InitialForestSummand source)
    (vertices : {label : ℕ // label ∈ source} ≃ {label : ℕ // label ∈ target})
    (sigma : Equiv.Perm ℕ) (compatible : ∀ label, (vertices label).1 = sigma label.1) :
    (relabelForest forest vertices).labelPairs = forest.labelPairs.image (Sym2.map sigma) := by
  change (forest.pairs.image (Sym2.map vertices)).image (Sym2.map Subtype.val) =
    (forest.pairs.image (Sym2.map Subtype.val)).image (Sym2.map sigma)
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro pair _
  simp only [Function.comp_apply, Sym2.map_map]
  apply Sym2.map_congr
  intro label _
  exact compatible label

/-- The actual full initial-forest realization is preserved AND reflected
by the selected upper class/subset map and its actual incoming-root map.
All unordered initial-link pairs are transported; support alone is not used. -/
theorem choice_forest_realizes_iff
    (forest : Equation571InitialForestSummand (choiceLiteralEquiv first choice).2.1) :
    (relabelForest forest (choicePreviousEquiv first second names choice)).Realizes
        (second.choose (rootChoiceEquiv first second names choice).1).1 ↔
      forest.Realizes (first.choose choice.1).1 := by
  have links := (equation571InitialLinkLabelPairs_eq_of_physicalIso
    (choicePhysicalIso first second names choice)).trans
      (pairSet_postcompose (first.choose choice.1).1 (choicePermutation first second names choice))
  have pairs := forest_pairSet_image forest (choicePreviousEquiv first second names choice)
    (choicePermutation first second names choice) (choicePreviousEquiv_apply first second names choice)
  unfold Equation571InitialForestSummand.Realizes
  rw [links, pairs]
  exact (Finset.image_injective (Sym2.map.injective (choicePermutation first second names choice).injective)).eq_iff

end
end Boltzmann.HardSphere.Equation587OriginalChoiceNaturality
