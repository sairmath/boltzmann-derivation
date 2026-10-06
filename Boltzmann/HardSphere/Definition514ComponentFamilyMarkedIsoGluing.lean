module

public import Boltzmann.HardSphere.Definition514ComponentFamilyDataIsoGluing
public import Boltzmann.HardSphere.Definition514MarkedExactFRelabeling
public import Boltzmann.HardSphere.Definition514AmbientComponentConfigurationSupports

/-!
# Marked component gluing with explicit original-link coverage

Definition 3.3, printed pp. 26--27, preserves the labels of root lines,
not all physical labels. The component correspondence preceding (5.58)
and used in (5.61), printed pp. 52--53, additionally carries the previous
label marking on the actual residual and inherited-label single components.

Here genuine local labeled molecule isomorphisms and their linewise marking
laws upgrade the actual full molecule-data gluing to the existing marked
isomorphism. The same actual component maps supply every global line map.
Root status is recovered through the canonical restriction, and labels
through its inherited-label reader. No ambient alignment is assumed.

Coverage of every original initial link by a canonical part remains an
explicit hypothesis on BOTH original molecules. It is not inferred from
arbitrary marking or exact-F membership. No fixed residual-slot condition,
all-label preservation, outer decoder injectivity, or factorization is
claimed. Empty slots and atom-free lines remain in the actual line family.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (source target : Definition514MarkedExactFAtRoot parameters ell Q)
    (partEquiv : Option (Definition514SingleRoot source.molecule source.previousLabels) ≃
      Option (Definition514SingleRoot target.molecule target.previousLabels))
    (componentIso : ∀ part :
        Option (Definition514SingleRoot source.molecule source.previousLabels),
      LabeledMoleculeIso
        (definition514ComponentPart source.molecule source.previousLabels part)
        (definition514ComponentPart target.molecule target.previousLabels (partEquiv part)))
    (componentPrevious_mem : ∀ part line,
      (definition514ComponentPart target.molecule target.previousLabels (partEquiv part)).labels
          ((componentIso part).dataIso.incidenceIso.lineEquiv line) ∈ target.previousLabels ↔
        (definition514ComponentPart source.molecule source.previousLabels part).labels line ∈
          source.previousLabels)
    (sourceLinksInternal : ∀ link : source.molecule.1.data.incidence.Link,
      ∃ part : Option (Definition514SingleRoot source.molecule source.previousLabels),
        source.molecule.1.data.InitialLinkInternalToMoleculeComponents
          (definition514ActualComponentSet source.molecule source.previousLabels part) link)
    (targetLinksInternal : ∀ link : target.molecule.1.data.incidence.Link,
      ∃ part : Option (Definition514SingleRoot target.molecule target.previousLabels),
        target.molecule.1.data.InitialLinkInternalToMoleculeComponents
          (definition514ActualComponentSet target.molecule target.previousLabels part) link)

/-- Actual marked gluing from local root-label/marking compatibility and
explicit coverage of both complete original initial-link carriers. -/
def definition514ComponentFamilyMarkedIsoOfInternalLinkCoverage :
    Definition514MarkedExactFAtRootIso source target := by
  let dataIso := definition514ComponentFamilyDataIsoOfInternalLinkCoverage
    source.molecule target.molecule source.previousLabels target.previousLabels
    partEquiv (fun part => (componentIso part).dataIso)
    sourceLinksInternal targetLinksInternal
  have lineMap (part :
      Option (Definition514SingleRoot source.molecule source.previousLabels))
      (line : (definition514ComponentPart source.molecule source.previousLabels part
        ).data.incidence.Line) :
      dataIso.incidenceIso.lineEquiv
          (definition514ComponentLineEmbedding source.molecule source.previousLabels part line) =
        definition514ComponentLineEmbedding target.molecule target.previousLabels (partEquiv part)
          ((componentIso part).dataIso.incidenceIso.lineEquiv line) :=
    (definition514ComponentFamilyRawIsoOfInternalLinkCoverage_family_maps
      source.molecule target.molecule source.previousLabels target.previousLabels
      partEquiv (fun part => (componentIso part).dataIso)
      sourceLinksInternal targetLinksInternal).2.2.2.1 part line
  refine {
    moleculeIso := { dataIso := dataIso, rootLabel_map := ?_ }
    previous_mem_map := ?_ }
  · intro line hroot
    obtain ⟨⟨part, localLine⟩, rfl⟩ :=
      (definition514ComponentLinesEquiv source.molecule source.previousLabels).surjective line
    have localRoot : (definition514ComponentPart source.molecule source.previousLabels part
        ).data.layers.IsRootLine localLine := by
      let restriction := definition514ActualComponentRestriction
        source.molecule source.previousLabels part
      have sourceRoot : source.molecule.1.data.layers.IsRootLine
          (restriction.lineEquiv.symm localLine).1 := by
        rw [definition514ActualComponentRestriction_line_source
          source.molecule source.previousLabels part localLine]
        exact hroot
      have mapped := (restriction.isRootLine_iff
        (restriction.lineEquiv.symm localLine)).mpr sourceRoot
      simpa only [Equiv.apply_symm_apply] using mapped
    change target.molecule.1.labels (dataIso.incidenceIso.lineEquiv
        (definition514ComponentLineEmbedding source.molecule source.previousLabels part
          localLine)) =
      source.molecule.1.labels
        (definition514ComponentLineEmbedding source.molecule source.previousLabels part localLine)
    calc
      target.molecule.1.labels (dataIso.incidenceIso.lineEquiv
          (definition514ComponentLineEmbedding source.molecule source.previousLabels part
            localLine)) =
          (definition514ComponentPart target.molecule target.previousLabels (partEquiv part)).labels
            ((componentIso part).dataIso.incidenceIso.lineEquiv localLine) :=
        (congrArg target.molecule.1.labels (lineMap part localLine)).trans
          (definition514ComponentLineEmbedding_label target.molecule target.previousLabels
            (partEquiv part) ((componentIso part).dataIso.incidenceIso.lineEquiv localLine))
      _ = (definition514ComponentPart source.molecule source.previousLabels part).labels
          localLine := (componentIso part).rootLabel_map localLine localRoot
      _ = source.molecule.1.labels
          (definition514ComponentLineEmbedding source.molecule source.previousLabels part
            localLine) :=
        (definition514ComponentLineEmbedding_label source.molecule source.previousLabels part
          localLine).symm
  · intro line
    obtain ⟨⟨part, localLine⟩, rfl⟩ :=
      (definition514ComponentLinesEquiv source.molecule source.previousLabels).surjective line
    change target.molecule.1.labels (dataIso.incidenceIso.lineEquiv
        (definition514ComponentLineEmbedding source.molecule source.previousLabels part
          localLine)) ∈ target.previousLabels ↔
      source.molecule.1.labels
        (definition514ComponentLineEmbedding source.molecule source.previousLabels part
          localLine) ∈ source.previousLabels
    rw [lineMap part localLine,
      definition514ComponentLineEmbedding_label target.molecule target.previousLabels,
      definition514ComponentLineEmbedding_label source.molecule source.previousLabels]
    exact componentPrevious_mem part localLine

/-- The marked construction keeps precisely the proved full molecule-data
isomorphism, including its original initial-link endpoint map. -/
theorem definition514ComponentFamilyMarkedIsoOfInternalLinkCoverage_dataIso :
    (definition514ComponentFamilyMarkedIsoOfInternalLinkCoverage
      source target partEquiv componentIso componentPrevious_mem
      sourceLinksInternal targetLinksInternal).moleculeIso.dataIso =
      definition514ComponentFamilyDataIsoOfInternalLinkCoverage
        source.molecule target.molecule source.previousLabels target.previousLabels
        partEquiv (fun part => (componentIso part).dataIso)
        sourceLinksInternal targetLinksInternal :=
  rfl

/-- The induced ambient line map is exactly the actual component-family
map, with the same specified local labeled isomorphism on every slot. -/
theorem definition514ComponentFamilyMarkedIsoOfInternalLinkCoverage_line_map
    (part : Option (Definition514SingleRoot source.molecule source.previousLabels))
    (line : (definition514ComponentPart source.molecule source.previousLabels part
      ).data.incidence.Line) :
    (definition514ComponentFamilyMarkedIsoOfInternalLinkCoverage
      source target partEquiv componentIso componentPrevious_mem
      sourceLinksInternal targetLinksInternal).moleculeIso.dataIso.incidenceIso.lineEquiv
        (definition514ComponentLineEmbedding source.molecule source.previousLabels part line) =
      definition514ComponentLineEmbedding target.molecule target.previousLabels (partEquiv part)
        ((componentIso part).dataIso.incidenceIso.lineEquiv line) :=
  (definition514ComponentFamilyRawIsoOfInternalLinkCoverage_family_maps
    source.molecule target.molecule source.previousLabels target.previousLabels
    partEquiv (fun part => (componentIso part).dataIso)
    sourceLinksInternal targetLinksInternal).2.2.2.1 part line

end

end Boltzmann.HardSphere
