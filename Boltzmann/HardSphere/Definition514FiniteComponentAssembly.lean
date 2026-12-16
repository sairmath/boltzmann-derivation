module

public import Boltzmann.HardSphere.Definition514MarkedComponentInverseAssembly
public import Boltzmann.HardSphere.Definition57DisjointUnionTerminalReconstruction

/-!
# Finite component assembly for equation (5.61)

This module constructs the unconditional carrier and label data on the
inverse side of equation (5.61).  A retained representative and every
normalized one-root representative are relabeled onto their literal allocated
blocks.  The single root `1` is sent explicitly to its displayed discarded
root; no equality is inferred from a cardinality identity.

The relabeled components are then assembled in the exact displayed order by
iterated Definition-5.7 disjoint union.  The final exact-`F` closure is kept as
a separate structural certificate: it requires the cluster-gluing results for
an iterated disjoint union and is not asserted by the carrier construction.

The legacy decoder adapter at the end still accepts literal equality between
the independent display order and the canonical `Finset.univ.toList` order,
but that equality is an explicit compatibility premise and is not derivable
for an arbitrary independent RHS.  The companion permutation-robust module
replaces it on the production route by `List.Perm` and exact pointwise block
recovery.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Classical
open Definition514MarkedExactFAtRootIso

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-! ## Relabeling the independently selected components -/

/-- The source molecule selected for one displayed independent component. -/
def definition514Equation561IndependentSourceComponent
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition514Equation561Component rhs.classChoice → LabeledMolecule
  | none => realization.retainedRepresentative.marked.molecule.1
  | some root => (realization.singleRepresentatives root).1

/-- Target label assigned to a retained source line.  Root labels are kept
literally; nonroot labels are sent through the retained block equivalence. -/
def definition514Equation561RetainedAllocatedLabel
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (line : realization.retainedRepresentative.marked.molecule.1.data.incidence.Line) :
    ℕ :=
  if hroot : realization.retainedRepresentative.marked.molecule.1.data.layers.IsRootLine line
  then realization.retainedRepresentative.marked.molecule.1.labels line
  else (realization.retainedNonrootLabelEquiv
    ⟨realization.retainedRepresentative.marked.molecule.1.labels line,
      (realization.retainedRepresentative.marked.molecule.1.labels.mem_nonrootLabelSet
        realization.retainedRepresentative.marked.molecule.1.data.layers _).2
        ⟨line, hroot, rfl⟩⟩).1

@[simp] theorem definition514Equation561RetainedAllocatedLabel_root
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (line : realization.retainedRepresentative.marked.molecule.1.data.incidence.Line)
    (hroot : realization.retainedRepresentative.marked.molecule.1.data.layers.IsRootLine line) :
    definition514Equation561RetainedAllocatedLabel realization line =
      realization.retainedRepresentative.marked.molecule.1.labels line := by
  simp [definition514Equation561RetainedAllocatedLabel, hroot]

@[simp] theorem definition514Equation561RetainedAllocatedLabel_nonroot
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (line : realization.retainedRepresentative.marked.molecule.1.data.incidence.Line)
    (hroot : ¬ realization.retainedRepresentative.marked.molecule.1.data.layers.IsRootLine line) :
    definition514Equation561RetainedAllocatedLabel realization line =
      (realization.retainedNonrootLabelEquiv
        ⟨realization.retainedRepresentative.marked.molecule.1.labels line,
          (realization.retainedRepresentative.marked.molecule.1.labels.mem_nonrootLabelSet
            realization.retainedRepresentative.marked.molecule.1.data.layers _).2
            ⟨line, hroot, rfl⟩⟩).1 := by
  simp [definition514Equation561RetainedAllocatedLabel, hroot]

/-- The retained allocated labeling is injective because its root image lies
in `Q`, its nonroot image lies in the ambient nonroot carrier, and those two
finite carriers are disjoint. -/
def definition514Equation561RetainedAllocatedLabeling
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    LineLabeling
      realization.retainedRepresentative.marked.molecule.1.data.incidence ℕ where
  toEmbedding :=
    ⟨definition514Equation561RetainedAllocatedLabel realization, by
      intro first second heq
      by_cases hfirst :
          realization.retainedRepresentative.marked.molecule.1.data.layers.IsRootLine first
      · by_cases hsecond :
            realization.retainedRepresentative.marked.molecule.1.data.layers.IsRootLine second
        · apply realization.retainedRepresentative.marked.molecule.1.labels.injective
          simpa [definition514Equation561RetainedAllocatedLabel, hfirst, hsecond]
            using heq
        · have hfirstRoot :
              realization.retainedRepresentative.marked.molecule.1.labels first ∈
                rhs.classChoice.retainedRootLabels := by
            let currentLabel :=
              realization.retainedRepresentative.marked.molecule.1.labels first
            have hactual :=
              (realization.retainedRepresentative.marked.molecule.1.labels.mem_rootLabelSet
                realization.retainedRepresentative.marked.molecule.1.data.layers _).2
                ⟨first, hfirst, rfl⟩
            have hstored : currentLabel ∈
                realization.retainedRepresentative.rootLabels := by
              simpa only [currentLabel,
                definition57ExactFAtRoot_rootLabelSet_eq] using hactual
            exact realization.retainedRootLabels_eq ▸ hstored
          have hfirstQ :
              realization.retainedRepresentative.marked.molecule.1.labels first ∈ Q :=
            rhs.classChoice.retainedRootLabels_subset hfirstRoot
          have hsecondBlock :
              (realization.retainedNonrootLabelEquiv
                ⟨realization.retainedRepresentative.marked.molecule.1.labels second,
                  (realization.retainedRepresentative.marked.molecule.1.labels.mem_nonrootLabelSet
                    realization.retainedRepresentative.marked.molecule.1.data.layers _).2
                    ⟨second, hsecond, rfl⟩⟩).1 ∈
                realization.componentBlocks none :=
            (realization.retainedNonrootLabelEquiv _).2
          have hsecondAmbient := realization.componentBlocks_subset none hsecondBlock
          have heq' :
              realization.retainedRepresentative.marked.molecule.1.labels first =
                (realization.retainedNonrootLabelEquiv
                  ⟨realization.retainedRepresentative.marked.molecule.1.labels second,
                    (realization.retainedRepresentative.marked.molecule.1.labels.mem_nonrootLabelSet
                      realization.retainedRepresentative.marked.molecule.1.data.layers _).2
                      ⟨second, hsecond, rfl⟩⟩).1 := by
            simpa [definition514Equation561RetainedAllocatedLabel, hfirst, hsecond]
              using heq
          rw [← heq'] at hsecondAmbient
          exact False.elim ((Finset.disjoint_left.mp rhs.ambientRootLabels_disjoint)
            hfirstQ hsecondAmbient)
      · by_cases hsecond :
            realization.retainedRepresentative.marked.molecule.1.data.layers.IsRootLine second
        · have hsecondRoot :
              realization.retainedRepresentative.marked.molecule.1.labels second ∈
                rhs.classChoice.retainedRootLabels := by
            let currentLabel :=
              realization.retainedRepresentative.marked.molecule.1.labels second
            have hactual :=
              (realization.retainedRepresentative.marked.molecule.1.labels.mem_rootLabelSet
                realization.retainedRepresentative.marked.molecule.1.data.layers _).2
                ⟨second, hsecond, rfl⟩
            have hstored : currentLabel ∈
                realization.retainedRepresentative.rootLabels := by
              simpa only [currentLabel,
                definition57ExactFAtRoot_rootLabelSet_eq] using hactual
            exact realization.retainedRootLabels_eq ▸ hstored
          have hsecondQ :
              realization.retainedRepresentative.marked.molecule.1.labels second ∈ Q :=
            rhs.classChoice.retainedRootLabels_subset hsecondRoot
          have hfirstBlock :
              (realization.retainedNonrootLabelEquiv
                ⟨realization.retainedRepresentative.marked.molecule.1.labels first,
                  (realization.retainedRepresentative.marked.molecule.1.labels.mem_nonrootLabelSet
                    realization.retainedRepresentative.marked.molecule.1.data.layers _).2
                    ⟨first, hfirst, rfl⟩⟩).1 ∈
                realization.componentBlocks none :=
            (realization.retainedNonrootLabelEquiv _).2
          have hfirstAmbient := realization.componentBlocks_subset none hfirstBlock
          have heq' :
              (realization.retainedNonrootLabelEquiv
                  ⟨realization.retainedRepresentative.marked.molecule.1.labels first,
                    (realization.retainedRepresentative.marked.molecule.1.labels.mem_nonrootLabelSet
                      realization.retainedRepresentative.marked.molecule.1.data.layers _).2
                      ⟨first, hfirst, rfl⟩⟩).1 =
                realization.retainedRepresentative.marked.molecule.1.labels second := by
            simpa [definition514Equation561RetainedAllocatedLabel, hfirst, hsecond]
              using heq
          rw [heq'] at hfirstAmbient
          exact False.elim ((Finset.disjoint_left.mp rhs.ambientRootLabels_disjoint)
            hsecondQ hfirstAmbient)
        · have hsubtype :
              realization.retainedNonrootLabelEquiv
                  ⟨realization.retainedRepresentative.marked.molecule.1.labels first,
                    (realization.retainedRepresentative.marked.molecule.1.labels.mem_nonrootLabelSet
                      realization.retainedRepresentative.marked.molecule.1.data.layers _).2
                      ⟨first, hfirst, rfl⟩⟩ =
                realization.retainedNonrootLabelEquiv
                  ⟨realization.retainedRepresentative.marked.molecule.1.labels second,
                    (realization.retainedRepresentative.marked.molecule.1.labels.mem_nonrootLabelSet
                      realization.retainedRepresentative.marked.molecule.1.data.layers _).2
                      ⟨second, hsecond, rfl⟩⟩ := by
            apply Subtype.ext
            simpa [definition514Equation561RetainedAllocatedLabel, hfirst, hsecond]
              using heq
          have hlabels :
              realization.retainedRepresentative.marked.molecule.1.labels first =
                realization.retainedRepresentative.marked.molecule.1.labels second :=
            congrArg Subtype.val
              (realization.retainedNonrootLabelEquiv.injective hsubtype)
          exact realization.retainedRepresentative.marked.molecule.1.labels.injective hlabels⟩

/-- Retained representative relabeled onto its assigned literal block. -/
def definition514Equation561AllocatedRetainedMolecule
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    LabeledMolecule where
  data := realization.retainedRepresentative.marked.molecule.1.data
  wellFormed := realization.retainedRepresentative.marked.molecule.1.wellFormed
  labels := definition514Equation561RetainedAllocatedLabeling realization

@[simp] theorem definition514Equation561AllocatedRetainedMolecule_data
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (definition514Equation561AllocatedRetainedMolecule realization).data =
      realization.retainedRepresentative.marked.molecule.1.data :=
  rfl

/-- Exact retained root carrier after block relabeling. -/
theorem definition514Equation561AllocatedRetainedMolecule_rootLabelSet
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (definition514Equation561AllocatedRetainedMolecule realization).labels.rootLabelSet
        (definition514Equation561AllocatedRetainedMolecule realization).data.layers =
      rhs.classChoice.retainedRootLabels := by
  ext label
  constructor
  · intro hlabel
    obtain ⟨line, hroot, hvalue⟩ :=
      ((definition514Equation561AllocatedRetainedMolecule realization).labels.mem_rootLabelSet
        _ label).1 hlabel
    change definition514Equation561RetainedAllocatedLabel realization line = label at hvalue
    rw [definition514Equation561RetainedAllocatedLabel_root realization line hroot]
      at hvalue
    have hactual :=
      (realization.retainedRepresentative.marked.molecule.1.labels.mem_rootLabelSet
      _ label).2 ⟨line, hroot, hvalue⟩
    change label ∈
      realization.retainedRepresentative.marked.molecule.1.labels.rootLabelSet
        realization.retainedRepresentative.marked.molecule.1.data.layers at hactual
    have hstored : label ∈ realization.retainedRepresentative.rootLabels := by
      simpa only [definition57ExactFAtRoot_rootLabelSet_eq] using hactual
    exact realization.retainedRootLabels_eq ▸ hstored
  · intro hlabel
    have hactual : label ∈
        realization.retainedRepresentative.marked.molecule.1.labels.rootLabelSet
          realization.retainedRepresentative.marked.molecule.1.data.layers := by
      have hstored : label ∈ realization.retainedRepresentative.rootLabels :=
        realization.retainedRootLabels_eq.symm ▸ hlabel
      simpa only [definition57ExactFAtRoot_rootLabelSet_eq] using hstored
    obtain ⟨line, hroot, hvalue⟩ :=
      (realization.retainedRepresentative.marked.molecule.1.labels.mem_rootLabelSet
        _ label).1 hactual
    exact ((definition514Equation561AllocatedRetainedMolecule realization).labels.mem_rootLabelSet
      _ label).2 ⟨line, hroot, by
        change definition514Equation561RetainedAllocatedLabel realization line = label
        rw [definition514Equation561RetainedAllocatedLabel_root realization line hroot]
        exact hvalue⟩

/-- Exact retained nonroot carrier after block relabeling. -/
theorem definition514Equation561AllocatedRetainedMolecule_nonrootLabelSet
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (definition514Equation561AllocatedRetainedMolecule realization).labels.nonrootLabelSet
        (definition514Equation561AllocatedRetainedMolecule realization).data.layers =
      realization.componentBlocks none := by
  ext label
  constructor
  · intro hlabel
    obtain ⟨line, hroot, hvalue⟩ :=
      ((definition514Equation561AllocatedRetainedMolecule realization).labels.mem_nonrootLabelSet
        _ label).1 hlabel
    change definition514Equation561RetainedAllocatedLabel realization line = label at hvalue
    rw [definition514Equation561RetainedAllocatedLabel_nonroot realization line hroot]
      at hvalue
    rw [← hvalue]
    exact (realization.retainedNonrootLabelEquiv _).2
  · intro hlabel
    let target : {label : ℕ // label ∈ realization.componentBlocks none} :=
      ⟨label, hlabel⟩
    let source := realization.retainedNonrootLabelEquiv.symm target
    obtain ⟨line, hroot, hsource⟩ :=
      (realization.retainedRepresentative.marked.molecule.1.labels.mem_nonrootLabelSet
        _ source.1).1 source.2
    refine ((definition514Equation561AllocatedRetainedMolecule realization).labels.mem_nonrootLabelSet
      _ label).2 ⟨line, hroot, ?_⟩
    change definition514Equation561RetainedAllocatedLabel realization line = label
    rw [definition514Equation561RetainedAllocatedLabel_nonroot realization line hroot]
    have hinput :
        (⟨realization.retainedRepresentative.marked.molecule.1.labels line,
          (realization.retainedRepresentative.marked.molecule.1.labels.mem_nonrootLabelSet
            realization.retainedRepresentative.marked.molecule.1.data.layers _).2
            ⟨line, hroot, rfl⟩⟩ :
          {label : ℕ // label ∈
            realization.retainedRepresentative.marked.molecule.1.labels.nonrootLabelSet
              realization.retainedRepresentative.marked.molecule.1.data.layers}) = source :=
      Subtype.ext hsource
    rw [hinput]
    simpa only [target] using congrArg Subtype.val
      (realization.retainedNonrootLabelEquiv.apply_symm_apply target)

/-- The retained allocated molecule uses exactly its root carrier and its
allocated nonroot block. -/
theorem definition514Equation561AllocatedRetainedMolecule_labelSet
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (definition514Equation561AllocatedRetainedMolecule realization).labels.labelSet =
      rhs.classChoice.retainedRootLabels ∪ realization.componentBlocks none := by
  rw [← (definition514Equation561AllocatedRetainedMolecule realization).labels.rootLabelSet_union_nonrootLabelSet
    (definition514Equation561AllocatedRetainedMolecule realization).data.layers,
    definition514Equation561AllocatedRetainedMolecule_rootLabelSet,
    definition514Equation561AllocatedRetainedMolecule_nonrootLabelSet]

/-- The relabeled retained component remains an exact arbitrary-root
Definition-5.7 representative; all structural fields are unchanged. -/
theorem definition514Equation561AllocatedRetainedMolecule_exact
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition57ExactIsFRepresentativeAtRoot parameters ell
      rhs.classChoice.retainedRootLabels
      (definition514Equation561AllocatedRetainedMolecule realization) := by
  rcases realization.retainedRepresentative.marked.molecule.2 with
    ⟨⟨hpositive, hsingle, _hroots, hcomponents, hbounds, hforest⟩, hcap⟩
  exact ⟨⟨hpositive, hsingle,
    definition514Equation561AllocatedRetainedMolecule_rootLabelSet realization,
    hcomponents, hbounds, hforest⟩, hcap⟩

/-! ### Literal-root relabeling of every normalized one-root component -/

/-- Target label assigned to a normalized single-component source line.  Its
unique root label is replaced by the displayed discarded root; nonroot labels
are sent through the stored block equivalence. -/
def definition514Equation561SingleAllocatedLabel
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice)
    (line : (realization.singleRepresentatives root).1.data.incidence.Line) : ℕ :=
  if hroot : (realization.singleRepresentatives root).1.data.layers.IsRootLine line
  then root.1
  else (realization.singleNonrootLabelEquiv root
    ⟨(realization.singleRepresentatives root).1.labels line,
      ((realization.singleRepresentatives root).1.labels.mem_nonrootLabelSet
        (realization.singleRepresentatives root).1.data.layers _).2
        ⟨line, hroot, rfl⟩⟩).1

@[simp] theorem definition514Equation561SingleAllocatedLabel_root
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice)
    (line : (realization.singleRepresentatives root).1.data.incidence.Line)
    (hroot : (realization.singleRepresentatives root).1.data.layers.IsRootLine line) :
    definition514Equation561SingleAllocatedLabel realization root line = root.1 := by
  simp [definition514Equation561SingleAllocatedLabel, hroot]

@[simp] theorem definition514Equation561SingleAllocatedLabel_nonroot
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice)
    (line : (realization.singleRepresentatives root).1.data.incidence.Line)
    (hroot : ¬ (realization.singleRepresentatives root).1.data.layers.IsRootLine line) :
    definition514Equation561SingleAllocatedLabel realization root line =
      (realization.singleNonrootLabelEquiv root
        ⟨(realization.singleRepresentatives root).1.labels line,
          ((realization.singleRepresentatives root).1.labels.mem_nonrootLabelSet
            (realization.singleRepresentatives root).1.data.layers _).2
            ⟨line, hroot, rfl⟩⟩).1 := by
  simp [definition514Equation561SingleAllocatedLabel, hroot]

/-- Every root line of a normalized one-root representative carries the
literal source label `1`. -/
theorem definition514Equation561SingleRepresentative_rootLabel_eq_one
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice)
    (line : (realization.singleRepresentatives root).1.data.incidence.Line)
    (hroot : (realization.singleRepresentatives root).1.data.layers.IsRootLine line) :
    (realization.singleRepresentatives root).1.labels line = 1 := by
  have hmem := ((realization.singleRepresentatives root).1.labels.mem_rootLabelSet
    (realization.singleRepresentatives root).1.data.layers _).2
    ⟨line, hroot, rfl⟩
  have hroots := (realization.singleRepresentatives root).2.1.2.2.1
  rw [hroots] at hmem
  simpa using hmem

/-- The single allocated labeling is injective.  Its literal root lies in
`Q`, while its nonroot image lies in the ambient nonroot carrier. -/
def definition514Equation561SingleAllocatedLabeling
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice) :
    LineLabeling (realization.singleRepresentatives root).1.data.incidence ℕ where
  toEmbedding :=
    ⟨definition514Equation561SingleAllocatedLabel realization root, by
      intro first second heq
      by_cases hfirst : (realization.singleRepresentatives root).1.data.layers.IsRootLine first
      · by_cases hsecond : (realization.singleRepresentatives root).1.data.layers.IsRootLine second
        · apply (realization.singleRepresentatives root).1.labels.injective
          rw [definition514Equation561SingleRepresentative_rootLabel_eq_one
            realization root first hfirst,
            definition514Equation561SingleRepresentative_rootLabel_eq_one
              realization root second hsecond]
        · have hrootQ : root.1 ∈ Q := (Finset.mem_sdiff.1 root.2).1
          have hblock :
              (realization.singleNonrootLabelEquiv root
                ⟨(realization.singleRepresentatives root).1.labels second,
                  ((realization.singleRepresentatives root).1.labels.mem_nonrootLabelSet
                    (realization.singleRepresentatives root).1.data.layers _).2
                    ⟨second, hsecond, rfl⟩⟩).1 ∈
                realization.componentBlocks (some root) :=
            (realization.singleNonrootLabelEquiv root _).2
          have hambient := realization.componentBlocks_subset (some root) hblock
          have heq' : root.1 =
              (realization.singleNonrootLabelEquiv root
                ⟨(realization.singleRepresentatives root).1.labels second,
                  ((realization.singleRepresentatives root).1.labels.mem_nonrootLabelSet
                    (realization.singleRepresentatives root).1.data.layers _).2
                    ⟨second, hsecond, rfl⟩⟩).1 := by
            simpa [definition514Equation561SingleAllocatedLabel, hfirst, hsecond]
              using heq
          rw [← heq'] at hambient
          exact False.elim ((Finset.disjoint_left.mp rhs.ambientRootLabels_disjoint)
            hrootQ hambient)
      · by_cases hsecond : (realization.singleRepresentatives root).1.data.layers.IsRootLine second
        · have hrootQ : root.1 ∈ Q := (Finset.mem_sdiff.1 root.2).1
          have hblock :
              (realization.singleNonrootLabelEquiv root
                ⟨(realization.singleRepresentatives root).1.labels first,
                  ((realization.singleRepresentatives root).1.labels.mem_nonrootLabelSet
                    (realization.singleRepresentatives root).1.data.layers _).2
                    ⟨first, hfirst, rfl⟩⟩).1 ∈
                realization.componentBlocks (some root) :=
            (realization.singleNonrootLabelEquiv root _).2
          have hambient := realization.componentBlocks_subset (some root) hblock
          have heq' :
              (realization.singleNonrootLabelEquiv root
                ⟨(realization.singleRepresentatives root).1.labels first,
                  ((realization.singleRepresentatives root).1.labels.mem_nonrootLabelSet
                    (realization.singleRepresentatives root).1.data.layers _).2
                    ⟨first, hfirst, rfl⟩⟩).1 = root.1 := by
            simpa [definition514Equation561SingleAllocatedLabel, hfirst, hsecond]
              using heq
          rw [heq'] at hambient
          exact False.elim ((Finset.disjoint_left.mp rhs.ambientRootLabels_disjoint)
            hrootQ hambient)
        · have hsubtype :
              realization.singleNonrootLabelEquiv root
                  ⟨(realization.singleRepresentatives root).1.labels first,
                    ((realization.singleRepresentatives root).1.labels.mem_nonrootLabelSet
                      (realization.singleRepresentatives root).1.data.layers _).2
                      ⟨first, hfirst, rfl⟩⟩ =
                realization.singleNonrootLabelEquiv root
                  ⟨(realization.singleRepresentatives root).1.labels second,
                    ((realization.singleRepresentatives root).1.labels.mem_nonrootLabelSet
                      (realization.singleRepresentatives root).1.data.layers _).2
                      ⟨second, hsecond, rfl⟩⟩ := by
            apply Subtype.ext
            simpa [definition514Equation561SingleAllocatedLabel, hfirst, hsecond]
              using heq
          have hlabels :
              (realization.singleRepresentatives root).1.labels first =
                (realization.singleRepresentatives root).1.labels second :=
            congrArg Subtype.val
              ((realization.singleNonrootLabelEquiv root).injective hsubtype)
          exact (realization.singleRepresentatives root).1.labels.injective hlabels⟩

/-- A normalized one-root representative relabeled to its literal discarded
root and its independently allocated nonroot block. -/
def definition514Equation561AllocatedSingleMolecule
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice) :
    LabeledMolecule where
  data := (realization.singleRepresentatives root).1.data
  wellFormed := (realization.singleRepresentatives root).1.wellFormed
  labels := definition514Equation561SingleAllocatedLabeling realization root

@[simp] theorem definition514Equation561AllocatedSingleMolecule_data
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice) :
    (definition514Equation561AllocatedSingleMolecule realization root).data =
      (realization.singleRepresentatives root).1.data :=
  rfl

/-- Exact literal singleton root carrier of a relabeled single component. -/
theorem definition514Equation561AllocatedSingleMolecule_rootLabelSet
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice) :
    (definition514Equation561AllocatedSingleMolecule realization root).labels.rootLabelSet
        (definition514Equation561AllocatedSingleMolecule realization root).data.layers =
      {root.1} := by
  ext label
  constructor
  · intro hlabel
    obtain ⟨line, hroot, hvalue⟩ :=
      ((definition514Equation561AllocatedSingleMolecule realization root).labels.mem_rootLabelSet
        _ label).1 hlabel
    change definition514Equation561SingleAllocatedLabel realization root line = label at hvalue
    rw [definition514Equation561SingleAllocatedLabel_root realization root line hroot]
      at hvalue
    simp [← hvalue]
  · intro hlabel
    have hvalue : label = root.1 := by simpa using hlabel
    have hsourceRoots := (realization.singleRepresentatives root).2.1.2.2.1
    have hone : (1 : ℕ) ∈ Finset.Icc 1 1 := by simp
    rw [← hsourceRoots] at hone
    obtain ⟨line, hlineRoot, _hlineValue⟩ :=
      ((realization.singleRepresentatives root).1.labels.mem_rootLabelSet
        _ 1).1 hone
    exact ((definition514Equation561AllocatedSingleMolecule realization root).labels.mem_rootLabelSet
      _ label).2 ⟨line, hlineRoot, by
        change definition514Equation561SingleAllocatedLabel realization root line = label
        rw [definition514Equation561SingleAllocatedLabel_root realization root line hlineRoot,
          hvalue]⟩

/-- Exact allocated nonroot carrier of a relabeled single component. -/
theorem definition514Equation561AllocatedSingleMolecule_nonrootLabelSet
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice) :
    (definition514Equation561AllocatedSingleMolecule realization root).labels.nonrootLabelSet
        (definition514Equation561AllocatedSingleMolecule realization root).data.layers =
      realization.componentBlocks (some root) := by
  ext label
  constructor
  · intro hlabel
    obtain ⟨line, hroot, hvalue⟩ :=
      ((definition514Equation561AllocatedSingleMolecule realization root).labels.mem_nonrootLabelSet
        _ label).1 hlabel
    change definition514Equation561SingleAllocatedLabel realization root line = label at hvalue
    rw [definition514Equation561SingleAllocatedLabel_nonroot realization root line hroot]
      at hvalue
    rw [← hvalue]
    exact (realization.singleNonrootLabelEquiv root _).2
  · intro hlabel
    let target : {label : ℕ // label ∈ realization.componentBlocks (some root)} :=
      ⟨label, hlabel⟩
    let source := (realization.singleNonrootLabelEquiv root).symm target
    obtain ⟨line, hroot, hsource⟩ :=
      ((realization.singleRepresentatives root).1.labels.mem_nonrootLabelSet
        _ source.1).1 source.2
    refine ((definition514Equation561AllocatedSingleMolecule realization root).labels.mem_nonrootLabelSet
      _ label).2 ⟨line, hroot, ?_⟩
    change definition514Equation561SingleAllocatedLabel realization root line = label
    rw [definition514Equation561SingleAllocatedLabel_nonroot realization root line hroot]
    have hinput :
        (⟨(realization.singleRepresentatives root).1.labels line,
          ((realization.singleRepresentatives root).1.labels.mem_nonrootLabelSet
            (realization.singleRepresentatives root).1.data.layers _).2
            ⟨line, hroot, rfl⟩⟩ :
          {label : ℕ // label ∈
            (realization.singleRepresentatives root).1.labels.nonrootLabelSet
              (realization.singleRepresentatives root).1.data.layers}) = source :=
      Subtype.ext hsource
    rw [hinput]
    simpa only [target] using congrArg Subtype.val
      ((realization.singleNonrootLabelEquiv root).apply_symm_apply target)

/-- A relabeled single component uses exactly its literal root and allocated
nonroot block. -/
theorem definition514Equation561AllocatedSingleMolecule_labelSet
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice) :
    (definition514Equation561AllocatedSingleMolecule realization root).labels.labelSet =
      {root.1} ∪ realization.componentBlocks (some root) := by
  rw [← (definition514Equation561AllocatedSingleMolecule realization root).labels.rootLabelSet_union_nonrootLabelSet
    (definition514Equation561AllocatedSingleMolecule realization root).data.layers,
    definition514Equation561AllocatedSingleMolecule_rootLabelSet,
    definition514Equation561AllocatedSingleMolecule_nonrootLabelSet]

/-- Relabeling the normalized one-root representative produces an exact
arbitrary-root representative at the displayed singleton. -/
theorem definition514Equation561AllocatedSingleMolecule_exact
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice) :
    Definition57ExactIsFRepresentativeAtRoot parameters ell {root.1}
      (definition514Equation561AllocatedSingleMolecule realization root) := by
  rcases (realization.singleRepresentatives root).2 with
    ⟨⟨hpositive, hsingle, _hroots, hcomponents, hbounds, hforest⟩, hcap⟩
  exact ⟨⟨hpositive, hsingle,
    definition514Equation561AllocatedSingleMolecule_rootLabelSet realization root,
    hcomponents, hbounds, hforest⟩, hcap⟩

/-- The relabeled molecule attached uniformly to a displayed component. -/
def definition514Equation561AllocatedComponent
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition514Equation561Component rhs.classChoice → LabeledMolecule
  | none => definition514Equation561AllocatedRetainedMolecule realization
  | some root => definition514Equation561AllocatedSingleMolecule realization root

/-- Literal root finset attached to a displayed component. -/
def definition514Equation561ComponentRootBlock
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q) :
    Definition514Equation561Component choice → Finset ℕ
  | none => choice.retainedRootLabels
  | some root => {root.1}

/-- Each allocated component has exactly its literal root block. -/
theorem definition514Equation561AllocatedComponent_rootLabelSet
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    (definition514Equation561AllocatedComponent realization part).labels.rootLabelSet
        (definition514Equation561AllocatedComponent realization part).data.layers =
      definition514Equation561ComponentRootBlock rhs.classChoice part := by
  cases part with
  | none => exact definition514Equation561AllocatedRetainedMolecule_rootLabelSet realization
  | some root => exact definition514Equation561AllocatedSingleMolecule_rootLabelSet realization root

/-- Each allocated component has exactly its stored nonroot block. -/
theorem definition514Equation561AllocatedComponent_nonrootLabelSet
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    (definition514Equation561AllocatedComponent realization part).labels.nonrootLabelSet
        (definition514Equation561AllocatedComponent realization part).data.layers =
      realization.componentBlocks part := by
  cases part with
  | none => exact definition514Equation561AllocatedRetainedMolecule_nonrootLabelSet realization
  | some root => exact definition514Equation561AllocatedSingleMolecule_nonrootLabelSet realization root

/-- Full label carrier of each allocated component. -/
theorem definition514Equation561AllocatedComponent_labelSet
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    (definition514Equation561AllocatedComponent realization part).labels.labelSet =
      definition514Equation561ComponentRootBlock rhs.classChoice part ∪
        realization.componentBlocks part := by
  cases part with
  | none => exact definition514Equation561AllocatedRetainedMolecule_labelSet realization
  | some root => exact definition514Equation561AllocatedSingleMolecule_labelSet realization root

/-- Every allocated component is an exact Definition-5.7 representative at
its displayed literal root block. -/
theorem definition514Equation561AllocatedComponent_exact
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    Definition57ExactIsFRepresentativeAtRoot parameters ell
      (definition514Equation561ComponentRootBlock rhs.classChoice part)
      (definition514Equation561AllocatedComponent realization part) := by
  cases part with
  | none => exact definition514Equation561AllocatedRetainedMolecule_exact realization
  | some root => exact definition514Equation561AllocatedSingleMolecule_exact realization root

/-! ## Exact pairwise carrier separation -/

/-- Every displayed component root block is a literal subset of `Q`. -/
theorem definition514Equation561ComponentRootBlock_subset
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (part : Definition514Equation561Component choice) :
    definition514Equation561ComponentRootBlock choice part ⊆ Q := by
  cases part with
  | none => exact choice.retainedRootLabels_subset
  | some root =>
      intro label hlabel
      change label ∈ ({root.1} : Finset ℕ) at hlabel
      have hvalue : label = root.1 := by simpa using hlabel
      rw [hvalue]
      exact (Finset.mem_sdiff.1 root.2).1

/-- Distinct displayed components have disjoint literal root blocks. -/
theorem definition514Equation561ComponentRootBlock_disjoint
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    {first second : Definition514Equation561Component choice}
    (hne : first ≠ second) :
    Disjoint (definition514Equation561ComponentRootBlock choice first)
      (definition514Equation561ComponentRootBlock choice second) := by
  cases first with
  | none =>
      cases second with
      | none => exact False.elim (hne rfl)
      | some root =>
          rw [Finset.disjoint_left]
          intro label hretained hroot
          change label ∈ ({root.1} : Finset ℕ) at hroot
          have hvalue : label = root.1 := by simpa using hroot
          rw [hvalue] at hretained
          exact (Finset.mem_sdiff.1 root.2).2 hretained
  | some firstRoot =>
      cases second with
      | none =>
          rw [Finset.disjoint_left]
          intro label hroot hretained
          change label ∈ ({firstRoot.1} : Finset ℕ) at hroot
          have hvalue : label = firstRoot.1 := by simpa using hroot
          rw [hvalue] at hretained
          exact (Finset.mem_sdiff.1 firstRoot.2).2 hretained
      | some secondRoot =>
          rw [Finset.disjoint_left]
          intro label hfirst hsecond
          change label ∈ ({firstRoot.1} : Finset ℕ) at hfirst
          change label ∈ ({secondRoot.1} : Finset ℕ) at hsecond
          have hfirstValue : label = firstRoot.1 := by simpa using hfirst
          have hsecondValue : label = secondRoot.1 := by simpa using hsecond
          apply hne
          congr
          apply Subtype.ext
          exact hfirstValue.symm.trans hsecondValue

/-- A component root block is disjoint from every allocated nonroot block,
including its own. -/
theorem definition514Equation561ComponentRootBlock_disjoint_nonrootBlock
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (rootPart nonrootPart : Definition514Equation561Component rhs.classChoice) :
    Disjoint
      (definition514Equation561ComponentRootBlock rhs.classChoice rootPart)
      (realization.componentBlocks nonrootPart) := by
  rw [Finset.disjoint_left]
  intro label hroot hnonroot
  exact (Finset.disjoint_left.mp rhs.ambientRootLabels_disjoint)
    (definition514Equation561ComponentRootBlock_subset rhs.classChoice rootPart hroot)
    (realization.componentBlocks_subset nonrootPart hnonroot)

/-- Distinct allocated component molecules have disjoint complete literal
label carriers. -/
theorem definition514Equation561AllocatedComponent_labelSet_disjoint
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    {first second : Definition514Equation561Component rhs.classChoice}
    (hne : first ≠ second) :
    Disjoint
      (definition514Equation561AllocatedComponent realization first).labels.labelSet
      (definition514Equation561AllocatedComponent realization second).labels.labelSet := by
  rw [definition514Equation561AllocatedComponent_labelSet,
    definition514Equation561AllocatedComponent_labelSet,
    Finset.disjoint_left]
  intro label hfirst hsecond
  rcases Finset.mem_union.1 hfirst with hfirstRoot | hfirstNonroot
  · rcases Finset.mem_union.1 hsecond with hsecondRoot | hsecondNonroot
    · exact (Finset.disjoint_left.mp
        (definition514Equation561ComponentRootBlock_disjoint rhs.classChoice hne))
        hfirstRoot hsecondRoot
    · exact (Finset.disjoint_left.mp
        (definition514Equation561ComponentRootBlock_disjoint_nonrootBlock
          realization first second)) hfirstRoot hsecondNonroot
  · rcases Finset.mem_union.1 hsecond with hsecondRoot | hsecondNonroot
    · exact (Finset.disjoint_left.mp
        (definition514Equation561ComponentRootBlock_disjoint_nonrootBlock
          realization second first)) hsecondRoot hfirstNonroot
    · exact (Finset.disjoint_left.mp
        (realization.componentBlocks_disjoint hne)) hfirstNonroot hsecondNonroot

/-! ## Displayed root and nonroot unions -/

/-- Membership in a fold of finite-set unions is witnessed at one list
position. -/
private theorem definition514_mem_foldr_union_iff
    {α : Type*} [DecidableEq α] (sets : List (Finset α)) (value : α) :
    value ∈ sets.foldr (· ∪ ·) ∅ ↔ ∃ set ∈ sets, value ∈ set := by
  induction sets with
  | nil => simp
  | cons head tail ih =>
      simp only [List.foldr_cons, Finset.mem_union, ih]
      constructor
      · intro h
        rcases h with hhead | ⟨set, hset, hvalue⟩
        · exact ⟨head, List.mem_cons_self, hhead⟩
        · exact ⟨set, List.mem_cons_of_mem _ hset, hvalue⟩
      · rintro ⟨set, hset, hvalue⟩
        rcases List.mem_cons.1 hset with rfl | htail
        · exact Or.inl hvalue
        · exact Or.inr ⟨set, htail, hvalue⟩

/-- The displayed root blocks exhaust exactly the fixed ambient root set. -/
theorem definition514Equation561ComponentRootBlocks_union_eq
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    (rhs.componentOrder.map
      (definition514Equation561ComponentRootBlock rhs.classChoice)).foldr
        (· ∪ ·) ∅ = Q := by
  ext label
  rw [definition514_mem_foldr_union_iff]
  constructor
  · rintro ⟨block, hblock, hlabel⟩
    obtain ⟨part, hpart, rfl⟩ := List.mem_map.1 hblock
    exact definition514Equation561ComponentRootBlock_subset
      rhs.classChoice part hlabel
  · intro hlabel
    by_cases hretained : label ∈ rhs.classChoice.retainedRootLabels
    · refine ⟨rhs.classChoice.retainedRootLabels, List.mem_map.2 ⟨none, ?_, rfl⟩,
        hretained⟩
      apply List.mem_toFinset.1
      rw [rhs.componentOrder_toFinset]
      exact Finset.mem_univ none
    · let root : Definition514Equation561DiscardedRoot rhs.classChoice :=
        ⟨label, Finset.mem_sdiff.2 ⟨hlabel, hretained⟩⟩
      refine ⟨{root.1}, List.mem_map.2 ⟨some root, ?_, rfl⟩, ?_⟩
      apply List.mem_toFinset.1
      rw [rhs.componentOrder_toFinset]
      exact Finset.mem_univ (some root)
      simp [root]

/-- The displayed nonroot blocks exhaust exactly the literal ambient
nonroot carrier. -/
theorem definition514Equation561ComponentNonrootBlocks_union_eq
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (rhs.componentOrder.map realization.componentBlocks).foldr
        (· ∪ ·) ∅ = rhs.ambientNonrootLabels := by
  rw [← realization.allocation_blocks]
  exact rhs.allocation_blocks_union_eq

/-- The complete displayed component carriers exhaust exactly `Q` together
with the literal ambient nonroot carrier. -/
theorem definition514Equation561AllocatedComponentLabelSets_union_eq
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (rhs.componentOrder.map
      (fun part =>
        (definition514Equation561AllocatedComponent realization part
          ).labels.labelSet)).foldr (· ∪ ·) ∅ =
      Q ∪ rhs.ambientNonrootLabels := by
  ext label
  simp only [definition514_mem_foldr_union_iff, List.mem_map]
  constructor
  · rintro ⟨set, ⟨part, hpart, rfl⟩, hlabel⟩
    rw [definition514Equation561AllocatedComponent_labelSet] at hlabel
    rcases Finset.mem_union.1 hlabel with hroot | hnonroot
    · exact Finset.mem_union_left _
        (definition514Equation561ComponentRootBlock_subset
          rhs.classChoice part hroot)
    · exact Finset.mem_union_right _
        (realization.componentBlocks_subset part hnonroot)
  · intro hlabel
    rcases Finset.mem_union.1 hlabel with hroot | hnonroot
    · have hblocks : label ∈
          (rhs.componentOrder.map
            (definition514Equation561ComponentRootBlock rhs.classChoice)).foldr
              (· ∪ ·) ∅ := by
        rw [definition514Equation561ComponentRootBlocks_union_eq]
        exact hroot
      rw [definition514_mem_foldr_union_iff] at hblocks
      obtain ⟨rootBlock, hrootBlock, hmem⟩ := hblocks
      obtain ⟨part, hpart, hblockEq⟩ := List.mem_map.1 hrootBlock
      subst rootBlock
      refine ⟨_, ⟨part, hpart, rfl⟩, ?_⟩
      rw [definition514Equation561AllocatedComponent_labelSet]
      exact Finset.mem_union_left _ hmem
    · have hblocks : label ∈
          (rhs.componentOrder.map realization.componentBlocks).foldr
            (· ∪ ·) ∅ := by
        rw [definition514Equation561ComponentNonrootBlocks_union_eq realization]
        exact hnonroot
      rw [definition514_mem_foldr_union_iff] at hblocks
      obtain ⟨block, hblock, hmem⟩ := hblocks
      obtain ⟨part, hpart, hblockEq⟩ := List.mem_map.1 hblock
      subst block
      refine ⟨_, ⟨part, hpart, rfl⟩, ?_⟩
      rw [definition514Equation561AllocatedComponent_labelSet]
      exact Finset.mem_union_right _ hmem

/-! ## Common layer bounds -/

/-- Canonical bounds of a molecule supported only at layer `ell`. -/
def definition514Equation561SingleLayerBounds (ell : ℕ) : LayerBounds where
  ellLo := ell
  ellHi := ell
  nonempty := le_rfl

/-- A single-layer molecule has the canonical literal bounds record. -/
theorem definition514Equation561_bounds_eq_singleLayerBounds
    (M : LabeledMolecule) (hsingle : Definition57IsSingleLayerAt ell M) :
    M.data.layers.bounds = definition514Equation561SingleLayerBounds ell := by
  cases hbounds : M.data.layers.bounds with
  | mk lo hi hnonempty =>
      simp only [Definition57IsSingleLayerAt, hbounds] at hsingle
      obtain ⟨rfl, rfl⟩ := hsingle
      rfl

/-- Every allocated component has the same literal layer-bounds record. -/
theorem definition514Equation561AllocatedComponent_bounds
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    (definition514Equation561AllocatedComponent realization part).data.layers.bounds =
      definition514Equation561SingleLayerBounds ell :=
  definition514Equation561_bounds_eq_singleLayerBounds _
    (definition514Equation561AllocatedComponent_exact realization part).1.2.1

/-- Pairwise bounds equality required by every binary Definition-5.7
disjoint-union step. -/
theorem definition514Equation561AllocatedComponent_bounds_eq
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (first second : Definition514Equation561Component rhs.classChoice) :
    (definition514Equation561AllocatedComponent realization first).data.layers.bounds =
      (definition514Equation561AllocatedComponent realization second).data.layers.bounds := by
  rw [definition514Equation561AllocatedComponent_bounds,
    definition514Equation561AllocatedComponent_bounds]

/-! ## Transport of the retained previous-label marking -/

/-- Previous labels after the retained component has been relabeled.  The
definition takes the image of the exact source lines carrying the marking,
so it records linewise transport rather than an arbitrary equicardinal set. -/
def definition514Equation561AllocatedPreviousLabels
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Finset ℕ :=
  (realization.retainedRepresentative.marked.molecule.1.labels.linesLabeledBy
    realization.retainedPreviousLabels).image
      (definition514Equation561AllocatedRetainedMolecule realization).labels

/-- The allocated previous-label set is contained in the relabeled retained
component's genuine label carrier. -/
theorem definition514Equation561AllocatedPreviousLabels_subset
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    definition514Equation561AllocatedPreviousLabels realization ⊆
      (definition514Equation561AllocatedRetainedMolecule realization
        ).labels.labelSet := by
  intro label hlabel
  obtain ⟨line, _hline, rfl⟩ := Finset.mem_image.1 hlabel
  exact ((definition514Equation561AllocatedRetainedMolecule realization
    ).labels.mem_labelSet _).2 ⟨line, rfl⟩

/-- Exact linewise transport law for the previous-label marking. -/
theorem definition514Equation561AllocatedPreviousLabels_mem_iff
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (line : realization.retainedRepresentative.marked.molecule.1.data.incidence.Line) :
    (definition514Equation561AllocatedRetainedMolecule realization).labels line ∈
        definition514Equation561AllocatedPreviousLabels realization ↔
      realization.retainedRepresentative.marked.molecule.1.labels line ∈
        realization.retainedPreviousLabels := by
  rw [definition514Equation561AllocatedPreviousLabels,
    Finset.mem_image]
  constructor
  · rintro ⟨source, hsource, heq⟩
    have hline : source = line :=
      (definition514Equation561AllocatedRetainedMolecule realization
        ).labels.injective heq
    subst source
    exact (realization.retainedRepresentative.marked.molecule.1.labels.mem_linesLabeledBy
      realization.retainedPreviousLabels line).1 hsource
  · intro hline
    exact ⟨line,
      (realization.retainedRepresentative.marked.molecule.1.labels.mem_linesLabeledBy
        realization.retainedPreviousLabels line).2 hline, rfl⟩

/-! ## Recursive displayed-order disjoint union -/

/-- Root labels of a literal binary labeled disjoint union are exactly the
union of the two root-label carriers. -/
theorem definition514LabeledDisjointUnion_rootLabelSet
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet) :
    (LabeledMolecule.disjointUnion left right boundsEq labelDisjoint
      ).labels.rootLabelSet
        (LabeledMolecule.disjointUnion left right boundsEq labelDisjoint
          ).data.layers =
      left.labels.rootLabelSet left.data.layers ∪
        right.labels.rootLabelSet right.data.layers := by
  ext label
  constructor
  · intro hlabel
    obtain ⟨line, hroot, hvalue⟩ :=
      ((LabeledMolecule.disjointUnion left right boundsEq labelDisjoint
        ).labels.mem_rootLabelSet _ label).1 hlabel
    obtain ⟨source, hsource⟩ :=
      (RawIncidence.disjointUnionLineEquiv left.data.incidence
        right.data.incidence).surjective line
    subst line
    cases source with
    | inl line =>
        have hsourceRoot : left.data.layers.IsRootLine line := by
          change (MoleculeData.disjointUnionLayers left.data right.data boundsEq
            ).IsRootLine
              (RawIncidence.inlLine left.data.incidence right.data.incidence line)
            at hroot
          unfold LayerData.IsRootLine at hroot
          rw [MoleculeData.disjointUnionLayers_finishLayer_inl] at hroot
          exact hroot
        change LabeledMolecule.disjointUnionLabeling left right labelDisjoint
          (RawIncidence.inlLine left.data.incidence right.data.incidence line) =
            label at hvalue
        rw [LabeledMolecule.disjointUnionLabeling_inl] at hvalue
        apply Finset.mem_union_left
        exact (left.labels.mem_rootLabelSet left.data.layers label).2
          ⟨line, hsourceRoot, hvalue⟩
    | inr line =>
        have hsourceRoot : right.data.layers.IsRootLine line := by
          change (MoleculeData.disjointUnionLayers left.data right.data boundsEq
            ).IsRootLine
              (RawIncidence.inrLine left.data.incidence right.data.incidence line)
            at hroot
          unfold LayerData.IsRootLine at hroot
          rw [MoleculeData.disjointUnionLayers_finishLayer_inr] at hroot
          change FinishLayer.cast boundsEq.symm
            (right.data.layers.finishLayer line) =
              (.rootSentinel : FinishLayer left.data.layers.bounds) at hroot
          exact (FinishLayer.cast_eq_rootSentinel_iff boundsEq.symm _).1 hroot
        change LabeledMolecule.disjointUnionLabeling left right labelDisjoint
          (RawIncidence.inrLine left.data.incidence right.data.incidence line) =
            label at hvalue
        rw [LabeledMolecule.disjointUnionLabeling_inr] at hvalue
        apply Finset.mem_union_right
        exact (right.labels.mem_rootLabelSet right.data.layers label).2
          ⟨line, hsourceRoot, hvalue⟩
  · intro hlabel
    rcases Finset.mem_union.1 hlabel with hleft | hright
    · obtain ⟨line, hroot, hvalue⟩ :=
        (left.labels.mem_rootLabelSet left.data.layers label).1 hleft
      exact ((LabeledMolecule.disjointUnion left right boundsEq labelDisjoint
        ).labels.mem_rootLabelSet _ label).2
        ⟨RawIncidence.inlLine left.data.incidence right.data.incidence line,
          by
            change (MoleculeData.disjointUnionLayers left.data right.data boundsEq
              ).IsRootLine
                (RawIncidence.inlLine left.data.incidence right.data.incidence line)
            unfold LayerData.IsRootLine
            rw [MoleculeData.disjointUnionLayers_finishLayer_inl]
            exact hroot,
          by
            change LabeledMolecule.disjointUnionLabeling left right labelDisjoint
              (RawIncidence.inlLine left.data.incidence right.data.incidence line) =
                label
            rw [LabeledMolecule.disjointUnionLabeling_inl]
            exact hvalue⟩
    · obtain ⟨line, hroot, hvalue⟩ :=
        (right.labels.mem_rootLabelSet right.data.layers label).1 hright
      exact ((LabeledMolecule.disjointUnion left right boundsEq labelDisjoint
        ).labels.mem_rootLabelSet _ label).2
        ⟨RawIncidence.inrLine left.data.incidence right.data.incidence line,
          by
            change (MoleculeData.disjointUnionLayers left.data right.data boundsEq
              ).IsRootLine
                (RawIncidence.inrLine left.data.incidence right.data.incidence line)
            unfold LayerData.IsRootLine
            rw [MoleculeData.disjointUnionLayers_finishLayer_inr]
            change FinishLayer.cast boundsEq.symm
              (right.data.layers.finishLayer line) =
                (.rootSentinel : FinishLayer left.data.layers.bounds)
            exact (FinishLayer.cast_eq_rootSentinel_iff boundsEq.symm _).2 hroot,
          by
            change LabeledMolecule.disjointUnionLabeling left right labelDisjoint
              (RawIncidence.inrLine left.data.incidence right.data.incidence line) =
                label
            rw [LabeledMolecule.disjointUnionLabeling_inr]
            exact hvalue⟩

/-- Nonroot labels of a literal binary labeled disjoint union are exactly the
union of the two nonroot-label carriers. -/
theorem definition514LabeledDisjointUnion_nonrootLabelSet
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet) :
    (LabeledMolecule.disjointUnion left right boundsEq labelDisjoint
      ).labels.nonrootLabelSet
        (LabeledMolecule.disjointUnion left right boundsEq labelDisjoint
          ).data.layers =
      left.labels.nonrootLabelSet left.data.layers ∪
        right.labels.nonrootLabelSet right.data.layers := by
  ext label
  constructor
  · intro hlabel
    obtain ⟨line, hroot, hvalue⟩ :=
      ((LabeledMolecule.disjointUnion left right boundsEq labelDisjoint
        ).labels.mem_nonrootLabelSet _ label).1 hlabel
    obtain ⟨source, hsource⟩ :=
      (RawIncidence.disjointUnionLineEquiv left.data.incidence
        right.data.incidence).surjective line
    subst line
    cases source with
    | inl line =>
        have hsourceRoot : ¬ left.data.layers.IsRootLine line := by
          intro hsourceRoot
          apply hroot
          change (MoleculeData.disjointUnionLayers left.data right.data boundsEq
            ).IsRootLine
              (RawIncidence.inlLine left.data.incidence right.data.incidence line)
          unfold LayerData.IsRootLine
          rw [MoleculeData.disjointUnionLayers_finishLayer_inl]
          exact hsourceRoot
        change LabeledMolecule.disjointUnionLabeling left right labelDisjoint
          (RawIncidence.inlLine left.data.incidence right.data.incidence line) =
            label at hvalue
        rw [LabeledMolecule.disjointUnionLabeling_inl] at hvalue
        apply Finset.mem_union_left
        exact (left.labels.mem_nonrootLabelSet left.data.layers label).2
          ⟨line, hsourceRoot, hvalue⟩
    | inr line =>
        have hsourceRoot : ¬ right.data.layers.IsRootLine line := by
          intro hsourceRoot
          apply hroot
          change (MoleculeData.disjointUnionLayers left.data right.data boundsEq
            ).IsRootLine
              (RawIncidence.inrLine left.data.incidence right.data.incidence line)
          unfold LayerData.IsRootLine
          rw [MoleculeData.disjointUnionLayers_finishLayer_inr]
          change FinishLayer.cast boundsEq.symm
            (right.data.layers.finishLayer line) =
              (.rootSentinel : FinishLayer left.data.layers.bounds)
          exact (FinishLayer.cast_eq_rootSentinel_iff boundsEq.symm _).2 hsourceRoot
        change LabeledMolecule.disjointUnionLabeling left right labelDisjoint
          (RawIncidence.inrLine left.data.incidence right.data.incidence line) =
            label at hvalue
        rw [LabeledMolecule.disjointUnionLabeling_inr] at hvalue
        apply Finset.mem_union_right
        exact (right.labels.mem_nonrootLabelSet right.data.layers label).2
          ⟨line, hsourceRoot, hvalue⟩
  · intro hlabel
    rcases Finset.mem_union.1 hlabel with hleft | hright
    · obtain ⟨line, hroot, hvalue⟩ :=
        (left.labels.mem_nonrootLabelSet left.data.layers label).1 hleft
      exact ((LabeledMolecule.disjointUnion left right boundsEq labelDisjoint
        ).labels.mem_nonrootLabelSet _ label).2
        ⟨RawIncidence.inlLine left.data.incidence right.data.incidence line,
          by
            intro hunionRoot
            apply hroot
            change (MoleculeData.disjointUnionLayers left.data right.data boundsEq
              ).IsRootLine
                (RawIncidence.inlLine left.data.incidence right.data.incidence line)
              at hunionRoot
            unfold LayerData.IsRootLine at hunionRoot
            rw [MoleculeData.disjointUnionLayers_finishLayer_inl] at hunionRoot
            exact hunionRoot,
          by
            change LabeledMolecule.disjointUnionLabeling left right labelDisjoint
              (RawIncidence.inlLine left.data.incidence right.data.incidence line) =
                label
            rw [LabeledMolecule.disjointUnionLabeling_inl]
            exact hvalue⟩
    · obtain ⟨line, hroot, hvalue⟩ :=
        (right.labels.mem_nonrootLabelSet right.data.layers label).1 hright
      exact ((LabeledMolecule.disjointUnion left right boundsEq labelDisjoint
        ).labels.mem_nonrootLabelSet _ label).2
        ⟨RawIncidence.inrLine left.data.incidence right.data.incidence line,
          by
            intro hunionRoot
            apply hroot
            change (MoleculeData.disjointUnionLayers left.data right.data boundsEq
              ).IsRootLine
                (RawIncidence.inrLine left.data.incidence right.data.incidence line)
              at hunionRoot
            unfold LayerData.IsRootLine at hunionRoot
            rw [MoleculeData.disjointUnionLayers_finishLayer_inr] at hunionRoot
            change FinishLayer.cast boundsEq.symm
              (right.data.layers.finishLayer line) =
                (.rootSentinel : FinishLayer left.data.layers.bounds) at hunionRoot
            exact (FinishLayer.cast_eq_rootSentinel_iff boundsEq.symm _).1 hunionRoot,
          by
            change LabeledMolecule.disjointUnionLabeling left right labelDisjoint
              (RawIncidence.inrLine left.data.incidence right.data.incidence line) =
                label
            rw [LabeledMolecule.disjointUnionLabeling_inr]
            exact hvalue⟩

/-- Complete data carried by the iterated disjoint union of one nonempty
displayed component list.  Besides the assembled molecule it retains actual
embeddings of all five raw finite carriers and the line-label commuting law.
The count identities are consequences of those literal coproducts and are
not used in place of the embeddings. -/
structure Definition514Equation561FiniteAssemblyState
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (parts : List (Definition514Equation561Component rhs.classChoice)) where
  molecule : LabeledMolecule
  bounds_eq : molecule.data.layers.bounds =
    definition514Equation561SingleLayerBounds ell
  labelSet_eq : molecule.labels.labelSet =
    (parts.map (fun part =>
      (definition514Equation561AllocatedComponent realization part
        ).labels.labelSet)).foldr (· ∪ ·) ∅
  rootLabelSet_eq : molecule.labels.rootLabelSet molecule.data.layers =
    (parts.map
      (definition514Equation561ComponentRootBlock rhs.classChoice)).foldr
        (· ∪ ·) ∅
  nonrootLabelSet_eq : molecule.labels.nonrootLabelSet molecule.data.layers =
    (parts.map realization.componentBlocks).foldr (· ∪ ·) ∅
  atomEmbedding : ∀ part, part ∈ parts →
    (definition514Equation561AllocatedComponent realization part
      ).data.incidence.Atom ↪ molecule.data.incidence.Atom
  edgeEmbedding : ∀ part, part ∈ parts →
    (definition514Equation561AllocatedComponent realization part
      ).data.incidence.Edge ↪ molecule.data.incidence.Edge
  portEmbedding : ∀ part, part ∈ parts →
    (definition514Equation561AllocatedComponent realization part
      ).data.incidence.Port ↪ molecule.data.incidence.Port
  lineEmbedding : ∀ part, part ∈ parts →
    (definition514Equation561AllocatedComponent realization part
      ).data.incidence.Line ↪ molecule.data.incidence.Line
  linkEmbedding : ∀ part, part ∈ parts →
    (definition514Equation561AllocatedComponent realization part
      ).data.incidence.Link ↪ molecule.data.incidence.Link
  lineEmbedding_label : ∀ part hpart line,
    molecule.labels (lineEmbedding part hpart line) =
      (definition514Equation561AllocatedComponent realization part
        ).labels line
  atomCount_eq : molecule.data.incidence.atomCount =
    (parts.map (fun part =>
      (definition514Equation561AllocatedComponent realization part
        ).data.incidence.atomCount)).sum
  edgeCount_eq : molecule.data.incidence.edgeCount =
    (parts.map (fun part =>
      (definition514Equation561AllocatedComponent realization part
        ).data.incidence.edgeCount)).sum
  portCount_eq : molecule.data.incidence.portCount =
    (parts.map (fun part =>
      (definition514Equation561AllocatedComponent realization part
        ).data.incidence.portCount)).sum
  lineCount_eq : molecule.data.incidence.lineCount =
    (parts.map (fun part =>
      (definition514Equation561AllocatedComponent realization part
        ).data.incidence.lineCount)).sum
  linkCount_eq : molecule.data.incidence.linkCount =
    (parts.map (fun part =>
      (definition514Equation561AllocatedComponent realization part
        ).data.incidence.linkCount)).sum

/-- A head component is disjoint from the complete carrier union of a nodup
tail. -/
theorem definition514Equation561AllocatedComponent_disjoint_tailUnion
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (head : Definition514Equation561Component rhs.classChoice)
    (tail : List (Definition514Equation561Component rhs.classChoice))
    (hhead : head ∉ tail) :
    Disjoint
      (definition514Equation561AllocatedComponent realization head).labels.labelSet
      ((tail.map (fun part =>
        (definition514Equation561AllocatedComponent realization part
          ).labels.labelSet)).foldr (· ∪ ·) ∅) := by
  rw [Finset.disjoint_left]
  intro label hlabel htail
  rw [definition514_mem_foldr_union_iff] at htail
  obtain ⟨carrier, hcarrier, hmem⟩ := htail
  obtain ⟨part, hpart, rfl⟩ := List.mem_map.1 hcarrier
  have hne : head ≠ part := by
    intro heq
    subst part
    exact hhead hpart
  exact (Finset.disjoint_left.mp
    (definition514Equation561AllocatedComponent_labelSet_disjoint realization
      hne)) hlabel hmem

/-- Singleton assembly state. -/
def definition514Equation561FiniteAssemblyState_singleton
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    Definition514Equation561FiniteAssemblyState realization [part] where
  molecule := definition514Equation561AllocatedComponent realization part
  bounds_eq := definition514Equation561AllocatedComponent_bounds realization part
  labelSet_eq := by simp
  rootLabelSet_eq := by
    simpa using definition514Equation561AllocatedComponent_rootLabelSet
      realization part
  nonrootLabelSet_eq := by
    simpa using definition514Equation561AllocatedComponent_nonrootLabelSet
      realization part
  atomEmbedding := by
    intro target _h
    have heq : target = part := by simpa using _h
    subst target
    exact Function.Embedding.refl _
  edgeEmbedding := by
    intro target _h
    have heq : target = part := by simpa using _h
    subst target
    exact Function.Embedding.refl _
  portEmbedding := by
    intro target _h
    have heq : target = part := by simpa using _h
    subst target
    exact Function.Embedding.refl _
  lineEmbedding := by
    intro target _h
    have heq : target = part := by simpa using _h
    subst target
    exact Function.Embedding.refl _
  linkEmbedding := by
    intro target _h
    have heq : target = part := by simpa using _h
    subst target
    exact Function.Embedding.refl _
  lineEmbedding_label := by
    intro target htarget line
    have heq : target = part := by simpa using htarget
    subst target
    rfl
  atomCount_eq := by simp
  edgeCount_eq := by simp
  portCount_eq := by simp
  lineCount_eq := by simp
  linkCount_eq := by simp

/-- Line embedding used by one recursive cons step.  It is a definition
rather than an anonymous record term so that the label-commuting square can
be reduced without eliminating a proof into data. -/
def definition514Equation561FiniteAssemblyConsLineEmbedding
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (head : Definition514Equation561Component rhs.classChoice)
    (tail : List (Definition514Equation561Component rhs.classChoice))
    (tailState : Definition514Equation561FiniteAssemblyState realization tail)
    (assembled : LabeledMolecule)
    (hdata : assembled.data.incidence =
      RawIncidence.disjointUnion
        (definition514Equation561AllocatedComponent realization head
          ).data.incidence
        tailState.molecule.data.incidence)
    (part : Definition514Equation561Component rhs.classChoice)
    (hpart : part ∈ head :: tail) :
    (definition514Equation561AllocatedComponent realization part
      ).data.incidence.Line ↪ assembled.data.incidence.Line := by
  rw [hdata]
  if heq : part = head then
    subst part
    exact RawIncidence.inlLine
      (definition514Equation561AllocatedComponent realization head
        ).data.incidence
      tailState.molecule.data.incidence
  else
    have htail : part ∈ tail := (List.mem_cons.1 hpart).resolve_left heq
    exact (tailState.lineEmbedding part htail).trans
      (RawIncidence.inrLine
        (definition514Equation561AllocatedComponent realization head
          ).data.incidence
        tailState.molecule.data.incidence)

/-- Add one head component to an already assembled nonempty tail by the
literal Definition-5.7 disjoint union. -/
def definition514Equation561FiniteAssemblyState_cons
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (head : Definition514Equation561Component rhs.classChoice)
    (tail : List (Definition514Equation561Component rhs.classChoice))
    (tailState : Definition514Equation561FiniteAssemblyState realization tail)
    (hhead : head ∉ tail) :
    Definition514Equation561FiniteAssemblyState realization (head :: tail) := by
  let headMolecule :=
    definition514Equation561AllocatedComponent realization head
  have boundsEq : headMolecule.data.layers.bounds =
      tailState.molecule.data.layers.bounds := by
    rw [definition514Equation561AllocatedComponent_bounds,
      tailState.bounds_eq]
  have labelDisjoint : Disjoint headMolecule.labels.labelSet
      tailState.molecule.labels.labelSet := by
    rw [tailState.labelSet_eq]
    exact definition514Equation561AllocatedComponent_disjoint_tailUnion
      realization head tail hhead
  let assembled := LabeledMolecule.disjointUnion headMolecule
    tailState.molecule boundsEq labelDisjoint
  have assembledData : assembled.data.incidence =
      RawIncidence.disjointUnion headMolecule.data.incidence
        tailState.molecule.data.incidence := rfl
  refine {
    molecule := assembled
    bounds_eq := ?_
    labelSet_eq := ?_
    rootLabelSet_eq := ?_
    nonrootLabelSet_eq := ?_
    atomEmbedding := ?_
    edgeEmbedding := ?_
    portEmbedding := ?_
    lineEmbedding := ?_
    linkEmbedding := ?_
    lineEmbedding_label := ?_
    atomCount_eq := ?_
    edgeCount_eq := ?_
    portCount_eq := ?_
    lineCount_eq := ?_
    linkCount_eq := ?_ }
  · change headMolecule.data.layers.bounds =
      definition514Equation561SingleLayerBounds ell
    exact definition514Equation561AllocatedComponent_bounds realization head
  · calc
      assembled.labels.labelSet =
          headMolecule.labels.labelSet ∪ tailState.molecule.labels.labelSet :=
        LabeledMolecule.disjointUnion_labelSet headMolecule tailState.molecule
          boundsEq labelDisjoint
      _ = headMolecule.labels.labelSet ∪
          ((tail.map (fun part =>
            (definition514Equation561AllocatedComponent realization part
              ).labels.labelSet)).foldr (· ∪ ·) ∅) := by
        rw [tailState.labelSet_eq]
      _ = _ := rfl
  · calc
      assembled.labels.rootLabelSet assembled.data.layers =
          headMolecule.labels.rootLabelSet headMolecule.data.layers ∪
            tailState.molecule.labels.rootLabelSet
              tailState.molecule.data.layers :=
        definition514LabeledDisjointUnion_rootLabelSet headMolecule
          tailState.molecule boundsEq labelDisjoint
      _ = definition514Equation561ComponentRootBlock rhs.classChoice head ∪
          ((tail.map
            (definition514Equation561ComponentRootBlock rhs.classChoice)
            ).foldr (· ∪ ·) ∅) := by
        rw [definition514Equation561AllocatedComponent_rootLabelSet,
          tailState.rootLabelSet_eq]
      _ = _ := rfl
  · calc
      assembled.labels.nonrootLabelSet assembled.data.layers =
          headMolecule.labels.nonrootLabelSet headMolecule.data.layers ∪
            tailState.molecule.labels.nonrootLabelSet
              tailState.molecule.data.layers :=
        definition514LabeledDisjointUnion_nonrootLabelSet headMolecule
          tailState.molecule boundsEq labelDisjoint
      _ = realization.componentBlocks head ∪
          ((tail.map realization.componentBlocks).foldr (· ∪ ·) ∅) := by
        rw [definition514Equation561AllocatedComponent_nonrootLabelSet,
          tailState.nonrootLabelSet_eq]
      _ = _ := rfl
  · intro part hpart
    if heq : part = head then
      subst part
      exact RawIncidence.inlAtom headMolecule.data.incidence
        tailState.molecule.data.incidence
    else
      have htail : part ∈ tail := (List.mem_cons.1 hpart).resolve_left heq
      exact (tailState.atomEmbedding part htail).trans
          (RawIncidence.inrAtom headMolecule.data.incidence
            tailState.molecule.data.incidence)
  · intro part hpart
    if heq : part = head then
      subst part
      exact RawIncidence.inlEdge headMolecule.data.incidence
        tailState.molecule.data.incidence
    else
      have htail : part ∈ tail := (List.mem_cons.1 hpart).resolve_left heq
      exact (tailState.edgeEmbedding part htail).trans
          (RawIncidence.inrEdge headMolecule.data.incidence
            tailState.molecule.data.incidence)
  · intro part hpart
    if heq : part = head then
      subst part
      exact RawIncidence.inlPort headMolecule.data.incidence
        tailState.molecule.data.incidence
    else
      have htail : part ∈ tail := (List.mem_cons.1 hpart).resolve_left heq
      exact (tailState.portEmbedding part htail).trans
          (RawIncidence.inrPort headMolecule.data.incidence
            tailState.molecule.data.incidence)
  · intro part hpart
    exact definition514Equation561FiniteAssemblyConsLineEmbedding realization
      head tail tailState assembled assembledData part hpart
  · intro part hpart
    if heq : part = head then
      subst part
      exact RawIncidence.inlLink headMolecule.data.incidence
        tailState.molecule.data.incidence
    else
      have htail : part ∈ tail := (List.mem_cons.1 hpart).resolve_left heq
      exact (tailState.linkEmbedding part htail).trans
          (RawIncidence.inrLink headMolecule.data.incidence
            tailState.molecule.data.incidence)
  · intro part hpart line
    if heq : part = head then
      subst part
      simp only [definition514Equation561FiniteAssemblyConsLineEmbedding]
      exact LabeledMolecule.disjointUnion_label_inl headMolecule
        tailState.molecule boundsEq labelDisjoint line
    else
      have htail : part ∈ tail := (List.mem_cons.1 hpart).resolve_left heq
      simp only [definition514Equation561FiniteAssemblyConsLineEmbedding,
        dite_eq_right heq]
      change assembled.labels
        (RawIncidence.inrLine headMolecule.data.incidence
          tailState.molecule.data.incidence
          (tailState.lineEmbedding part htail line)) = _
      rw [LabeledMolecule.disjointUnion_label_inr]
      exact tailState.lineEmbedding_label part htail line
  · change headMolecule.data.incidence.atomCount +
      tailState.molecule.data.incidence.atomCount = _
    rw [tailState.atomCount_eq]
    rfl
  · change headMolecule.data.incidence.edgeCount +
      tailState.molecule.data.incidence.edgeCount = _
    rw [tailState.edgeCount_eq]
    rfl
  · change headMolecule.data.incidence.portCount +
      tailState.molecule.data.incidence.portCount = _
    rw [tailState.portCount_eq]
    rfl
  · change headMolecule.data.incidence.lineCount +
      tailState.molecule.data.incidence.lineCount = _
    rw [tailState.lineCount_eq]
    rfl
  · change headMolecule.data.incidence.linkCount +
      tailState.molecule.data.incidence.linkCount = _
    rw [tailState.linkCount_eq]
    rfl

/-- Unconditional recursive assembly of any nonempty nodup displayed list. -/
def definition514Equation561FiniteAssemblyStateOfList
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (parts : List (Definition514Equation561Component rhs.classChoice)) →
      parts ≠ [] → parts.Nodup →
      Definition514Equation561FiniteAssemblyState realization parts
  | [], hnonempty, _ => False.elim (hnonempty rfl)
  | [part], _, _ =>
      definition514Equation561FiniteAssemblyState_singleton realization part
  | head :: second :: tail, _, hnodup =>
      definition514Equation561FiniteAssemblyState_cons realization head
        (second :: tail)
        (definition514Equation561FiniteAssemblyStateOfList realization
          (second :: tail) (by simp) (List.nodup_cons.1 hnodup).2)
        (List.nodup_cons.1 hnodup).1

/-! ## The unconditional assembly attached to an arbitrary RHS -/

/-- The displayed component order is nonempty because it contains the
retained slot `none`. -/
theorem definition514Equation561ComponentOrder_nonempty
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    rhs.componentOrder ≠ [] := by
  have hnone : (none : Definition514Equation561Component rhs.classChoice) ∈
      rhs.componentOrder := by
    apply List.mem_toFinset.1
    rw [rhs.componentOrder_toFinset]
    exact Finset.mem_univ none
  intro hempty
  rw [hempty] at hnone
  simp at hnone

/-- The retained slot occurs in the displayed component order. -/
theorem definition514Equation561_none_mem_componentOrder
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    (none : Definition514Equation561Component rhs.classChoice) ∈
      rhs.componentOrder := by
  apply List.mem_toFinset.1
  rw [rhs.componentOrder_toFinset]
  exact Finset.mem_univ none

/-- The displayed order is a permutation of the canonical `Finset.toList`
order.  Equality of the two lists is intentionally not claimed: an arbitrary
independent RHS stores an arbitrary nodup display order. -/
theorem definition514Equation561ComponentOrder_perm_univToList
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    rhs.componentOrder.Perm
      (Finset.univ : Finset
        (Definition514Equation561Component rhs.classChoice)).toList := by
  apply (List.perm_ext_iff_of_nodup rhs.componentOrder_nodup
    (Finset.nodup_toList _)).2
  intro part
  rw [← List.mem_toFinset, rhs.componentOrder_toFinset]
  simp

/-- Iterated disjoint-union state for an arbitrary displayed realization. -/
def definition514Equation561FiniteAssemblyForRealization
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition514Equation561FiniteAssemblyState realization rhs.componentOrder :=
  definition514Equation561FiniteAssemblyStateOfList realization
    rhs.componentOrder (definition514Equation561ComponentOrder_nonempty rhs)
    rhs.componentOrder_nodup

/-- Canonical unconditional iterated assembly obtained from the choice
realization already supplied for every independent RHS. -/
def definition514Equation561FiniteAssembly
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    Definition514Equation561FiniteAssemblyState
      (definition514Equation561IndependentRHSRealizationOf rhs)
      rhs.componentOrder :=
  definition514Equation561FiniteAssemblyForRealization
    (definition514Equation561IndependentRHSRealizationOf rhs)

/-- The actual assembled labeled molecule. -/
def definition514Equation561AssembledMolecule
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    LabeledMolecule :=
  (definition514Equation561FiniteAssemblyForRealization realization).molecule

/-- Exact root-label carrier of the iterated assembly. -/
theorem definition514Equation561AssembledMolecule_rootLabelSet
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (definition514Equation561AssembledMolecule realization).labels.rootLabelSet
        (definition514Equation561AssembledMolecule realization).data.layers = Q := by
  rw [definition514Equation561AssembledMolecule,
    (definition514Equation561FiniteAssemblyForRealization realization
      ).rootLabelSet_eq,
    definition514Equation561ComponentRootBlocks_union_eq]

/-- Exact nonroot-label carrier of the iterated assembly. -/
theorem definition514Equation561AssembledMolecule_nonrootLabelSet
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (definition514Equation561AssembledMolecule realization).labels.nonrootLabelSet
        (definition514Equation561AssembledMolecule realization).data.layers =
      rhs.ambientNonrootLabels := by
  rw [definition514Equation561AssembledMolecule,
    (definition514Equation561FiniteAssemblyForRealization realization
      ).nonrootLabelSet_eq,
    definition514Equation561ComponentNonrootBlocks_union_eq]

/-- Exact complete label carrier of the iterated assembly. -/
theorem definition514Equation561AssembledMolecule_labelSet
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (definition514Equation561AssembledMolecule realization).labels.labelSet =
      Q ∪ rhs.ambientNonrootLabels := by
  rw [definition514Equation561AssembledMolecule,
    (definition514Equation561FiniteAssemblyForRealization realization
      ).labelSet_eq,
    definition514Equation561AllocatedComponentLabelSets_union_eq]

/-- The assembled molecule retains the common literal layer bounds. -/
theorem definition514Equation561AssembledMolecule_bounds
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (definition514Equation561AssembledMolecule realization).data.layers.bounds =
      definition514Equation561SingleLayerBounds ell :=
  (definition514Equation561FiniteAssemblyForRealization realization).bounds_eq

/-- The literal previous-label marking carried into the ambient assembly. -/
def definition514Equation561AssembledPreviousLabels
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Finset ℕ :=
  definition514Equation561AllocatedPreviousLabels realization

/-- The assembled previous-label set is a genuine subset of the final
particle-label carrier. -/
theorem definition514Equation561AssembledPreviousLabels_subset
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    definition514Equation561AssembledPreviousLabels realization ⊆
      (definition514Equation561AssembledMolecule realization).labels.labelSet := by
  intro label hlabel
  have hretained :=
    definition514Equation561AllocatedPreviousLabels_subset realization hlabel
  rw [definition514Equation561AssembledMolecule_labelSet]
  rw [definition514Equation561AllocatedRetainedMolecule_labelSet] at hretained
  rcases Finset.mem_union.1 hretained with hroot | hnonroot
  · exact Finset.mem_union_left _
      (rhs.classChoice.retainedRootLabels_subset hroot)
  · exact Finset.mem_union_right _
      (realization.componentBlocks_subset none hnonroot)

/-- The explicit embedding of one allocated component into the final
iterated union. -/
def definition514Equation561AssembledComponentLineEmbedding
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    (definition514Equation561AllocatedComponent realization part
      ).data.incidence.Line ↪
      (definition514Equation561AssembledMolecule realization
        ).data.incidence.Line :=
  (definition514Equation561FiniteAssemblyForRealization realization
    ).lineEmbedding part (by
      apply List.mem_toFinset.1
      rw [rhs.componentOrder_toFinset]
      exact Finset.mem_univ part)

/-- Explicit atom-carrier embedding of one displayed component into the
iterated union. -/
def definition514Equation561AssembledComponentAtomEmbedding
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    (definition514Equation561AllocatedComponent realization part
      ).data.incidence.Atom ↪
      (definition514Equation561AssembledMolecule realization
        ).data.incidence.Atom :=
  (definition514Equation561FiniteAssemblyForRealization realization
    ).atomEmbedding part (by
      apply List.mem_toFinset.1
      rw [rhs.componentOrder_toFinset]
      exact Finset.mem_univ part)

/-- Explicit edge-carrier embedding of one displayed component into the
iterated union. -/
def definition514Equation561AssembledComponentEdgeEmbedding
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    (definition514Equation561AllocatedComponent realization part
      ).data.incidence.Edge ↪
      (definition514Equation561AssembledMolecule realization
        ).data.incidence.Edge :=
  (definition514Equation561FiniteAssemblyForRealization realization
    ).edgeEmbedding part (by
      apply List.mem_toFinset.1
      rw [rhs.componentOrder_toFinset]
      exact Finset.mem_univ part)

/-- Explicit port-carrier embedding of one displayed component into the
iterated union. -/
def definition514Equation561AssembledComponentPortEmbedding
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    (definition514Equation561AllocatedComponent realization part
      ).data.incidence.Port ↪
      (definition514Equation561AssembledMolecule realization
        ).data.incidence.Port :=
  (definition514Equation561FiniteAssemblyForRealization realization
    ).portEmbedding part (by
      apply List.mem_toFinset.1
      rw [rhs.componentOrder_toFinset]
      exact Finset.mem_univ part)

/-- Explicit initial-link-carrier embedding of one displayed component into
the iterated union. -/
def definition514Equation561AssembledComponentLinkEmbedding
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    (definition514Equation561AllocatedComponent realization part
      ).data.incidence.Link ↪
      (definition514Equation561AssembledMolecule realization
        ).data.incidence.Link :=
  (definition514Equation561FiniteAssemblyForRealization realization
    ).linkEmbedding part (by
      apply List.mem_toFinset.1
      rw [rhs.componentOrder_toFinset]
      exact Finset.mem_univ part)

/-- Every component-line embedding commutes with the actual physical label
assignment. -/
@[simp] theorem definition514Equation561AssembledComponentLineEmbedding_label
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice)
    (line : (definition514Equation561AllocatedComponent realization part
      ).data.incidence.Line) :
    (definition514Equation561AssembledMolecule realization).labels
        (definition514Equation561AssembledComponentLineEmbedding
          realization part line) =
      (definition514Equation561AllocatedComponent realization part).labels
        line := by
  exact (definition514Equation561FiniteAssemblyForRealization realization
    ).lineEmbedding_label part _ line

/-- Exact component-block recovery at the embedded nonroot-line carrier.
This is stronger than a block-cardinality statement. -/
theorem definition514Equation561AssembledComponent_nonrootBlock_iff
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice)
    (label : ℕ) :
    label ∈ realization.componentBlocks part ↔
      ∃ line : (definition514Equation561AllocatedComponent realization part
          ).data.incidence.Line,
        ¬(definition514Equation561AllocatedComponent realization part
          ).data.layers.IsRootLine line ∧
        (definition514Equation561AssembledMolecule realization).labels
            (definition514Equation561AssembledComponentLineEmbedding
              realization part line) = label := by
  rw [← definition514Equation561AllocatedComponent_nonrootLabelSet
    realization part]
  constructor
  · intro hlabel
    obtain ⟨line, hroot, hvalue⟩ :=
      ((definition514Equation561AllocatedComponent realization part
        ).labels.mem_nonrootLabelSet _ label).1 hlabel
    exact ⟨line, hroot, by
      rw [definition514Equation561AssembledComponentLineEmbedding_label]
      exact hvalue⟩
  · rintro ⟨line, hroot, hvalue⟩
    exact ((definition514Equation561AllocatedComponent realization part
      ).labels.mem_nonrootLabelSet _ label).2
      ⟨line, hroot, by
        rw [definition514Equation561AssembledComponentLineEmbedding_label]
          at hvalue
        exact hvalue⟩

/-- Exact component-root-block recovery at the embedded root-line carrier. -/
theorem definition514Equation561AssembledComponent_rootBlock_iff
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice)
    (label : ℕ) :
    label ∈ definition514Equation561ComponentRootBlock rhs.classChoice part ↔
      ∃ line : (definition514Equation561AllocatedComponent realization part
          ).data.incidence.Line,
        (definition514Equation561AllocatedComponent realization part
          ).data.layers.IsRootLine line ∧
        (definition514Equation561AssembledMolecule realization).labels
            (definition514Equation561AssembledComponentLineEmbedding
              realization part line) = label := by
  rw [← definition514Equation561AllocatedComponent_rootLabelSet
    realization part]
  constructor
  · intro hlabel
    obtain ⟨line, hroot, hvalue⟩ :=
      ((definition514Equation561AllocatedComponent realization part
        ).labels.mem_rootLabelSet _ label).1 hlabel
    exact ⟨line, hroot, by
      rw [definition514Equation561AssembledComponentLineEmbedding_label]
      exact hvalue⟩
  · rintro ⟨line, hroot, hvalue⟩
    exact ((definition514Equation561AllocatedComponent realization part
      ).labels.mem_rootLabelSet _ label).2
      ⟨line, hroot, by
        rw [definition514Equation561AssembledComponentLineEmbedding_label]
          at hvalue
        exact hvalue⟩

/-- The retained previous-label marking is transported linewise through the
retained component's explicit embedding into the final assembly. -/
theorem definition514Equation561AssembledPreviousLabels_mem_retainedLine_iff
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (line : realization.retainedRepresentative.marked.molecule.1.data.incidence.Line) :
    (definition514Equation561AssembledMolecule realization).labels
          (definition514Equation561AssembledComponentLineEmbedding realization
            none line) ∈
        definition514Equation561AssembledPreviousLabels realization ↔
      realization.retainedRepresentative.marked.molecule.1.labels line ∈
        realization.retainedPreviousLabels := by
  rw [definition514Equation561AssembledComponentLineEmbedding_label]
  exact definition514Equation561AllocatedPreviousLabels_mem_iff
    realization line

/-- All five raw carrier counts of the final assembly are exact displayed
sums, downstream of the explicit carrier embeddings. -/
theorem definition514Equation561Assembled_rawCounts
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (definition514Equation561AssembledMolecule realization
        ).data.incidence.atomCount =
        (rhs.componentOrder.map (fun part =>
          (definition514Equation561AllocatedComponent realization part
            ).data.incidence.atomCount)).sum ∧
      (definition514Equation561AssembledMolecule realization
        ).data.incidence.edgeCount =
        (rhs.componentOrder.map (fun part =>
          (definition514Equation561AllocatedComponent realization part
            ).data.incidence.edgeCount)).sum ∧
      (definition514Equation561AssembledMolecule realization
        ).data.incidence.portCount =
        (rhs.componentOrder.map (fun part =>
          (definition514Equation561AllocatedComponent realization part
            ).data.incidence.portCount)).sum ∧
      (definition514Equation561AssembledMolecule realization
        ).data.incidence.lineCount =
        (rhs.componentOrder.map (fun part =>
          (definition514Equation561AllocatedComponent realization part
            ).data.incidence.lineCount)).sum ∧
      (definition514Equation561AssembledMolecule realization
        ).data.incidence.linkCount =
        (rhs.componentOrder.map (fun part =>
          (definition514Equation561AllocatedComponent realization part
            ).data.incidence.linkCount)).sum :=
  ⟨(definition514Equation561FiniteAssemblyForRealization realization).atomCount_eq,
    (definition514Equation561FiniteAssemblyForRealization realization).edgeCount_eq,
    (definition514Equation561FiniteAssemblyForRealization realization).portCount_eq,
    (definition514Equation561FiniteAssemblyForRealization realization).lineCount_eq,
    (definition514Equation561FiniteAssemblyForRealization realization).linkCount_eq⟩

/-! ## Normalized paper carrier consequences -/

/-- The assembled nonroot-line number is exactly the independently displayed
total.  This follows from the proved literal nonroot carrier equality. -/
theorem definition514Equation561AssembledMolecule_nonrootLineNumber
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (definition514Equation561AssembledMolecule realization
      ).data.layers.nonrootLineNumber = rhs.totalNonrootCount := by
  have hcard := congrArg Finset.card
    (definition514Equation561AssembledMolecule_nonrootLabelSet realization)
  rw [LineLabeling.card_nonrootLabelSet] at hcard
  have hambient := rhs.ambientNonrootLabels_card
  unfold Definition514Equation561IndependentRHS.totalNonrootCount
  rw [rhs.allocationSizes_eq]
  exact hcard.trans hambient

/-- The assembled root-line number is exactly `|Q|`, downstream of the
literal root carrier equality. -/
theorem definition514Equation561AssembledMolecule_rootLineNumber
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (definition514Equation561AssembledMolecule realization
      ).data.layers.rootLineNumber = Q.card := by
  have hcard := congrArg Finset.card
    (definition514Equation561AssembledMolecule_rootLabelSet realization)
  simpa only [LineLabeling.card_rootLabelSet] using hcard

/-- On the normalized RHS subtype, the assembled nonroot labels are the
paper's exact canonical interval strictly above `Q`. -/
theorem definition514Equation561NormalizedAssembled_nonrootLabelSet
    (rhs : Definition514Equation561NormalizedIndependentRHS parameters ell Q) :
    (definition514Equation561AssembledMolecule
      (definition514Equation561IndependentRHSRealizationOf rhs.1)
      ).labels.nonrootLabelSet
        (definition514Equation561AssembledMolecule
          (definition514Equation561IndependentRHSRealizationOf rhs.1)
          ).data.layers =
      definition514CanonicalNonrootLabelSet Q rhs.1.totalNonrootCount := by
  rw [definition514Equation561AssembledMolecule_nonrootLabelSet]
  exact rhs.2

/-- Under `Q = [1,|Q|]`, a normalized independent RHS assembles onto the
literal full paper label interval `[1, |Q| + n]`. -/
theorem definition514Equation561NormalizedAssembled_fullLabelInterval
    (rhs : Definition514Equation561NormalizedIndependentRHS parameters ell Q)
    (hQ : Q = Finset.Icc 1 Q.card) :
    (definition514Equation561AssembledMolecule
      (definition514Equation561IndependentRHSRealizationOf rhs.1)
      ).labels.labelSet =
      Finset.Icc 1 (Q.card + rhs.1.totalNonrootCount) := by
  rw [definition514Equation561AssembledMolecule_labelSet, rhs.2]
  let n := rhs.1.totalNonrootCount
  have hnonroot :
      definition514CanonicalNonrootLabelSet Q n =
        definition514Equation569CanonicalLabelsAtTotal Q.card n := by
    unfold definition514Equation569CanonicalLabelsAtTotal
    rw [hQ]
    simp
  calc
    Q ∪ definition514CanonicalNonrootLabelSet Q n =
        Finset.Icc 1 Q.card ∪
          definition514CanonicalNonrootLabelSet Q n := by
      exact congrArg
        (fun roots => roots ∪ definition514CanonicalNonrootLabelSet Q n) hQ
    _ = Finset.Icc 1 Q.card ∪
          definition514Equation569CanonicalLabelsAtTotal Q.card n := by
      rw [hnonroot]
    _ = Finset.Icc 1 (Q.card + n) :=
      definition514Equation569CanonicalRoot_union_nonroot Q.card n

/-! ## Exact structural closure boundary -/

/-- The only Definition-5.7 structural obligations not supplied by the
literal carrier assembly itself.  These four predicates are precisely the
component/cluster gluing boundary: positivity, the single-layer bounds, and
the literal root carrier are proved unconditionally below. -/
structure Definition514Equation561FiniteAssemblyStructuralClosure
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) : Prop where
  everyComponentContainsRoot :
    ∀ component : Definition57ExactComponent
        (definition514Equation561AssembledMolecule realization),
      Definition57ExactComponentContainsRoot
        (definition514Equation561AssembledMolecule realization) component
  everyClusterWithinBounds :
    Definition57ExactEveryClusterWithinBounds parameters
      (definition514Equation561AssembledMolecule realization)
  clusterGraphIsForest :
    Definition57ExactClusterGraphIsForest
      (definition514Equation561AssembledMolecule realization)
  componentClusterCap :
    ∀ component : Definition57ExactComponent
        (definition514Equation561AssembledMolecule realization),
      definition57ExactComponentClusterNumber
          (definition514Equation561AssembledMolecule realization) component <
        parameters.Lambda

/-- Positivity of the common layer is already forced by the retained exact
representative and is not part of the gluing boundary. -/
theorem definition514Equation561Assembled_layer_positive
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    1 ≤ ell :=
  realization.retainedRepresentative.marked.molecule.2.1.1

/-- The actual iterated disjoint union is supported only at layer `ell`. -/
theorem definition514Equation561Assembled_singleLayer
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition57IsSingleLayerAt ell
      (definition514Equation561AssembledMolecule realization) := by
  unfold Definition57IsSingleLayerAt
  rw [definition514Equation561AssembledMolecule_bounds]
  exact ⟨rfl, rfl⟩

/-- The four-field structural closure certificate completes the assembled
molecule to an exact Definition-5.7 representative. -/
theorem definition514Equation561Assembled_exact_of_structuralClosure
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (closure :
      Definition514Equation561FiniteAssemblyStructuralClosure realization) :
    Definition57ExactIsFRepresentativeAtRoot parameters ell Q
      (definition514Equation561AssembledMolecule realization) :=
  ⟨⟨definition514Equation561Assembled_layer_positive realization,
    definition514Equation561Assembled_singleLayer realization,
    definition514Equation561AssembledMolecule_rootLabelSet realization,
    closure.everyComponentContainsRoot,
    closure.everyClusterWithinBounds,
    closure.clusterGraphIsForest⟩,
    closure.componentClusterCap⟩

/-- Exact arbitrary-root representative produced once the structural gluing
boundary is discharged. -/
def definition514Equation561AssembledExactFAtRoot
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (closure :
      Definition514Equation561FiniteAssemblyStructuralClosure realization) :
    Definition57ExactFAtRoot parameters ell Q :=
  ⟨definition514Equation561AssembledMolecule realization,
    definition514Equation561Assembled_exact_of_structuralClosure
      realization closure⟩

/-- Marked exact representative produced from the assembly.  Previous-label
subset is already unconditional; only exact structural closure is assumed. -/
def definition514Equation561AssembledMarkedExactFAtRoot
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (closure :
      Definition514Equation561FiniteAssemblyStructuralClosure realization) :
    Definition514MarkedExactFAtRoot parameters ell Q where
  molecule := definition514Equation561AssembledExactFAtRoot realization closure
  previousLabels := definition514Equation561AssembledPreviousLabels realization
  previousLabels_subset :=
    definition514Equation561AssembledPreviousLabels_subset realization

/-! ## Canonical decoder boundary -/

/-- Remaining canonical-decoder identifications after exact structural
closure.  The iterated union and all its literal carriers have already been
constructed; these fields state only that the canonical Definition-5.14
restriction decoder recognizes the constructed summands. -/
structure Definition514Equation561FiniteAssemblyDecoderClosure
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (structural :
      Definition514Equation561FiniteAssemblyStructuralClosure realization) where
  retainedIso : Definition514AnyRootMarkedExactFIso
    (canonicalRetainedAnyRootMarkedExactF
      (definition514Equation561AssembledMarkedExactFAtRoot
        realization structural))
    realization.retainedRepresentative
  discardedRootEquiv :
    Definition514SingleRoot
        (definition514Equation561AssembledMarkedExactFAtRoot
          realization structural).molecule
        (definition514Equation561AssembledMarkedExactFAtRoot
          realization structural).previousLabels ≃
      Definition514Equation561DiscardedRoot rhs.classChoice
  discardedRootEquiv_label : ∀ root,
    (discardedRootEquiv root).1 =
      (definition514Equation561AssembledMarkedExactFAtRoot
        realization structural).molecule.1.labels root.1
  singleIso : ∀ root,
    LabeledMoleculeIso
      (definition514NormalizedSingleComponent
        (definition514Equation561AssembledMarkedExactFAtRoot
          realization structural).molecule
        (definition514Equation561AssembledMarkedExactFAtRoot
          realization structural).previousLabels root)
      (realization.singleRepresentatives (discardedRootEquiv root)).1
  componentBlock_eq : ∀ part,
    definition514ActualComponentNonrootLabelSet
        (definition514Equation561AssembledMarkedExactFAtRoot
          realization structural).molecule
        (definition514Equation561AssembledMarkedExactFAtRoot
          realization structural).previousLabels part =
      realization.componentBlocks
        ((Equiv.optionCongr discardedRootEquiv) part)
  componentOrder_eq : rhs.componentOrder =
    (Finset.univ : Finset (Option
      (Definition514SingleRoot
        (definition514Equation561AssembledMarkedExactFAtRoot
          realization structural).molecule
        (definition514Equation561AssembledMarkedExactFAtRoot
          realization structural).previousLabels))).toList.map
      (Equiv.optionCongr discardedRootEquiv)

/-- The structural and decoder closure packages assemble the existing exact
component-reconstruction interface.  This is a conditional bridge, not a
claim that (5.61) has already been proved. -/
def definition514Equation561ExactFComponentReconstruction_of_finiteAssembly
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (structural :
      Definition514Equation561FiniteAssemblyStructuralClosure realization)
    (decoder : Definition514Equation561FiniteAssemblyDecoderClosure
      realization structural) :
    Definition514Equation561ExactFComponentReconstruction realization where
  ambient := definition514Equation561AssembledMarkedExactFAtRoot
    realization structural
  retainedIso := decoder.retainedIso
  discardedRootEquiv := decoder.discardedRootEquiv
  discardedRootEquiv_label := decoder.discardedRootEquiv_label
  singleIso := decoder.singleIso
  ambientNonrootLabels_eq :=
    definition514Equation561AssembledMolecule_nonrootLabelSet realization
  componentBlock_eq := decoder.componentBlock_eq
  componentOrder_eq := decoder.componentOrder_eq

end

end Boltzmann.HardSphere
