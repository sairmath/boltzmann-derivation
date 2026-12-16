module

public import Boltzmann.HardSphere.Definition514OrderPreservingIndependentRHSRealization
public import Boltzmann.HardSphere.Definition514IndependentClassChoiceRealization
public import Boltzmann.HardSphere.Definition514FiniteComponentAssembly
public import Boltzmann.HardSphere.PenroseOperatorBridge

/-!
# Literal label order in a canonical independent allocation

Definition 5.7(2c), printed p. 41, equation (5.15), fixes root labels and
preserves label order inside each component. Proposition 5.16, printed
pp. 53--54, (5.64)--(5.69), allocates the nonroot labels after the roots.
For the actual canonical RHS and its increasing normalized realization,
the allocated nonroot labels lie above every ambient root. The source
normalized nonroot labels likewise lie above their own component roots.

These derived bounds handle the mixed root/nonroot comparisons. Together
with the actual increasing block maps they give preservation and reflection
of every strict line-label comparison, for both retained and single
components, including the empty cases. No order or normalization hypothesis
is added to the input realization.

Only the retained construction is packaged as the existing equation-(5.15)
nonroot relabeling. A single component changes its root label from `1` to
the displayed discarded root, so its comparison theorem does not assert
fixed-root relabeling or the separate root-renaming operator covariance
mentioned after (5.69).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

private theorem normalized_root_lt_nonroot
    {roots : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell roots)
    (normalized : Definition514QNormalizedLabelSet marked)
    (root nonroot : marked.molecule.1.data.incidence.Line)
    (isRoot : marked.molecule.1.data.layers.IsRootLine root)
    (notRoot : ¬ marked.molecule.1.data.layers.IsRootLine nonroot) :
    marked.molecule.1.labels root < marked.molecule.1.labels nonroot := by
  have rootMember : marked.molecule.1.labels root ∈ roots := by
    exact (congrArg (fun labels : Finset ℕ => marked.molecule.1.labels root ∈ labels)
      (definition57ExactFAtRoot_rootLabelSet_eq marked.molecule)).mp
        ((marked.molecule.1.labels.mem_rootLabelSet _ _).mpr ⟨root, isRoot, rfl⟩)
  have nonrootMember := (marked.molecule.1.labels.mem_nonrootLabelSet _ _).mpr
    ⟨nonroot, notRoot, rfl⟩
  have notRootLabel : marked.molecule.1.labels nonroot ∉ roots := by
    intro member
    have rootMember' :=
      (congrArg (fun labels : Finset ℕ => marked.molecule.1.labels nonroot ∈ labels)
        (definition57ExactFAtRoot_rootLabelSet_eq marked.molecule)).mpr member
    exact (Finset.disjoint_left.mp
      (marked.molecule.1.labels.disjoint_rootLabelSet_nonrootLabelSet _))
        rootMember' nonrootMember
  have labelMember := (marked.molecule.1.labels.mem_labelSet _).mpr
    ⟨nonroot, rfl⟩
  rw [normalized] at labelMember
  have intervalMember := (Finset.mem_union.mp labelMember).resolve_left notRootLabel
  have lower := (Finset.mem_Icc.mp intervalMember).1
  have upper := Finset.le_sup (f := id) rootMember
  change marked.molecule.1.labels root ≤ roots.sup id at upper
  omega

private theorem canonical_root_lt_block
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (realization : Definition514Equation561IndependentRHSRealization
      (definition514Equation561IndependentRHSOfClassChoice choice))
    (part : Definition514Equation561Component choice)
    (root label : ℕ) (rootMember : root ∈ Q)
    (blockMember : label ∈ realization.componentBlocks part) :
    root < label := by
  have ambientMember := realization.componentBlocks_subset part blockMember
  change label ∈ definition514CanonicalNonrootLabelSet Q _ at ambientMember
  have lower := (Finset.mem_Icc.mp ambientMember).1
  have upper := Finset.le_sup (f := id) rootMember
  change root ≤ Q.sup id at upper
  omega

/-- Every retained line-label comparison is preserved and reflected by the
actual canonical allocation, not merely comparisons between nonroot lines. -/
theorem definition514Equation561CanonicalRetainedAllocatedLabel_lt_iff
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (realization : Definition514Equation561IndependentRHSRealization
      (definition514Equation561IndependentRHSOfClassChoice choice)) :
    let ordered := definition514Equation561OrderPreservingIndependentRHSRealization
      realization
    ∀ first second : ordered.retainedRepresentative.marked.molecule.1.data.incidence.Line,
      (definition514Equation561AllocatedRetainedMolecule ordered).labels first <
          (definition514Equation561AllocatedRetainedMolecule ordered).labels second ↔
        ordered.retainedRepresentative.marked.molecule.1.labels first <
          ordered.retainedRepresentative.marked.molecule.1.labels second := by
  let ordered := definition514Equation561OrderPreservingIndependentRHSRealization
    realization
  dsimp only
  intro first second
  change definition514Equation561RetainedAllocatedLabel ordered first <
      definition514Equation561RetainedAllocatedLabel ordered second ↔ _
  have sourceMixed := normalized_root_lt_nonroot
    ordered.retainedRepresentative.marked
    (definition514Equation561OrderPreservingIndependentRHSRealization_isNormalized
      realization none)
  have targetMixed : ∀ root nonroot,
      ordered.retainedRepresentative.marked.molecule.1.data.layers.IsRootLine root →
      ¬ ordered.retainedRepresentative.marked.molecule.1.data.layers.IsRootLine nonroot →
      definition514Equation561RetainedAllocatedLabel ordered root <
        definition514Equation561RetainedAllocatedLabel ordered nonroot := by
    intro root nonroot isRoot notRoot
    rw [definition514Equation561RetainedAllocatedLabel_root ordered root isRoot,
      definition514Equation561RetainedAllocatedLabel_nonroot ordered nonroot notRoot]
    apply canonical_root_lt_block choice ordered none
      (ordered.retainedRepresentative.marked.molecule.1.labels root) _
      ?_ (ordered.retainedNonrootLabelEquiv _).2
    apply choice.retainedRootLabels_subset
    have rootsEq : ordered.retainedRepresentative.rootLabels =
        choice.retainedRootLabels := ordered.retainedRootLabels_eq
    exact (congrArg (fun labels : Finset ℕ =>
      ordered.retainedRepresentative.marked.molecule.1.labels root ∈ labels)
      ((definition57ExactFAtRoot_rootLabelSet_eq
        ordered.retainedRepresentative.marked.molecule).trans rootsEq)).mp
        ((ordered.retainedRepresentative.marked.molecule.1.labels.mem_rootLabelSet
          _ _).mpr ⟨root, isRoot, rfl⟩)
  by_cases firstRoot :
      ordered.retainedRepresentative.marked.molecule.1.data.layers.IsRootLine first
  · by_cases secondRoot :
        ordered.retainedRepresentative.marked.molecule.1.data.layers.IsRootLine second
    · rw [definition514Equation561RetainedAllocatedLabel_root ordered first firstRoot,
        definition514Equation561RetainedAllocatedLabel_root ordered second secondRoot]
    · exact ⟨fun _ => sourceMixed first second firstRoot secondRoot,
        fun _ => targetMixed first second firstRoot secondRoot⟩
  · by_cases secondRoot :
        ordered.retainedRepresentative.marked.molecule.1.data.layers.IsRootLine second
    · exact iff_of_false
        (not_lt_of_gt (targetMixed second first secondRoot firstRoot))
        (not_lt_of_gt (sourceMixed second first secondRoot firstRoot))
    · rw [definition514Equation561RetainedAllocatedLabel_nonroot ordered first firstRoot,
        definition514Equation561RetainedAllocatedLabel_nonroot ordered second secondRoot]
      exact (definition514Equation561OrderPreservingIndependentRHSRealization_retainedNonrootLabelEquiv_strictMono
        realization).lt_iff_lt

/-- Every single-component comparison is preserved and reflected, although
the actual root changes from `1` to its displayed discarded label. -/
theorem definition514Equation561CanonicalSingleAllocatedLabel_lt_iff
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (realization : Definition514Equation561IndependentRHSRealization
      (definition514Equation561IndependentRHSOfClassChoice choice))
    (root : Definition514Equation561DiscardedRoot choice) :
    let ordered := definition514Equation561OrderPreservingIndependentRHSRealization
      realization
    ∀ first second : (ordered.singleRepresentatives root).1.data.incidence.Line,
      (definition514Equation561AllocatedSingleMolecule ordered root).labels first <
          (definition514Equation561AllocatedSingleMolecule ordered root).labels second ↔
        (ordered.singleRepresentatives root).1.labels first <
          (ordered.singleRepresentatives root).1.labels second := by
  let ordered := definition514Equation561OrderPreservingIndependentRHSRealization
    realization
  dsimp only
  intro first second
  change definition514Equation561SingleAllocatedLabel ordered root first <
      definition514Equation561SingleAllocatedLabel ordered root second ↔ _
  have sourceMixed := normalized_root_lt_nonroot
    (definition514Equation561RealizedMarkedComponent ordered (some root))
    (definition514Equation561OrderPreservingIndependentRHSRealization_isNormalized
      realization (some root))
  have targetMixed : ∀ first second,
      (ordered.singleRepresentatives root).1.data.layers.IsRootLine first →
      ¬ (ordered.singleRepresentatives root).1.data.layers.IsRootLine second →
      definition514Equation561SingleAllocatedLabel ordered root first <
        definition514Equation561SingleAllocatedLabel ordered root second := by
    intro first second firstRoot secondRoot
    rw [definition514Equation561SingleAllocatedLabel_root ordered root first firstRoot,
      definition514Equation561SingleAllocatedLabel_nonroot ordered root second secondRoot]
    exact canonical_root_lt_block choice ordered (some root) root.1 _
      (Finset.mem_sdiff.mp root.2).1
      (ordered.singleNonrootLabelEquiv root _).2
  by_cases firstRoot : (ordered.singleRepresentatives root).1.data.layers.IsRootLine first
  · by_cases secondRoot : (ordered.singleRepresentatives root).1.data.layers.IsRootLine second
    · rw [definition514Equation561SingleAllocatedLabel_root ordered root first firstRoot,
        definition514Equation561SingleAllocatedLabel_root ordered root second secondRoot,
        definition514Equation561SingleRepresentative_rootLabel_eq_one
          ordered root first firstRoot,
        definition514Equation561SingleRepresentative_rootLabel_eq_one
          ordered root second secondRoot]
      simp only [lt_self_iff_false]
    · exact ⟨fun _ => sourceMixed first second firstRoot secondRoot,
        fun _ => targetMixed first second firstRoot secondRoot⟩
  · by_cases secondRoot : (ordered.singleRepresentatives root).1.data.layers.IsRootLine second
    · exact iff_of_false
        (not_lt_of_gt (targetMixed second first secondRoot firstRoot))
        (not_lt_of_gt (sourceMixed second first secondRoot firstRoot))
    · rw [definition514Equation561SingleAllocatedLabel_nonroot ordered root first firstRoot,
        definition514Equation561SingleAllocatedLabel_nonroot ordered root second secondRoot]
      exact (definition514Equation561OrderPreservingIndependentRHSRealization_singleNonrootLabelEquiv_strictMono
        realization root).lt_iff_lt

/-- The retained allocation is a genuine fixed-root equation-(5.15)
relabeling. Its data isomorphism is the identity on the complete molecule. -/
def definition514Equation561CanonicalRetainedOrderPreservingRelabeling
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (realization : Definition514Equation561IndependentRHSRealization
      (definition514Equation561IndependentRHSOfClassChoice choice)) :
    let ordered := definition514Equation561OrderPreservingIndependentRHSRealization
      realization
    Definition57OrderPreservingNonrootRelabeling
      ordered.retainedRepresentative.marked.molecule.1
      (definition514Equation561AllocatedRetainedMolecule ordered) := by
  let ordered := definition514Equation561OrderPreservingIndependentRHSRealization
    realization
  refine {
    dataIso := MoleculeDataIso.refl
      ordered.retainedRepresentative.marked.molecule.1.data
    rootLabel_map := ?_
    order_within_component := ?_ }
  · intro line isRoot
    change definition514Equation561RetainedAllocatedLabel ordered line = _
    exact definition514Equation561RetainedAllocatedLabel_root ordered line isRoot
  · intro first second _sameComponent less
    change (definition514Equation561AllocatedRetainedMolecule ordered).labels second <
      (definition514Equation561AllocatedRetainedMolecule ordered).labels first
    exact (definition514Equation561CanonicalRetainedAllocatedLabel_lt_iff
      choice realization second first).mpr less

end

end Boltzmann.HardSphere
