module

public import Boltzmann.HardSphere.Definition514MarkedNormalizedOrbitAverage
public import Boltzmann.HardSphere.Definition514CanonicalResidualRootDescent
public import Boltzmann.HardSphere.Definition514AmbientComponentConfigurationSupports
public import Boltzmann.HardSphere.Definition514ComponentProductMeasure
public import Boltzmann.HardSphere.Definition514SingleComponentExactT
public import Boltzmann.HardSphere.Definition514AssociatedEpsilonIntegralFactorization
public import Boltzmann.HardSphere.Proposition516Equations567To569ClassAverageFactorization
public import Boltzmann.HardSphere.ExactDefinition57AtRootClasses

/-!
# Marked component representation boundary for equation (5.61)

The canonical Definition-5.14 decomposition gives a bijection on raw lines,
but equation (5.61) needs substantially more: a literal marked residual,
one normalized Definition-5.11 `T` class per discarded root, and an actual
ordered allocation of all ambient nonroot labels.  This file constructs those
objects for every ambient marked exact-F representative.

The first result below is a genuine reversible carrier map on physical
nonroot labels.  Its value theorem proves that the component label is the
same ambient label, rather than replacing this bijection by a cardinality
identity.  The ensuing allocation is derived from the resulting disjoint and
exhaustive component blocks.

The construction is a forward decomposition of an ambient representative.
It does not claim a converse assembly from independently supplied quotient
classes: the available disjoint-union development does not yet construct an
exact Definition-5.7 representative from an arbitrary finite family while
also proving all cluster-forest, O-deletion, and Definition-5.14 canonicality
laws.  Consequently no quotient-level bijection or equation-(5.61) sum
reindexing is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Classical

noncomputable section

private def c614OptionSigmaEquivSum {I : Type*} (X : Option I → Type*) :
    (Σ part, X part) ≃ X none ⊕ (Σ root, X (some root)) where
  toFun
    | ⟨none, value⟩ => Sum.inl value
    | ⟨some root, value⟩ => Sum.inr ⟨root, value⟩
  invFun
    | Sum.inl value => ⟨none, value⟩
    | Sum.inr ⟨root, value⟩ => ⟨some root, value⟩
  left_inv := by rintro ⟨(_ | _), _⟩ <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩) <;> rfl

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- The ambient nonroot physical-label carrier is exactly the sigma of the
actual residual and inherited-label single-component nonroot-label carriers.
The map is assembled from the labeling equivalences and the canonical
nonroot-line decoder, so both directions retain the actual line preimages. -/
def definition514AmbientNonrootLabelEquivComponentLabels
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    {label : ℕ // label ∈ M.1.labels.nonrootLabelSet M.1.data.layers} ≃
      (Σ part : Option (Definition514SingleRoot M Hprev),
        {label : ℕ // label ∈
          (definition514ComponentPart M Hprev part).labels.nonrootLabelSet
            (definition514ComponentPart M Hprev part).data.layers}) :=
  (nonrootLineEquivNonrootLabelSet M.1).symm |>.trans
    (definition514NonrootLineEquivResidualAndSingleComponents M Hprev) |>.trans
    (c614OptionSigmaEquivSum (fun part : Option (Definition514SingleRoot M Hprev) =>
      NonrootLine (definition514ComponentPart M Hprev part).data.layers)).symm |>.trans
    (Equiv.sigmaCongrRight fun part =>
      nonrootLineEquivNonrootLabelSet (definition514ComponentPart M Hprev part))

/-- The reversible nonroot-label decomposition preserves the literal natural
number label. -/
@[simp]
theorem definition514AmbientNonrootLabelEquivComponentLabels_apply_val
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (label : {label : ℕ //
      label ∈ M.1.labels.nonrootLabelSet M.1.data.layers}) :
    (definition514AmbientNonrootLabelEquivComponentLabels M Hprev label).2.1 =
      label.1 := by
  let sourceLine := (nonrootLineEquivNonrootLabelSet M.1).symm label
  let part := definition514NonrootLineEquivResidualAndSingleComponents
    M Hprev sourceLine
  have hsourceLabel : M.1.labels sourceLine.1 = label.1 := by
    have h := nonrootLineEquivNonrootLabelSet_apply_val M.1 sourceLine
    rw [(nonrootLineEquivNonrootLabelSet M.1).apply_symm_apply label] at h
    exact h.symm
  cases hpart : part with
  | inl residualLine =>
      have hdecode := congrArg Subtype.val
        ((definition514NonrootLineEquivResidualAndSingleComponents M Hprev).symm_apply_apply
          sourceLine)
      change
        ((definition514NonrootLineEquivResidualAndSingleComponents
          M Hprev).symm part).1 = sourceLine.1 at hdecode
      rw [hpart] at hdecode
      rw [definition514NonrootLineEquivResidualAndSingleComponents_symm_val]
        at hdecode
      simp only [definition514AmbientNonrootLabelEquivComponentLabels,
        Equiv.trans_apply]
      change
        ((Equiv.sigmaCongrRight fun part =>
          nonrootLineEquivNonrootLabelSet
            (definition514ComponentPart M Hprev part))
          ((c614OptionSigmaEquivSum fun part :
            Option (Definition514SingleRoot M Hprev) =>
              NonrootLine
                (definition514ComponentPart M Hprev part).data.layers).symm
            part)).2.1 = label.1
      rw [hpart]
      change
        (nonrootLineEquivNonrootLabelSet
          (definition514ComponentPart M Hprev none) residualLine).1 = label.1
      rw [nonrootLineEquivNonrootLabelSet_apply_val]
      change
        (definition514ComponentPart M Hprev none).labels residualLine.1 = label.1
      rw [← definition514ComponentLineEmbedding_label M Hprev none residualLine.1]
      exact congrArg M.1.labels hdecode |>.trans hsourceLabel
  | inr singleLine =>
      rcases singleLine with ⟨root, line⟩
      have hdecode := congrArg Subtype.val
        ((definition514NonrootLineEquivResidualAndSingleComponents M Hprev).symm_apply_apply
          sourceLine)
      change
        ((definition514NonrootLineEquivResidualAndSingleComponents
          M Hprev).symm part).1 = sourceLine.1 at hdecode
      rw [hpart] at hdecode
      rw [definition514NonrootLineEquivResidualAndSingleComponents_symm_val]
        at hdecode
      simp only [definition514AmbientNonrootLabelEquivComponentLabels,
        Equiv.trans_apply]
      change
        ((Equiv.sigmaCongrRight fun part =>
          nonrootLineEquivNonrootLabelSet
            (definition514ComponentPart M Hprev part))
          ((c614OptionSigmaEquivSum fun part :
            Option (Definition514SingleRoot M Hprev) =>
              NonrootLine
                (definition514ComponentPart M Hprev part).data.layers).symm
            part)).2.1 = label.1
      rw [hpart]
      change
        (nonrootLineEquivNonrootLabelSet
          (definition514ComponentPart M Hprev (some root)) line).1 = label.1
      rw [nonrootLineEquivNonrootLabelSet_apply_val]
      change
        (definition514ComponentPart M Hprev (some root)).labels line.1 = label.1
      rw [← definition514ComponentLineEmbedding_label M Hprev (some root) line.1]
      exact congrArg M.1.labels hdecode |>.trans hsourceLabel

/-- The inverse of the reversible nonroot-label decomposition also preserves
the literal natural-number label. -/
@[simp]
theorem definition514AmbientNonrootLabelEquivComponentLabels_symm_apply_val
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      {label : ℕ // label ∈
        (definition514ComponentPart M Hprev part).labels.nonrootLabelSet
          (definition514ComponentPart M Hprev part).data.layers}) :
    ((definition514AmbientNonrootLabelEquivComponentLabels M Hprev).symm
        entry).1 = entry.2.1 := by
  have h := definition514AmbientNonrootLabelEquivComponentLabels_apply_val
    M Hprev
      ((definition514AmbientNonrootLabelEquivComponentLabels M Hprev).symm entry)
  rw [(definition514AmbientNonrootLabelEquivComponentLabels M Hprev).apply_symm_apply]
    at h
  exact h.symm

/-- The literal ambient nonroot-label block belonging to one actual
Definition-5.14 component.  Single components are deliberately left with
their inherited labels here; their separate exact-`T` representatives are
normalized only after this allocation has been recorded. -/
def definition514ActualComponentNonrootLabelSet
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot M Hprev)) : Finset ℕ :=
  (definition514ComponentPart M Hprev part).labels.nonrootLabelSet
    (definition514ComponentPart M Hprev part).data.layers

/-- Every actual component nonroot block lies in the ambient nonroot label
set.  This is obtained through the inverse carrier equivalence. -/
theorem definition514ActualComponentNonrootLabelSet_subset
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot M Hprev)) :
    definition514ActualComponentNonrootLabelSet M Hprev part ⊆
      M.1.labels.nonrootLabelSet M.1.data.layers := by
  intro label hlabel
  let entry : Σ part : Option (Definition514SingleRoot M Hprev),
      {label : ℕ // label ∈
        definition514ActualComponentNonrootLabelSet M Hprev part} :=
    ⟨part, ⟨label, hlabel⟩⟩
  let source :=
    (definition514AmbientNonrootLabelEquivComponentLabels M Hprev).symm entry
  have hvalue : source.1 = label := by
    exact definition514AmbientNonrootLabelEquivComponentLabels_symm_apply_val
      M Hprev entry
  rw [← hvalue]
  exact source.2

/-- Distinct actual component slots have disjoint physical nonroot-label
blocks.  The proof uses injectivity of the inverse carrier equivalence, not
only disjointness of cardinalities. -/
theorem definition514ActualComponentNonrootLabelSet_disjoint
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {first second : Option (Definition514SingleRoot M Hprev)}
    (hne : first ≠ second) :
    Disjoint (definition514ActualComponentNonrootLabelSet M Hprev first)
      (definition514ActualComponentNonrootLabelSet M Hprev second) := by
  apply Finset.disjoint_left.mpr
  intro label hfirst hsecond
  let firstEntry : Σ part : Option (Definition514SingleRoot M Hprev),
      {label : ℕ // label ∈
        definition514ActualComponentNonrootLabelSet M Hprev part} :=
    ⟨first, ⟨label, hfirst⟩⟩
  let secondEntry : Σ part : Option (Definition514SingleRoot M Hprev),
      {label : ℕ // label ∈
        definition514ActualComponentNonrootLabelSet M Hprev part} :=
    ⟨second, ⟨label, hsecond⟩⟩
  have hsource :
      (definition514AmbientNonrootLabelEquivComponentLabels M Hprev).symm
          firstEntry =
        (definition514AmbientNonrootLabelEquivComponentLabels M Hprev).symm
          secondEntry := by
    apply Subtype.ext
    rw [definition514AmbientNonrootLabelEquivComponentLabels_symm_apply_val,
      definition514AmbientNonrootLabelEquivComponentLabels_symm_apply_val]
  have hentry : firstEntry = secondEntry :=
    (definition514AmbientNonrootLabelEquivComponentLabels M Hprev).symm.injective
      hsource
  exact hne (congrArg Sigma.fst hentry)

/-- Every ambient nonroot physical label occurs in one actual component
block. -/
theorem definition514ActualComponentNonrootLabelSet_cover
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {label : ℕ} (hlabel : label ∈
      M.1.labels.nonrootLabelSet M.1.data.layers) :
    ∃ part : Option (Definition514SingleRoot M Hprev),
      label ∈ definition514ActualComponentNonrootLabelSet M Hprev part := by
  let source : {label : ℕ //
      label ∈ M.1.labels.nonrootLabelSet M.1.data.layers} := ⟨label, hlabel⟩
  let entry := definition514AmbientNonrootLabelEquivComponentLabels
    M Hprev source
  refine ⟨entry.1, ?_⟩
  have hvalue : entry.2.1 = label :=
    definition514AmbientNonrootLabelEquivComponentLabels_apply_val
      M Hprev source
  rw [← hvalue]
  exact entry.2.2

/-- The finite union of the actual component nonroot blocks is exactly the
ambient nonroot-label set. -/
theorem definition514ActualComponentNonrootLabelSet_biUnion_eq
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    (Finset.univ : Finset (Option (Definition514SingleRoot M Hprev))).biUnion
        (definition514ActualComponentNonrootLabelSet M Hprev) =
      M.1.labels.nonrootLabelSet M.1.data.layers := by
  ext label
  constructor
  · intro hlabel
    obtain ⟨part, _, hpart⟩ := Finset.mem_biUnion.mp hlabel
    exact definition514ActualComponentNonrootLabelSet_subset M Hprev part hpart
  · intro hlabel
    obtain ⟨part, hpart⟩ :=
      definition514ActualComponentNonrootLabelSet_cover M Hprev hlabel
    exact Finset.mem_biUnion.mpr ⟨part, Finset.mem_univ part, hpart⟩

private theorem c614_list_map_pairwise_disjoint
    {Index Label : Type*} [DecidableEq Index] [DecidableEq Label]
    (blocks : Index → Finset Label) (indices : List Index)
    (hnodup : indices.Nodup)
    (hdisjoint : ∀ {first second}, first ≠ second →
      Disjoint (blocks first) (blocks second)) :
    (indices.map blocks).Pairwise Disjoint := by
  induction indices with
  | nil => simp
  | cons first rest ih =>
      have hdata := List.nodup_cons.mp hnodup
      rw [List.map_cons, List.pairwise_cons]
      constructor
      · intro block hblock
        obtain ⟨second, hsecond, rfl⟩ := List.mem_map.mp hblock
        exact hdisjoint fun heq => hdata.1 (heq ▸ hsecond)
      · exact ih hdata.2

private theorem c614_mem_foldr_union_iff
    {Label : Type*} [DecidableEq Label]
    (label : Label) (blocks : List (Finset Label)) :
    label ∈ blocks.foldr (· ∪ ·) ∅ ↔
      ∃ block ∈ blocks, label ∈ block := by
  induction blocks with
  | nil => simp
  | cons block blocks ih =>
      simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
      constructor
      · intro h
        rcases h with h | ⟨other, hother, hlabel⟩
        · exact ⟨block, Or.inl rfl, h⟩
        · exact ⟨other, Or.inr hother, hlabel⟩
      · rintro ⟨other, rfl | hother, hlabel⟩
        · exact Or.inl hlabel
        · exact Or.inr ⟨other, hother, hlabel⟩

/-- In the concrete finite order selected by `Finset.toList`, the actual
component blocks remain pairwise disjoint. No paper-level order is inferred
from this implementation choice. -/
theorem definition514ActualComponentNonrootBlocks_pairwise_disjoint
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    ((Finset.univ : Finset (Option (Definition514SingleRoot M Hprev))).toList.map
      (definition514ActualComponentNonrootLabelSet M Hprev)).Pairwise
        Disjoint := by
  apply c614_list_map_pairwise_disjoint
  · exact Finset.nodup_toList _
  · intro first second hne
    exact definition514ActualComponentNonrootLabelSet_disjoint
      M Hprev hne

/-- In that same concrete order, folding the block union exhausts exactly
the ambient nonroot-label set. -/
theorem definition514ActualComponentNonrootBlocks_union_eq
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    ((Finset.univ : Finset (Option (Definition514SingleRoot M Hprev))).toList.map
      (definition514ActualComponentNonrootLabelSet M Hprev)).foldr
        (· ∪ ·) ∅ =
      M.1.labels.nonrootLabelSet M.1.data.layers := by
  rw [← definition514ActualComponentNonrootLabelSet_biUnion_eq M Hprev]
  ext label
  rw [c614_mem_foldr_union_iff]
  constructor
  · rintro ⟨block, hblock, hlabel⟩
    obtain ⟨part, hpart, rfl⟩ := List.mem_map.mp hblock
    exact Finset.mem_biUnion.mpr
      ⟨part, Finset.mem_univ part, hlabel⟩
  · intro hlabel
    obtain ⟨part, _, hpart⟩ := Finset.mem_biUnion.mp hlabel
    exact ⟨definition514ActualComponentNonrootLabelSet M Hprev part,
      List.mem_map.mpr ⟨part, Finset.mem_toList.mpr (Finset.mem_univ part), rfl⟩,
      hpart⟩

private theorem c614_orderedLabelAllocation_exists_of_blocks
    {Label : Type*} [DecidableEq Label]
    (labels : Finset Label) (blocks : List (Finset Label))
    (hpairwise : blocks.Pairwise Disjoint)
    (hexhaustive : blocks.foldr (· ∪ ·) ∅ = labels) :
    ∃ allocation : Proposition516OrderedLabelAllocation labels
        (blocks.map Finset.card),
      allocation.blocks = blocks := by
  induction blocks generalizing labels with
  | nil =>
      have hlabels : labels = ∅ := by simpa using hexhaustive.symm
      subst labels
      exact ⟨ULift.up (PLift.up rfl), rfl⟩
  | cons block blocks ih =>
      have hdata := List.pairwise_cons.mp hpairwise
      let remainingUnion := blocks.foldr (· ∪ ·) ∅
      have hheadTail : Disjoint block remainingUnion := by
        apply Finset.disjoint_left.mpr
        intro label hblock hremaining
        obtain ⟨other, hother, hlabel⟩ :=
          (c614_mem_foldr_union_iff label blocks).mp hremaining
        exact (Finset.disjoint_left.mp (hdata.1 other hother)) hblock hlabel
      have hsubset : block ⊆ labels := by
        intro label hlabel
        rw [← hexhaustive]
        exact Finset.mem_union_left remainingUnion hlabel
      have hremaining : remainingUnion = labels \ block := by
        ext label
        constructor
        · intro hlabel
          exact Finset.mem_sdiff.mpr
            ⟨by
              rw [← hexhaustive]
              exact Finset.mem_union_right block hlabel,
             fun hblock =>
              (Finset.disjoint_left.mp hheadTail) hblock hlabel⟩
        · intro hlabel
          have hunion : label ∈ block ∪ remainingUnion := by
            have hin := (Finset.mem_sdiff.mp hlabel).1
            rw [← hexhaustive] at hin
            simpa only [List.foldr_cons, remainingUnion] using hin
          rcases Finset.mem_union.mp hunion with hblock | hremaining
          · exact False.elim ((Finset.mem_sdiff.mp hlabel).2 hblock)
          · exact hremaining
      obtain ⟨remainingAllocation, hblocks⟩ :=
        ih (labels := labels \ block) hdata.2 hremaining
      let chosen : labels.powersetCard block.card :=
        ⟨block, Finset.mem_powersetCard.mpr ⟨hsubset, rfl⟩⟩
      refine ⟨⟨chosen, remainingAllocation⟩, ?_⟩
      change block :: remainingAllocation.blocks = block :: blocks
      exact congrArg (block :: ·) hblocks

/-- An actual ordered allocation of the labels used in equation (5.67), with
one block for every `Option`-indexed component in the implementation order
selected by `Finset.toList`. No position is assigned specifically to the
retained component. Existence is proved from the reversible label carrier,
and the result retains the concrete blocks. -/
noncomputable def definition514CanonicalOrderedNonrootLabelAllocation
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    Proposition516OrderedLabelAllocation
      (M.1.labels.nonrootLabelSet M.1.data.layers)
      (((Finset.univ :
        Finset (Option (Definition514SingleRoot M Hprev))).toList.map
          (definition514ActualComponentNonrootLabelSet M Hprev)).map
            Finset.card) :=
  Classical.choose (c614_orderedLabelAllocation_exists_of_blocks
    (M.1.labels.nonrootLabelSet M.1.data.layers)
    ((Finset.univ : Finset (Option (Definition514SingleRoot M Hprev))).toList.map
      (definition514ActualComponentNonrootLabelSet M Hprev))
    (definition514ActualComponentNonrootBlocks_pairwise_disjoint M Hprev)
    (definition514ActualComponentNonrootBlocks_union_eq M Hprev))

/-- The selected allocation exposes exactly the actual component nonroot
label blocks, not merely blocks of the same sizes. -/
@[simp]
theorem definition514CanonicalOrderedNonrootLabelAllocation_blocks
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    (definition514CanonicalOrderedNonrootLabelAllocation M Hprev).blocks =
      (Finset.univ : Finset (Option (Definition514SingleRoot M Hprev))).toList.map
        (definition514ActualComponentNonrootLabelSet M Hprev) := by
  unfold definition514CanonicalOrderedNonrootLabelAllocation
  exact Classical.choose_spec (c614_orderedLabelAllocation_exists_of_blocks
    (M.1.labels.nonrootLabelSet M.1.data.layers)
    ((Finset.univ :
      Finset (Option (Definition514SingleRoot M Hprev))).toList.map
        (definition514ActualComponentNonrootLabelSet M Hprev))
    (definition514ActualComponentNonrootBlocks_pairwise_disjoint M Hprev)
    (definition514ActualComponentNonrootBlocks_union_eq M Hprev))

/-- Each actual allocation block has exactly the nonroot-line number of its
component. -/
theorem definition514ActualComponentNonrootLabelSet_card
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ActualComponentNonrootLabelSet M Hprev part).card =
      (definition514ComponentPart M Hprev part).data.layers.nonrootLineNumber := by
  exact LineLabeling.card_nonrootLabelSet
    (definition514ComponentPart M Hprev part).labels
    (definition514ComponentPart M Hprev part).data.layers

/-- The allocation's prescribed size list is literally the list of actual
component nonroot-line numbers. -/
theorem definition514CanonicalOrderedNonrootLabelAllocation_sizes
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    (((Finset.univ :
      Finset (Option (Definition514SingleRoot M Hprev))).toList.map
        (definition514ActualComponentNonrootLabelSet M Hprev)).map
          Finset.card) =
      (Finset.univ :
        Finset (Option (Definition514SingleRoot M Hprev))).toList.map
          (fun part =>
            (definition514ComponentPart M Hprev part).data.layers.nonrootLineNumber) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro part _
  exact definition514ActualComponentNonrootLabelSet_card M Hprev part

/-- The actual ambient nonroot-label cardinality is the sum of the actual
component block sizes.  The preceding carrier equivalence and allocation are
the stronger statements; this equality is recorded only for the later
factorial cancellation. -/
theorem definition514ActualComponentNonrootLabelSet_card_sum
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    (M.1.labels.nonrootLabelSet M.1.data.layers).card =
      ∑ part : Option (Definition514SingleRoot M Hprev),
        (definition514ActualComponentNonrootLabelSet M Hprev part).card := by
  rw [LineLabeling.card_nonrootLabelSet]
  simp_rw [definition514ActualComponentNonrootLabelSet_card]
  rw [Fintype.sum_option]
  exact (definition514Residual_add_sum_single_nonrootLineNumber_eq
    M Hprev).symm

/-- The literal root-label set of the canonical retained component. -/
def definition514CanonicalRetainedRootLabels
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) : Finset ℕ :=
  let M := marked.molecule
  let residual := canonicalComponentRestrictionLabeledMolecule M.1
    (definition514CanonicalResidualComponents M.1 marked.previousLabels)
  residual.labels.rootLabelSet residual.data.layers

/-- The canonical retained restriction as an exact-F representative at its
literal, unnormalized root set. -/
def definition514CanonicalRetainedExactFAtRoot
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition57ExactFAtRoot parameters ell
      (definition514CanonicalRetainedRootLabels marked) := by
  let M := marked.molecule
  let components := definition514CanonicalResidualComponents M.1
    marked.previousLabels
  let residual := canonicalComponentRestrictionLabeledMolecule M.1 components
  refine ⟨residual, ?_⟩
  exact definition57ExactFAtRoot_canonicalComponentRestriction M components

/-- The retained exact-F representative carries the same literal previous
label finset.  Its subset proof is derived from the exact source/residual
previous-line equivalence. -/
def definition514CanonicalRetainedMarkedExactFAtRoot
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514MarkedExactFAtRoot parameters ell
      (definition514CanonicalRetainedRootLabels marked) where
  molecule := definition514CanonicalRetainedExactFAtRoot marked
  previousLabels := marked.previousLabels
  previousLabels_subset :=
    (definition514CanonicalResidual_previousLabels_subset_iff
      marked.molecule marked.previousLabels).mpr marked.previousLabels_subset

/-- The retained marking is literally the ambient `Hprev`. -/
@[simp]
theorem definition514CanonicalRetainedMarkedExactFAtRoot_previousLabels
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514CanonicalRetainedMarkedExactFAtRoot marked).previousLabels =
      marked.previousLabels :=
  rfl

/-- The canonical retained object satisfies all exact Definition-5.14
eligibility laws, including root descent, precisely from the source marking's
printed subset premise. -/
theorem definition514CanonicalRetainedMarkedExactFAtRoot_qualified
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514CanonicalResidualPaperQualification
      marked.molecule marked.previousLabels :=
  (definition514CanonicalResidualPaperQualification_iff
    marked.molecule marked.previousLabels).mpr marked.previousLabels_subset

/-- The residual exact-F marking as a genuine marked quotient class. -/
def definition514CanonicalRetainedMarkedClass
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514MarkedExactFAtRootClass parameters ell
      (definition514CanonicalRetainedRootLabels marked) :=
  definition514MarkedExactFAtRootClass parameters ell
    (definition514CanonicalRetainedRootLabels marked)
    (definition514CanonicalRetainedMarkedExactFAtRoot marked)

/-- Every discarded component gives the actual normalized Definition-5.11
`T` class used in equation (5.61). -/
def definition514CanonicalSingleDefinition511TClass
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    Definition511T parameters ell :=
  definition511FClass parameters ell 1
    (definition514NormalizedSingleComponentExactT
      marked.molecule marked.previousLabels root)

/-- Intrinsic particle count on a marked exact-F quotient class. -/
def definition514MarkedExactFAtRootClassParticleCount
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) :
    Definition514MarkedExactFAtRootClass parameters ell Q → ℕ :=
  Quotient.lift
    (fun marked => marked.molecule.1.data.incidence.particleLineNumber)
    (by
      intro source target equivalent
      obtain ⟨iso⟩ := equivalent
      exact iso.moleculeIso.dataIso.particleLineNumber_eq.symm)

/-- Particle count evaluates on a displayed marked representative without
loss of carrier information. -/
@[simp]
theorem definition514MarkedExactFAtRootClassParticleCount_mk
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514MarkedExactFAtRootClassParticleCount parameters ell Q
        (definition514MarkedExactFAtRootClass parameters ell Q marked) =
      marked.molecule.1.data.incidence.particleLineNumber :=
  rfl

/-- The residual block size agrees with the retained marked class's intrinsic
particle count minus its literal root-cardinality. -/
theorem definition514CanonicalRetainedMarkedClass_nonrootCount
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514MarkedExactFAtRootClassParticleCount parameters ell
        (definition514CanonicalRetainedRootLabels marked)
        (definition514CanonicalRetainedMarkedClass marked) -
          (definition514CanonicalRetainedRootLabels marked).card =
      (definition514ActualComponentNonrootLabelSet marked.molecule
        marked.previousLabels none).card := by
  unfold definition514CanonicalRetainedMarkedClass
  rw [definition514MarkedExactFAtRootClassParticleCount_mk]
  change
    (definition514CanonicalRetainedExactFAtRoot marked).1.data.incidence.particleLineNumber -
        (definition514CanonicalRetainedRootLabels marked).card = _
  rw [← definition514ExactFAtRoot_nonrootLineNumber_eq_particle_sub_rootCard
    (definition514CanonicalRetainedExactFAtRoot marked)]
  exact (definition514ActualComponentNonrootLabelSet_card
    marked.molecule marked.previousLabels none).symm

/-- Each single block size agrees with the intrinsic nonroot count of its
normalized Definition-5.11 `T` class. -/
theorem definition514CanonicalSingleDefinition511TClass_nonrootCount
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    definition537Definition511FParticleCount
        (definition514CanonicalSingleDefinition511TClass marked root) - 1 =
      (definition514ActualComponentNonrootLabelSet marked.molecule
        marked.previousLabels (some root)).card := by
  unfold definition514CanonicalSingleDefinition511TClass
  rw [definition537Definition511FParticleCount_mk]
  change
    (definition514SingleComponent marked.molecule marked.previousLabels
        root).data.incidence.particleLineNumber - 1 = _
  have hcount :=
    definition514ExactFAtRoot_nonrootLineNumber_eq_particle_sub_rootCard
      (definition514SingleComponentExactFAtRoot
        marked.molecule marked.previousLabels root)
  simp only [Finset.card_singleton] at hcount
  change
    (definition514SingleComponent marked.molecule marked.previousLabels
        root).data.layers.nonrootLineNumber =
      (definition514SingleComponent marked.molecule marked.previousLabels
        root).data.incidence.particleLineNumber - 1 at hcount
  rw [← hcount]
  exact (definition514ActualComponentNonrootLabelSet_card
    marked.molecule marked.previousLabels (some root)).symm

/-- The marked-label configuration carrier `z_H` is unchanged by passing to
the retained component, because the literal marking itself is unchanged. -/
def definition514CanonicalRetainedMarkedConfigurationEquiv
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514MarkedLabelConfiguration d
        (definition514CanonicalRetainedMarkedExactFAtRoot marked) ≃
      Definition514MarkedLabelConfiguration d marked :=
  Equiv.refl _

/-- Therefore every supplied joint cumulant `E_H` evaluates at the same
marked configuration after the retained-component passage. -/
theorem definition514CanonicalRetainedMarkedConfigurationEquiv_cumulant
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (EH : Definition514MarkedLabelConfiguration d marked → ℝ)
    (configuration : Definition514MarkedLabelConfiguration d
      (definition514CanonicalRetainedMarkedExactFAtRoot marked)) :
    EH (definition514CanonicalRetainedMarkedConfigurationEquiv
      d marked configuration) = EH configuration :=
  rfl

/-- Exact relabeling bridge from the inherited ambient nonroot labels of one
single component to the labels carried by its normalized exact-`T`
representative.  The intermediate carrier is the actual nonroot-line type,
so this is not a cardinality choice. -/
def definition514CanonicalSingleAmbientLabelEquivNormalized
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    {label : ℕ // label ∈ definition514ActualComponentNonrootLabelSet
      marked.molecule marked.previousLabels (some root)} ≃
      {label : ℕ // label ∈
        (definition514NormalizedSingleComponent marked.molecule
          marked.previousLabels root).labels.nonrootLabelSet
          (definition514NormalizedSingleComponent marked.molecule
            marked.previousLabels root).data.layers} :=
  (nonrootLineEquivNonrootLabelSet
    (definition514SingleComponent marked.molecule marked.previousLabels root)).symm
      |>.trans
    (nonrootLineEquivNonrootLabelSet
      (definition514NormalizedSingleComponent marked.molecule
        marked.previousLabels root))

/-- On literal labels, the preceding exact-`T` bridge is exactly the
displayed root-label swap and nothing else. -/
@[simp]
theorem definition514CanonicalSingleAmbientLabelEquivNormalized_apply_val
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels)
    (label : {label : ℕ // label ∈
      definition514ActualComponentNonrootLabelSet marked.molecule
        marked.previousLabels (some root)}) :
    (definition514CanonicalSingleAmbientLabelEquivNormalized
      marked root label).1 =
        Equiv.swap (marked.molecule.1.labels root.1) 1 label.1 := by
  let line := (nonrootLineEquivNonrootLabelSet
    (definition514SingleComponent marked.molecule
      marked.previousLabels root)).symm label
  change
    (nonrootLineEquivNonrootLabelSet
      (definition514NormalizedSingleComponent marked.molecule
        marked.previousLabels root) line).1 = _
  rw [nonrootLineEquivNonrootLabelSet_apply_val]
  change
    Equiv.swap (marked.molecule.1.labels root.1) 1
        ((definition514SingleComponent marked.molecule
          marked.previousLabels root).labels line.1) = _
  have hlabel := nonrootLineEquivNonrootLabelSet_apply_val
    (definition514SingleComponent marked.molecule marked.previousLabels root) line
  rw [(nonrootLineEquivNonrootLabelSet
    (definition514SingleComponent marked.molecule marked.previousLabels root)
      ).apply_symm_apply label] at hlabel
  exact congrArg (Equiv.swap (marked.molecule.1.labels root.1) 1) hlabel.symm

/-- The full epsilon power in the marked ambient summand factors over the
actual retained component and normalized exact-`T` components. -/
theorem definition514CanonicalMarkedRepresentative_epsilonFactor_eq
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    associatedIntegralEpsilonFactor d
        (definition514ComponentPart marked.molecule
          marked.previousLabels none).data epsilon *
      ∏ root : Definition514SingleRoot marked.molecule marked.previousLabels,
        associatedIntegralEpsilonFactor d
          (definition514NormalizedSingleComponent marked.molecule
            marked.previousLabels root).data epsilon =
      associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon := by
  exact definition514Residual_mul_prod_single_associatedIntegralEpsilonFactor_eq
    marked.molecule marked.previousLabels d hepsilon

/-- Literal source labels of the discarded single roots. -/
def definition514CanonicalSingleRootLabelSet
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) : Finset ℕ :=
  (Finset.univ : Finset
    (Definition514SingleRoot marked.molecule marked.previousLabels)).image
      (fun root => marked.molecule.1.labels root.1)

/-- Single-root identities are exactly equivalent to their literal source
labels.  Injectivity is inherited from the ambient line labeling, and
surjectivity is the defining finite image. -/
def definition514CanonicalSingleRootEquivLabelSet
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514SingleRoot marked.molecule marked.previousLabels ≃
      {label : ℕ // label ∈ definition514CanonicalSingleRootLabelSet marked} :=
  Equiv.ofBijective
    (fun root => ⟨marked.molecule.1.labels root.1,
      Finset.mem_image.mpr ⟨root, Finset.mem_univ root, rfl⟩⟩)
    ⟨by
      intro first second heq
      apply Subtype.ext
      exact marked.molecule.1.labels.injective (congrArg Subtype.val heq),
     by
      intro label
      obtain ⟨root, _, hroot⟩ := Finset.mem_image.mp label.2
      exact ⟨root, Subtype.ext hroot⟩⟩

/-- Retained root labels and discarded single-root labels are disjoint. -/
theorem definition514CanonicalRetainedRootLabels_disjoint_singleRootLabels
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Disjoint (definition514CanonicalRetainedRootLabels marked)
      (definition514CanonicalSingleRootLabelSet marked) := by
  apply Finset.disjoint_left.mpr
  intro label hretained hsingle
  have hretainedImage := hretained
  rw [definition514CanonicalRetainedRootLabels,
    definition514CanonicalResidual_rootLabelSet_eq_retained] at hretainedImage
  obtain ⟨retainedRoot, hretainedRoot, hretainedLabel⟩ :=
    Finset.mem_image.mp hretainedImage
  obtain ⟨singleRoot, _, hsingleLabel⟩ := Finset.mem_image.mp hsingle
  have hline : retainedRoot = singleRoot.1 :=
    marked.molecule.1.labels.injective
      (hretainedLabel.trans hsingleLabel.symm)
  have hcomponent := (Finset.mem_filter.mp hretainedRoot).2
  exact singleRoot.2.2 (hline ▸ hcomponent)

/-- The retained roots together with all discarded single roots exhaust the
ambient literal root set `Q`. -/
theorem definition514CanonicalRetainedRootLabels_union_singleRootLabels
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514CanonicalRetainedRootLabels marked ∪
        definition514CanonicalSingleRootLabelSet marked = Q := by
  ext label
  have hrootMembership :
      (label ∈ marked.molecule.1.labels.rootLabelSet
          marked.molecule.1.data.layers) = (label ∈ Q) :=
    congrArg (fun roots : Finset ℕ => label ∈ roots)
      (definition57ExactFAtRoot_rootLabelSet_eq marked.molecule)
  constructor
  · intro hlabel
    rcases Finset.mem_union.mp hlabel with hretained | hsingle
    · have hretainedImage := hretained
      rw [definition514CanonicalRetainedRootLabels,
        definition514CanonicalResidual_rootLabelSet_eq_retained] at hretainedImage
      obtain ⟨line, hline, hlabel⟩ := Finset.mem_image.mp hretainedImage
      exact Eq.mp hrootMembership
        ((LineLabeling.mem_rootLabelSet _ _ _).mpr
          ⟨line, (marked.molecule.1.data.layers.mem_rootLines line).mp
            (Finset.mem_filter.mp hline).1, hlabel⟩)
    · obtain ⟨root, _, hroot⟩ := Finset.mem_image.mp hsingle
      exact Eq.mp hrootMembership
        ((LineLabeling.mem_rootLabelSet _ _ _).mpr
          ⟨root.1, root.2.1, hroot⟩)
  · intro hlabel
    obtain ⟨root, hroot, hrootLabel⟩ :=
      (LineLabeling.mem_rootLabelSet _ _ _).mp (Eq.mpr hrootMembership hlabel)
    by_cases hretained :
        definition57ExactComponentOfLine marked.molecule.1 root ∈
          definition514CanonicalResidualComponents marked.molecule.1
            marked.previousLabels
    · apply Finset.mem_union_left
      rw [definition514CanonicalRetainedRootLabels,
        definition514CanonicalResidual_rootLabelSet_eq_retained]
      exact Finset.mem_image.mpr
        ⟨root, Finset.mem_filter.mpr
          ⟨(marked.molecule.1.data.layers.mem_rootLines root).mpr hroot,
            hretained⟩,
          hrootLabel⟩
    · apply Finset.mem_union_right
      let singleRoot : Definition514SingleRoot marked.molecule
          marked.previousLabels := ⟨root, hroot, hretained⟩
      exact Finset.mem_image.mpr
        ⟨singleRoot, Finset.mem_univ singleRoot, hrootLabel⟩

/-- Storage for outputs selected by the canonical forward decomposition.
The fields alone do not assert coherence between arbitrary stored classes,
and supporting root-partition, count, epsilon and cumulant bridges remain
separate theorems. Only the named lowercase constructor below is asserted to
contain the canonical values. The record intentionally does not assert that
arbitrary values of its fields assemble back to an ambient exact-F
molecule. -/
structure Definition514CanonicalMarkedRepresentativeComponentData
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) where
  ambientClass : Definition514MarkedExactFAtRootClass parameters ell Q
  retained : Definition514MarkedExactFAtRoot parameters ell
    (definition514CanonicalRetainedRootLabels marked)
  retainedClass : Definition514MarkedExactFAtRootClass parameters ell
    (definition514CanonicalRetainedRootLabels marked)
  singleClasses :
    Definition514SingleRoot marked.molecule marked.previousLabels →
      Definition511T parameters ell
  allocation : Proposition516OrderedLabelAllocation
    (marked.molecule.1.labels.nonrootLabelSet marked.molecule.1.data.layers)
    (List.map Finset.card
      (List.map
        (definition514ActualComponentNonrootLabelSet marked.molecule
          marked.previousLabels)
        (Finset.univ : Finset
          (Option (Definition514SingleRoot marked.molecule
            marked.previousLabels))).toList))
  allocation_blocks : allocation.blocks =
    List.map
      (definition514ActualComponentNonrootLabelSet marked.molecule
        marked.previousLabels)
      (Finset.univ : Finset
        (Option (Definition514SingleRoot marked.molecule
          marked.previousLabels))).toList
  nonrootLabelEquiv :
    {label : ℕ // label ∈
      marked.molecule.1.labels.nonrootLabelSet marked.molecule.1.data.layers} ≃
      (Σ part : Option
          (Definition514SingleRoot marked.molecule marked.previousLabels),
        {label : ℕ // label ∈
          definition514ActualComponentNonrootLabelSet marked.molecule
            marked.previousLabels part})
  nonrootLabelEquiv_value : ∀ label,
    (nonrootLabelEquiv label).2.1 = label.1
  retained_qualified : Definition514CanonicalResidualPaperQualification
    marked.molecule marked.previousLabels

/-- Canonical forward construction of this representative-level storage
record. -/
def definition514CanonicalMarkedRepresentativeComponentData
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514CanonicalMarkedRepresentativeComponentData marked where
  ambientClass := definition514MarkedExactFAtRootClass parameters ell Q marked
  retained := definition514CanonicalRetainedMarkedExactFAtRoot marked
  retainedClass := definition514CanonicalRetainedMarkedClass marked
  singleClasses := definition514CanonicalSingleDefinition511TClass marked
  allocation := definition514CanonicalOrderedNonrootLabelAllocation
    marked.molecule marked.previousLabels
  allocation_blocks :=
    definition514CanonicalOrderedNonrootLabelAllocation_blocks
      marked.molecule marked.previousLabels
  nonrootLabelEquiv :=
    definition514AmbientNonrootLabelEquivComponentLabels
      marked.molecule marked.previousLabels
  nonrootLabelEquiv_value :=
    definition514AmbientNonrootLabelEquivComponentLabels_apply_val
      marked.molecule marked.previousLabels
  retained_qualified :=
    definition514CanonicalRetainedMarkedExactFAtRoot_qualified marked

/-- The canonical representation's ambient class is exactly the class of the
input representative. -/
@[simp]
theorem definition514CanonicalMarkedRepresentativeComponentData_ambientClass
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514CanonicalMarkedRepresentativeComponentData marked).ambientClass =
      definition514MarkedExactFAtRootClass parameters ell Q marked :=
  rfl

/-- The legal C611 orbit-averaged weight is unchanged when the ambient
representative is inserted into its marked quotient class.  This does not
claim a product factorization of that weight across independently chosen
component classes. -/
theorem definition514CanonicalMarkedRepresentative_classOrbitWeight_eq
    {d : ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (integrable : Definition514MarkedNormalizedOrbitIntegrable
      (parameters := parameters) (Q := Q) penrose fA cumulant) :
    definition514MarkedEquation542ClassOrbitAverage parameters ell Q penrose
        equation515 epsilon fA cumulant integrable
        (definition514CanonicalMarkedRepresentativeComponentData
          marked).ambientClass =
      definition514MarkedEquation542NormalizedOrbitAverage penrose marked
        epsilon fA cumulant := by
  exact definition514MarkedEquation542ClassOrbitAverage_mk parameters ell Q
    penrose equation515 epsilon fA cumulant integrable marked
end

end Boltzmann.HardSphere
