module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalTailPermutation
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorSourceTailMarginalProvenance

/-!
# Supported actual-error placement coverage

A physically supported Definition-5.11 exact-error class has an honest
strict-retained placement over every admissible tail subset.  Starting from
the chosen normalized representative, this file selects the explicit finite
tail-subset equivalence, extends it by the identity on the root block and
then to a permutation of natural-number particle labels, and postcomposes
the representative's labeling.  The underlying molecule data are unchanged,
the exact-error and no-link predicates are preserved, the new representative
projects to the same Definition-5.11 class, and its non-root label subset is
exactly the requested one.

The selected finite subset equivalence is the increasing enumeration fixed
by the equation-(5.37) tail layer.  It is used here only to construct a
literal label-postcomposed representative and its explicit Definition-3.3
bridge; nothing below uses its order behaviour.  This module derives no
Penrose-operator, density, source-term, integral, or orbit covariance from
that choice.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private def relabelPhysicalLabels
    (M : LabeledMolecule) (permutation : Equiv.Perm ℕ) : LabeledMolecule where
  data := M.data
  wellFormed := M.wellFormed
  labels := M.labels.postcompose permutation

private theorem physicalExactIsFErrorRepresentative_relabelPhysicalLabels
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : LabeledMolecule)
    (error : Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s M)
    (permutation : Equiv.Perm ℕ)
    (fixesRoot : ∀ line, M.data.layers.IsRootLine line →
      permutation (M.labels line) = M.labels line) :
    Definition57PhysicalExactIsFErrorRepresentative parameters ell s
      (relabelPhysicalLabels M permutation) := by
  rcases error with ⟨⟨common, component_le, unique⟩, noLinks⟩
  rcases common with
    ⟨ell_positive, singleLayer, rootLabels, componentsRooted,
      clusterBounds, forest⟩
  refine ⟨⟨⟨ell_positive, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · change Definition57IsSingleLayerAt ell M
    exact singleLayer
  · unfold Definition57RootLabelsAreInitialSegment at rootLabels ⊢
    rw [← rootLabels]
    ext label
    simp only [LineLabeling.mem_rootLabelSet]
    constructor
    · rintro ⟨line, root, label_eq⟩
      refine ⟨line, root, ?_⟩
      change permutation (M.labels line) = label at label_eq
      rw [fixesRoot line root] at label_eq
      exact label_eq
    · rintro ⟨line, root, label_eq⟩
      refine ⟨line, root, ?_⟩
      change permutation (M.labels line) = label
      rw [fixesRoot line root, label_eq]
  · change ∀ component : Definition57ExactComponent M,
      Definition57ExactComponentContainsRoot M component
    exact componentsRooted
  · change Definition57ExactEveryClusterWithinBounds parameters M
    exact clusterBounds
  · change Definition57ExactClusterGraphIsForest M
    exact forest
  · change ∀ component : Definition57ExactComponent M,
      definition57ExactComponentClusterNumber M component ≤ parameters.Lambda
    exact component_le
  · change ∃! component : Definition57ExactComponent M,
      definition57ExactComponentClusterNumber M component = parameters.Lambda
    exact unique
  · change M.data.incidence.linkCount = 0
    exact noLinks

private theorem oneBasedRootFixedTailSubsetPermutation_extend_fixes_root
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q)
    {label : ℕ} (label_mem : label ∈ Finset.Icc 1 s) :
    (definition537OneBasedRootFixedTailSubsetPermutation
      s first second).extendSubtype label = label := by
  have bounds := Finset.mem_Icc.mp label_mem
  let root : Fin s := ⟨label - 1, by omega⟩
  let ambientLabel : Definition46ParticleLabel (s + n) := ⟨label, by
    simp only [Finset.mem_Icc]
    omega⟩
  have ambientLabel_eq :
      ambientLabel =
        (definition46ParticleLabelEquivFin (s + n)).symm
          (Fin.castAdd n root) := by
    apply Subtype.ext
    simp only [definition46ParticleLabelEquivFin_symm_apply,
      definition46FinToParticleLabel]
    change label = root.1 + 1
    simp only [root]
    omega
  calc
    (definition537OneBasedRootFixedTailSubsetPermutation
        s first second).extendSubtype label =
        (definition537OneBasedRootFixedTailSubsetPermutation
          s first second ambientLabel).1 := by
      exact Equiv.extendSubtype_apply_of_mem
        (definition537OneBasedRootFixedTailSubsetPermutation
          s first second) label ambientLabel.2
    _ = ambientLabel.1 := by
      rw [ambientLabel_eq]
      exact congrArg Subtype.val
        (definition537OneBasedRootFixedTailSubsetPermutation_root
          s first second root)
    _ = label := rfl

private theorem relabelPhysicalLabels_labelSet
    (M : LabeledMolecule) (permutation : Equiv.Perm ℕ) :
    (relabelPhysicalLabels M permutation).labels.labelSet =
      M.labels.labelSet.map permutation.toEmbedding := by
  ext label
  simp only [LineLabeling.mem_labelSet, Finset.mem_map]
  constructor
  · rintro ⟨line, label_eq⟩
    refine ⟨M.labels line, ⟨line, rfl⟩, ?_⟩
    exact label_eq
  · rintro ⟨sourceLabel, ⟨line, line_eq⟩, source_eq⟩
    refine ⟨line, ?_⟩
    change permutation (M.labels line) = label
    change permutation sourceLabel = label at source_eq
    rw [line_eq]
    exact source_eq

private theorem oneBasedRootFixedTailSubsetPermutation_extend_map_Icc_root
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q) :
    (Finset.Icc 1 s).map
        (definition537OneBasedRootFixedTailSubsetPermutation
          s first second).extendSubtype.toEmbedding =
      Finset.Icc 1 s := by
  apply Finset.eq_of_subset_of_card_le
  · intro label label_mem
    rw [Finset.mem_map] at label_mem
    obtain ⟨source, source_mem, rfl⟩ := label_mem
    change (definition537OneBasedRootFixedTailSubsetPermutation
      s first second).extendSubtype source ∈ Finset.Icc 1 s
    rw [oneBasedRootFixedTailSubsetPermutation_extend_fixes_root
      s first second source_mem]
    exact source_mem
  · rw [Finset.card_map]

private theorem
    oneBasedRootFixedTailSubsetPermutation_extend_map_physicalTailSubset
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q) :
    (first.1.map (definition537PhysicalTailLabelEmbedding s n)).map
        (definition537OneBasedRootFixedTailSubsetPermutation
          s first second).extendSubtype.toEmbedding =
      second.1.map (definition537PhysicalTailLabelEmbedding s n) := by
  let tailPermutation := definition537TailSubsetPermutation first second
  let ambientPermutation :=
    definition537OneBasedRootFixedTailSubsetPermutation s first second
  let labelPermutation : Equiv.Perm ℕ := ambientPermutation.extendSubtype
  have embedding_commutes :
      (definition537PhysicalTailLabelEmbedding s n).trans
          labelPermutation.toEmbedding =
        tailPermutation.toEmbedding.trans
          (definition537PhysicalTailLabelEmbedding s n) := by
    ext index
    let ambientLabel := definition537OneBasedTailEmbedding s n index
    have ambientLabel_value : ambientLabel.1 =
        definition537PhysicalTailLabelEmbedding s n index :=
      definition537OneBasedTailEmbedding_value index
    calc
      labelPermutation (definition537PhysicalTailLabelEmbedding s n index) =
          labelPermutation ambientLabel.1 := by rw [ambientLabel_value]
      _ = (ambientPermutation ambientLabel).1 := by
        exact Equiv.extendSubtype_apply_of_mem ambientPermutation
          ambientLabel.1 ambientLabel.2
      _ = (definition537OneBasedTailEmbedding s n
          (tailPermutation index)).1 := by
        exact congrArg Subtype.val
          (definition537OneBasedRootFixedTailSubsetPermutation_tail
            s first second index)
      _ = definition537PhysicalTailLabelEmbedding s n
          (tailPermutation index) :=
        definition537OneBasedTailEmbedding_value _
  calc
    (first.1.map (definition537PhysicalTailLabelEmbedding s n)).map
        labelPermutation.toEmbedding =
        first.1.map
          ((definition537PhysicalTailLabelEmbedding s n).trans
            labelPermutation.toEmbedding) :=
      Finset.map_map _ _ _
    _ = first.1.map
          (tailPermutation.toEmbedding.trans
            (definition537PhysicalTailLabelEmbedding s n)) := by
      rw [embedding_commutes]
    _ = (first.1.map tailPermutation.toEmbedding).map
          (definition537PhysicalTailLabelEmbedding s n) :=
      (Finset.map_map _ _ _).symm
    _ = second.1.map (definition537PhysicalTailLabelEmbedding s n) := by
      rw [definition537TailSubsetPermutation_map_eq first second]

/-- Physical support constructs a literal exact-error placement anchor at
every admissible tail subset.  The label placement is the explicit
root-fixed extension of the selected tail-subset equivalence; no operator
covariance is inferred from that finite equivalence. -/
noncomputable def definition538PhysicalActualErrorSupportedTailPlacementAnchor
    {parameters : Definition57Parameters} {ell s n : ℕ}
    (definition511Class : Definition511FError parameters ell s)
    (support : Definition511FErrorPhysicalSupport parameters ell s
      definition511Class)
    (nonroot_le :
      definition537Definition511FErrorParticleCount definition511Class - s ≤ n)
    (subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class) :
    Definition537PhysicalErrorTailPlacementAnchor definition511Class subset := by
  let representative :=
    definition511FErrorRemark513ChosenNormalizedRepresentative
      parameters ell s definition511Class
  let particleCount :=
    definition537Definition511FErrorParticleCount definition511Class
  let q := particleCount - s
  have root_le : s ≤ particleCount :=
    definition537_rootIndex_le_definition511FErrorParticleCount
      definition511Class
  have count_eq :
      particleCount = representative.1.data.incidence.lineCount := by
    dsimp only [particleCount]
    rw [← definition511FErrorClass_chosenNormalizedRepresentative
      parameters ell s definition511Class,
      definition537Definition511FErrorParticleCount_mk,
      representative.1.data.incidence.particleLineNumber_eq_lineCount]
  have particleCount_eq :
      particleCount = representative.1.data.incidence.particleLineNumber := by
    rw [representative.1.data.incidence.particleLineNumber_eq_lineCount]
    exact count_eq
  have normalized : Remark513NormalizedLabelSet representative.1 :=
    definition511FErrorChosenNormalizedRepresentative_normalized
      parameters ell s definition511Class
  have noLinks : representative.1.data.incidence.linkCount = 0 :=
    (definition511FErrorPhysicalSupport_iff_chosenNormalized_noLinks
      parameters ell s definition511Class).mp support
  let normalizedSubset : Definition537FixedCardTailSubset n q :=
    definition537NormalizedFixedCardTailSubset n particleCount s nonroot_le
  let targetSubset : Definition537FixedCardTailSubset n q := subset
  let ambientPermutation :=
    definition537OneBasedRootFixedTailSubsetPermutation
      s normalizedSubset targetSubset
  let labelPermutation : Equiv.Perm ℕ := ambientPermutation.extendSubtype
  let relabeled := relabelPhysicalLabels representative.1 labelPermutation
  have fixesRoot : ∀ line, representative.1.data.layers.IsRootLine line →
      labelPermutation (representative.1.labels line) =
        representative.1.labels line := by
    intro line line_root
    apply oneBasedRootFixedTailSubsetPermutation_extend_fixes_root
      s normalizedSubset targetSubset
    have rootLabelSet := definition57ExactFError_rootLabelSet_eq_Icc
      parameters ell s representative
    rw [← rootLabelSet]
    exact (LineLabeling.mem_rootLabelSet
      representative.1.labels representative.1.data.layers
      (representative.1.labels line)).2 ⟨line, line_root, rfl⟩
  have relabeledError : Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s relabeled :=
    physicalExactIsFErrorRepresentative_relabelPhysicalLabels
      representative.1 ⟨representative.2, noLinks⟩ labelPermutation fixesRoot
  have labelSet_eq : relabeled.labels.labelSet =
      Finset.Icc 1 s ∪
        subset.1.map (definition537PhysicalTailLabelEmbedding s n) := by
    rw [relabelPhysicalLabels_labelSet, normalized, ← particleCount_eq]
    rw [← definition537_Icc_union_normalizedTailPhysicalImage_eq_Icc
      root_le nonroot_le]
    rw [Finset.map_union,
      oneBasedRootFixedTailSubsetPermutation_extend_map_Icc_root
        s normalizedSubset targetSubset]
    exact congrArg (fun tail ↦ Finset.Icc 1 s ∪ tail)
      (oneBasedRootFixedTailSubsetPermutation_extend_map_physicalTailSubset
        s normalizedSubset targetSubset)
  have labels_subset : relabeled.labels.labelSet ⊆ Finset.Icc 1 (s + n) := by
    rw [labelSet_eq]
    intro label label_mem
    rcases Finset.mem_union.mp label_mem with root_mem | tail_mem
    · have bounds := Finset.mem_Icc.mp root_mem
      exact Finset.mem_Icc.mpr ⟨bounds.1, by omega⟩
    · rw [Finset.mem_map] at tail_mem
      obtain ⟨index, _index_mem, rfl⟩ := tail_mem
      simp only [definition537PhysicalTailLabelEmbedding_apply,
        Finset.mem_Icc]
      exact ⟨by omega, by omega⟩
  let retainedRepresentative :
      Definition510Equation517PhysicalRetainedRepresentative
        (s + n) ell s parameters :=
    ⟨relabeled, ⟨Or.inr relabeledError, labels_subset⟩⟩
  have definition511_eq :
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
          ⟨definition510Equation517PhysicalRetainedClass retainedRepresentative,
            relabeledError⟩ =
        definition511Class := by
    calc
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
          ⟨definition510Equation517PhysicalRetainedClass retainedRepresentative,
            relabeledError⟩ =
          definition511FErrorClass parameters ell s
            ⟨relabeled, relabeledError.1⟩ := by
        rw [definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk]
      _ = definition511FErrorClass parameters ell s representative := by
        apply (definition511FErrorClass_eq_iff parameters ell s _ _).2
        let relabelIso : LabeledMoleculeIso representative.1 relabeled := {
          dataIso := MoleculeDataIso.refl representative.1.data
          rootLabel_map := by
            intro line line_root
            change labelPermutation (representative.1.labels line) =
              representative.1.labels line
            exact fixesRoot line line_root }
        change LabeledMoleculeEquivalent relabeled representative.1
        exact ⟨relabelIso.symm⟩
      _ = definition511Class := by
        exact definition511FErrorClass_chosenNormalizedRepresentative
          parameters ell s definition511Class
  have tailSubset_eq :
      definition537PhysicalNonrootTailSubset
          (definition510Equation517PhysicalRetainedClass retainedRepresentative) =
        subset.1 := by
    ext index
    rw [definition537_mem_physicalNonrootTailSubset_iff]
    change s + 1 + index.1 ∈ relabeled.labels.labelSet ↔ index ∈ subset.1
    rw [labelSet_eq]
    constructor
    · intro label_mem
      rcases Finset.mem_union.mp label_mem with root_mem | tail_mem
      · have bounds := Finset.mem_Icc.mp root_mem
        omega
      · rw [Finset.mem_map] at tail_mem
        obtain ⟨source, source_mem, source_eq⟩ := tail_mem
        have source_eq_index : source = index := by
          apply Fin.ext
          simp only [definition537PhysicalTailLabelEmbedding_apply] at source_eq
          omega
        simpa [source_eq_index] using source_mem
    · intro index_mem
      apply Finset.mem_union_right
      rw [Finset.mem_map]
      exact ⟨index, index_mem, rfl⟩
  exact {
    representative := retainedRepresentative
    error := relabeledError
    definition511_eq := definition511_eq
    tailSubset_eq := tailSubset_eq }

/-- Every paper-admissible exact-error tail subset has a genuine strict
retained placement whenever its Definition-5.11 class has physical support. -/
theorem definition538PhysicalActualErrorTailPlacementFiber_nonempty_of_support
    {parameters : Definition57Parameters} {ell s n : ℕ}
    (definition511Class : Definition511FError parameters ell s)
    (support : Definition511FErrorPhysicalSupport parameters ell s
      definition511Class)
    (nonroot_le :
      definition537Definition511FErrorParticleCount definition511Class - s ≤ n)
    (subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class) :
    Nonempty (Definition537PhysicalErrorTailPlacementFiber subset) :=
  ⟨(definition538PhysicalActualErrorSupportedTailPlacementAnchor
    definition511Class support nonroot_le subset).baseFiber⟩

end

end Boltzmann.HardSphere
