module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalTailPermutation
public import Boltzmann.HardSphere.Proposition512Equation537RetainedDefinition511Fibers

/-!
# Root-fixed carrier relabeling of strict equation-(5.26) fibers

This module separates the carrier part of actual-error normalization from
the still-unproved covariance of each strict pair operator.  It constructs
simultaneous retained/discarded physical-label transport on the literal
equation-(5.26) quotient, proves that it commutes with the pair-to-retained
projection, and then restricts the square to the genuine
discarded-complement fibers.

The orientation follows the normalization transport already used at
equations (5.37)--(5.38): the supplied tail permutation sends the arbitrary
placement to the normalized placement.  Its inverse therefore sends the
canonical complement fiber to the arbitrary complement fiber.

The generic zero-based root-fixed permutation and its one-based conjugate
agree exactly with the existing Definition-5.37 subset-specific
construction when specialized to its selected tail permutation.  The
natural-number extension used here is canonical outside the ambient
interval, whereas the older `Equiv.extendSubtype` may choose an arbitrary
complement equivalence there; only their ambient action is relevant.

Every result below is a pure carrier, quotient, or projection statement.
In particular, no covariance of an individual equation-(5.26) retained
operator is asserted or derived here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-- Extend an arbitrary zero-based tail permutation by the identity on the
root block.  This is only a carrier transport; no operator covariance is
asserted. -/
def definition510Equation526RootFixedAmbientTailPermutation
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (s + n)) :=
  finSumFinEquiv.symm |>.trans
    ((Equiv.refl (Fin s)).sumCongr tailPermutation) |>.trans
    finSumFinEquiv

private def definition538CarrierOneBasedRootFixedAmbientTailPermutation
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    Equiv.Perm (Definition46ParticleLabel (s + n)) :=
  (definition46ParticleLabelEquivFin (s + n)).trans
    ((definition510Equation526RootFixedAmbientTailPermutation
      s n tailPermutation).trans
      (definition46ParticleLabelEquivFin (s + n)).symm)

private def definition538CarrierNaturalRootFixedAmbientTailPermutation
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) : Equiv.Perm ℕ :=
  Equiv.Perm.subtypeCongr
    (definition538CarrierOneBasedRootFixedAmbientTailPermutation s n tailPermutation)
    (Equiv.refl {label : ℕ // label ∉ Finset.Icc 1 (s + n)})

@[simp]
theorem definition510Equation526RootFixedAmbientTailPermutation_symm
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    definition510Equation526RootFixedAmbientTailPermutation
        s n tailPermutation.symm =
      (definition510Equation526RootFixedAmbientTailPermutation
        s n tailPermutation).symm := by
  apply Equiv.ext
  intro index
  refine Fin.addCases ?_ ?_ index
  · intro root
    simp [definition510Equation526RootFixedAmbientTailPermutation]
  · intro tail
    simp [definition510Equation526RootFixedAmbientTailPermutation]

@[simp]
private theorem definition538CarrierOneBasedRootFixedAmbientTailPermutation_symm
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    definition538CarrierOneBasedRootFixedAmbientTailPermutation s n tailPermutation.symm =
      (definition538CarrierOneBasedRootFixedAmbientTailPermutation
        s n tailPermutation).symm := by
  apply Equiv.ext
  intro label
  apply (definition46ParticleLabelEquivFin (s + n)).injective
  simp [definition538CarrierOneBasedRootFixedAmbientTailPermutation]

@[simp]
private theorem definition538CarrierNaturalRootFixedAmbientTailPermutation_symm
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    definition538CarrierNaturalRootFixedAmbientTailPermutation s n tailPermutation.symm =
      (definition538CarrierNaturalRootFixedAmbientTailPermutation
        s n tailPermutation).symm := by
  simp [definition538CarrierNaturalRootFixedAmbientTailPermutation,
    Equiv.Perm.subtypeCongr.symm]

private def definition538CarrierRelabelPhysicalLabels
    (M : LabeledMolecule) (permutation : Equiv.Perm ℕ) : LabeledMolecule where
  data := M.data
  wellFormed := M.wellFormed
  labels := M.labels.postcompose permutation

private noncomputable def definition538CarrierRelabelPhysicalLabels_doubleIso
    (M : LabeledMolecule) (permutation : Equiv.Perm ℕ) :
    PhysicalLabeledMoleculeIso M
      (definition538CarrierRelabelPhysicalLabels
        (definition538CarrierRelabelPhysicalLabels M permutation) permutation.symm) := by
  let firstDataIso : MoleculeDataIso M.data
      (definition538CarrierRelabelPhysicalLabels M permutation).data :=
    MoleculeDataIso.refl M.data
  let secondDataIso : MoleculeDataIso
      (definition538CarrierRelabelPhysicalLabels M permutation).data
      (definition538CarrierRelabelPhysicalLabels
        (definition538CarrierRelabelPhysicalLabels M permutation) permutation.symm).data :=
    MoleculeDataIso.refl
      (definition538CarrierRelabelPhysicalLabels M permutation).data
  refine {
    dataIso := firstDataIso.trans secondDataIso
    label_map := fun line ↦ ?_ }
  rw [MoleculeDataIso.trans_incidenceIso_line_apply]
  have firstLine_eq (sourceLine : M.data.incidence.Line) :
      firstDataIso.incidenceIso.lineEquiv sourceLine = sourceLine := by
    change sourceLine = sourceLine
    rfl
  rw [firstLine_eq]
  have secondLine_eq
      (middleLine :
        (definition538CarrierRelabelPhysicalLabels M permutation).data.incidence.Line) :
      secondDataIso.incidenceIso.lineEquiv middleLine = middleLine := by
    change middleLine = middleLine
    rfl
  rw [secondLine_eq]
  change permutation.symm (permutation (M.labels line)) = M.labels line
  exact permutation.symm_apply_apply (M.labels line)

private theorem definition538CarrierRelabelPhysicalLabels_labelSet
    (M : LabeledMolecule) (permutation : Equiv.Perm ℕ) :
    (definition538CarrierRelabelPhysicalLabels M permutation).labels.labelSet =
      M.labels.labelSet.map permutation.toEmbedding := by
  ext label
  simp only [LineLabeling.mem_labelSet, Finset.mem_map]
  constructor
  · rintro ⟨line, label_eq⟩
    exact ⟨M.labels line, ⟨line, rfl⟩, label_eq⟩
  · rintro ⟨sourceLabel, ⟨line, line_eq⟩, source_eq⟩
    refine ⟨line, ?_⟩
    change permutation (M.labels line) = label
    change permutation sourceLabel = label at source_eq
    simpa [line_eq] using source_eq

@[simp]
theorem definition510Equation526RootFixedAmbientTailPermutation_castAdd
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) (root : Fin s) :
    definition510Equation526RootFixedAmbientTailPermutation
        s n tailPermutation
        (Fin.castAdd n root) =
      Fin.castAdd n root := by
  simp [definition510Equation526RootFixedAmbientTailPermutation]

/-- The root-fixed extension acts by the supplied permutation on the tail
block. -/
@[simp]
theorem definition510Equation526RootFixedAmbientTailPermutation_natAdd
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) (tail : Fin n) :
    definition510Equation526RootFixedAmbientTailPermutation
        s n tailPermutation (Fin.natAdd s tail) =
      Fin.natAdd s (tailPermutation tail) := by
  simp [definition510Equation526RootFixedAmbientTailPermutation]

/-- Exact bridge to the subset-selected equation-(5.37) carrier
permutation.  The statement holds for whatever tail permutation is
supplied; when it is the equation-(5.37) selection, that selection is the
increasing enumeration between the two subsets. -/
theorem
    definition510Equation526RootFixedAmbientTailPermutation_eq_definition537
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q) :
    definition510Equation526RootFixedAmbientTailPermutation s n
        (definition537TailSubsetPermutation first second) =
      definition537RootFixedTailSubsetPermutation s first second :=
  rfl

private theorem definition538CarrierNaturalRootFixedAmbientTailPermutation_fixes_root
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    {label : ℕ} (label_mem : label ∈ Finset.Icc 1 s) :
    definition538CarrierNaturalRootFixedAmbientTailPermutation s n tailPermutation label =
      label := by
  let root : Fin s := ⟨label - 1, by
    have bounds := Finset.mem_Icc.mp label_mem
    omega⟩
  let ambientLabel : Definition46ParticleLabel (s + n) := ⟨label, by
    have bounds := Finset.mem_Icc.mp label_mem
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
    have bounds := Finset.mem_Icc.mp label_mem
    omega
  calc
    definition538CarrierNaturalRootFixedAmbientTailPermutation s n tailPermutation label =
        (definition538CarrierOneBasedRootFixedAmbientTailPermutation
          s n tailPermutation ambientLabel).1 := by
      exact Equiv.Perm.subtypeCongr.left_apply
        (definition538CarrierOneBasedRootFixedAmbientTailPermutation
          s n tailPermutation)
        (Equiv.refl {label : ℕ // label ∉ Finset.Icc 1 (s + n)})
        ambientLabel.2
    _ = ambientLabel.1 := by
      rw [ambientLabel_eq]
      apply congrArg Subtype.val
      change
        (definition46ParticleLabelEquivFin (s + n)).symm
            (definition510Equation526RootFixedAmbientTailPermutation
              s n tailPermutation
              (definition46ParticleLabelEquivFin (s + n)
                ((definition46ParticleLabelEquivFin (s + n)).symm
                  (Fin.castAdd n root)))) =
          (definition46ParticleLabelEquivFin (s + n)).symm
            (Fin.castAdd n root)
      rw [(definition46ParticleLabelEquivFin (s + n)).apply_symm_apply,
        definition510Equation526RootFixedAmbientTailPermutation_castAdd]
    _ = label := rfl

private theorem definition538CarrierNaturalRootFixedAmbientTailPermutation_map_Icc
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    (Finset.Icc 1 (s + n)).map
        (definition538CarrierNaturalRootFixedAmbientTailPermutation
          s n tailPermutation).toEmbedding =
      Finset.Icc 1 (s + n) := by
  apply Finset.eq_of_subset_of_card_le
  · intro label label_mem
    rw [Finset.mem_map] at label_mem
    obtain ⟨source, source_mem, rfl⟩ := label_mem
    let sourceLabel : Definition46ParticleLabel (s + n) :=
      ⟨source, source_mem⟩
    have extended := Equiv.Perm.subtypeCongr.left_apply
      (definition538CarrierOneBasedRootFixedAmbientTailPermutation
        s n tailPermutation)
      (Equiv.refl {label : ℕ // label ∉ Finset.Icc 1 (s + n)})
      source_mem
    change definition538CarrierNaturalRootFixedAmbientTailPermutation
      s n tailPermutation source ∈ Finset.Icc 1 (s + n)
    unfold definition538CarrierNaturalRootFixedAmbientTailPermutation
    rw [extended]
    exact (definition538CarrierOneBasedRootFixedAmbientTailPermutation
      s n tailPermutation sourceLabel).2
  · rw [Finset.card_map]

private theorem definition538CarrierPhysicalExactIsFRepresentative_relabel
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : LabeledMolecule)
    (regular : Definition57PhysicalExactIsFRepresentative
      parameters ell s M)
    (permutation : Equiv.Perm ℕ)
    (fixesRoot : ∀ label, label ∈ Finset.Icc 1 s →
      permutation label = label) :
    Definition57PhysicalExactIsFRepresentative parameters ell s
      (definition538CarrierRelabelPhysicalLabels M permutation) := by
  rcases regular with ⟨⟨common, component_lt⟩, noLinks⟩
  rcases common with
    ⟨ell_positive, singleLayer, rootLabels, componentsRooted,
      clusterBounds, forest⟩
  refine ⟨⟨⟨ell_positive, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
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
      rw [fixesRoot (M.labels line) (by
        rw [← rootLabels]
        exact (LineLabeling.mem_rootLabelSet
          M.labels M.data.layers (M.labels line)).2 ⟨line, root, rfl⟩)] at label_eq
      exact label_eq
    · rintro ⟨line, root, label_eq⟩
      refine ⟨line, root, ?_⟩
      change permutation (M.labels line) = label
      rw [fixesRoot (M.labels line) (by
        rw [← rootLabels]
        exact (LineLabeling.mem_rootLabelSet
          M.labels M.data.layers (M.labels line)).2 ⟨line, root, rfl⟩),
        label_eq]
  · change ∀ component : Definition57ExactComponent M,
      Definition57ExactComponentContainsRoot M component
    exact componentsRooted
  · change Definition57ExactEveryClusterWithinBounds parameters M
    exact clusterBounds
  · change Definition57ExactClusterGraphIsForest M
    exact forest
  · change ∀ component : Definition57ExactComponent M,
      definition57ExactComponentClusterNumber M component < parameters.Lambda
    exact component_lt
  · change M.data.incidence.linkCount = 0
    exact noLinks

private theorem definition538CarrierPhysicalExactIsFErrorRepresentative_relabel
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : LabeledMolecule)
    (error : Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s M)
    (permutation : Equiv.Perm ℕ)
    (fixesRoot : ∀ label, label ∈ Finset.Icc 1 s →
      permutation label = label) :
    Definition57PhysicalExactIsFErrorRepresentative parameters ell s
      (definition538CarrierRelabelPhysicalLabels M permutation) := by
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
      rw [fixesRoot (M.labels line) (by
        rw [← rootLabels]
        exact (LineLabeling.mem_rootLabelSet
          M.labels M.data.layers (M.labels line)).2 ⟨line, root, rfl⟩)] at label_eq
      exact label_eq
    · rintro ⟨line, root, label_eq⟩
      refine ⟨line, root, ?_⟩
      change permutation (M.labels line) = label
      rw [fixesRoot (M.labels line) (by
        rw [← rootLabels]
        exact (LineLabeling.mem_rootLabelSet
          M.labels M.data.layers (M.labels line)).2 ⟨line, root, rfl⟩),
        label_eq]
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

private noncomputable def definition538CarrierRelabelPhysicalPairRepresentative
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (pair : Definition510Equation526PhysicalPairRepresentative
      (s + n) ell s parameters) :
    Definition510Equation526PhysicalPairRepresentative
      (s + n) ell s parameters := by
  let permutation := definition538CarrierNaturalRootFixedAmbientTailPermutation
    s n tailPermutation
  let retained := definition538CarrierRelabelPhysicalLabels pair.retained.1 permutation
  let discarded := definition538CarrierRelabelPhysicalLabels pair.discarded permutation
  have fixesRoot : ∀ label, label ∈ Finset.Icc 1 s →
      permutation label = label := by
    intro label label_mem
    exact definition538CarrierNaturalRootFixedAmbientTailPermutation_fixes_root
      s n tailPermutation label_mem
  have retainedPredicate :
      Definition57PhysicalExactIsFRepresentative parameters ell s retained ∨
        Definition57PhysicalExactIsFErrorRepresentative
          parameters ell s retained := by
    rcases pair.retained.2 with regular | error
    · exact Or.inl (definition538CarrierPhysicalExactIsFRepresentative_relabel
        pair.retained.1 regular permutation fixesRoot)
    · exact Or.inr (definition538CarrierPhysicalExactIsFErrorRepresentative_relabel
        pair.retained.1 error permutation fixesRoot)
  have retainedLabels_subset : retained.labels.labelSet ⊆
      Finset.Icc 1 (s + n) := by
    rw [definition538CarrierRelabelPhysicalLabels_labelSet]
    rw [← definition538CarrierNaturalRootFixedAmbientTailPermutation_map_Icc
      s n tailPermutation]
    exact (Finset.map_subset_map).2 pair.retainedLabels_subset
  have discardedLabels_eq : discarded.labels.labelSet =
      Finset.Icc 1 (s + n) \ retained.labels.labelSet := by
    rw [definition538CarrierRelabelPhysicalLabels_labelSet,
      pair.discardedLabels_eq, Finset.map_sdiff,
      definition538CarrierNaturalRootFixedAmbientTailPermutation_map_Icc,
      definition538CarrierRelabelPhysicalLabels_labelSet]
  exact {
    retained := ⟨retained, retainedPredicate⟩
    retainedLabels_subset := retainedLabels_subset
    discarded := discarded
    discarded_singleLayer := by
      change Definition57IsSingleLayerAt ell pair.discarded
      exact pair.discarded_singleLayer
    discarded_isCMolecule := by
      change pair.discarded.data.IsCMolecule
      exact pair.discarded_isCMolecule
    discarded_bounded := by
      change Definition57ExactEveryClusterWithinBounds parameters pair.discarded
      exact pair.discarded_bounded
    discardedLabels_eq := discardedLabels_eq
    discarded_linkCount_eq_zero := by
      change pair.discarded.data.incidence.linkCount = 0
      exact pair.discarded_linkCount_eq_zero }

private theorem definition538CarrierRelabelPhysicalPairRepresentative_equivalent
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    {first second : Definition510Equation526PhysicalPairRepresentative
      (s + n) ell s parameters}
    (equivalent : Definition510Equation526PhysicalPairEquivalent first second) :
    Definition510Equation526PhysicalPairEquivalent
      (definition538CarrierRelabelPhysicalPairRepresentative s n tailPermutation first)
      (definition538CarrierRelabelPhysicalPairRepresentative s n tailPermutation second) := by
  rcases equivalent with ⟨⟨retainedIso⟩, ⟨discardedIso⟩⟩
  constructor
  · refine ⟨{ dataIso := retainedIso.dataIso, label_map := ?_ }⟩
    intro line
    change definition538CarrierNaturalRootFixedAmbientTailPermutation s n tailPermutation
        (second.retained.1.labels
          (retainedIso.dataIso.incidenceIso.lineEquiv line)) =
      definition538CarrierNaturalRootFixedAmbientTailPermutation s n tailPermutation
        (first.retained.1.labels line)
    rw [retainedIso.label_map line]
  · refine ⟨{ dataIso := discardedIso.dataIso, label_map := ?_ }⟩
    intro line
    change definition538CarrierNaturalRootFixedAmbientTailPermutation s n tailPermutation
        (second.discarded.labels
          (discardedIso.dataIso.incidenceIso.lineEquiv line)) =
      definition538CarrierNaturalRootFixedAmbientTailPermutation s n tailPermutation
        (first.discarded.labels line)
    rw [discardedIso.label_map line]

private def definition538CarrierPhysicalPairClassRelabel
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    Definition510Equation526PhysicalPairClass (s + n) ell s parameters →
      Definition510Equation526PhysicalPairClass (s + n) ell s parameters :=
  Quotient.map
    (definition538CarrierRelabelPhysicalPairRepresentative s n tailPermutation)
    (fun {first second} equivalent ↦ by
      change Definition510Equation526PhysicalPairEquivalent first second
        at equivalent
      exact definition538CarrierRelabelPhysicalPairRepresentative_equivalent
        s n tailPermutation equivalent)

private theorem definition538CarrierPhysicalPairClassRelabel_inverse
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (pairClass : Definition510Equation526PhysicalPairClass
      (s + n) ell s parameters) :
    definition538CarrierPhysicalPairClassRelabel s n tailPermutation.symm
        (definition538CarrierPhysicalPairClassRelabel s n tailPermutation pairClass) =
      pairClass := by
  refine Quotient.inductionOn pairClass ?_
  intro pair
  apply Quotient.sound
  constructor
  · exact ⟨(definition538CarrierRelabelPhysicalLabels_doubleIso pair.retained.1
      (definition538CarrierNaturalRootFixedAmbientTailPermutation
        s n tailPermutation)).symm⟩
  · exact ⟨(definition538CarrierRelabelPhysicalLabels_doubleIso pair.discarded
      (definition538CarrierNaturalRootFixedAmbientTailPermutation
        s n tailPermutation)).symm⟩

private noncomputable def definition538CarrierPhysicalPairClassRelabelEquiv
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    Definition510Equation526PhysicalPairClass (s + n) ell s parameters ≃
      Definition510Equation526PhysicalPairClass (s + n) ell s parameters where
  toFun := definition538CarrierPhysicalPairClassRelabel s n tailPermutation
  invFun := definition538CarrierPhysicalPairClassRelabel s n tailPermutation.symm
  left_inv := definition538CarrierPhysicalPairClassRelabel_inverse s n tailPermutation
  right_inv := by
    intro pairClass
    simpa using definition538CarrierPhysicalPairClassRelabel_inverse
      s n tailPermutation.symm pairClass

private noncomputable def definition538CarrierRelabelPhysicalRetainedRepresentative
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      (s + n) ell s parameters) :
    Definition510Equation517PhysicalRetainedRepresentative
      (s + n) ell s parameters := by
  let permutation := definition538CarrierNaturalRootFixedAmbientTailPermutation
    s n tailPermutation
  let relabeled := definition538CarrierRelabelPhysicalLabels retained.1 permutation
  have fixesRoot : ∀ label, label ∈ Finset.Icc 1 s →
      permutation label = label := by
    intro label label_mem
    exact definition538CarrierNaturalRootFixedAmbientTailPermutation_fixes_root
      s n tailPermutation label_mem
  have predicate :
      Definition57PhysicalExactIsFRepresentative
          parameters ell s relabeled ∨
        Definition57PhysicalExactIsFErrorRepresentative
          parameters ell s relabeled := by
    rcases retained.2.1 with regular | error
    · exact Or.inl (definition538CarrierPhysicalExactIsFRepresentative_relabel
        retained.1 regular permutation fixesRoot)
    · exact Or.inr (definition538CarrierPhysicalExactIsFErrorRepresentative_relabel
        retained.1 error permutation fixesRoot)
  have labels_subset : relabeled.labels.labelSet ⊆
      Finset.Icc 1 (s + n) := by
    rw [definition538CarrierRelabelPhysicalLabels_labelSet]
    intro label label_mem
    have mapped_mem : label ∈
        (Finset.Icc 1 (s + n)).map permutation.toEmbedding :=
      (Finset.map_subset_map).2 retained.2.2 label_mem
    rw [definition538CarrierNaturalRootFixedAmbientTailPermutation_map_Icc
      s n tailPermutation] at mapped_mem
    exact mapped_mem
  exact ⟨relabeled, predicate, labels_subset⟩

private theorem definition538CarrierRelabelPhysicalRetainedRepresentative_equivalent
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    {first second : Definition510Equation517PhysicalRetainedRepresentative
      (s + n) ell s parameters}
    (equivalent :
      (definition510Equation517PhysicalRetainedRepresentativeSetoid
        (s + n) ell s parameters).r first second) :
    (definition510Equation517PhysicalRetainedRepresentativeSetoid
      (s + n) ell s parameters).r
        (definition538CarrierRelabelPhysicalRetainedRepresentative
          s n tailPermutation first)
        (definition538CarrierRelabelPhysicalRetainedRepresentative
          s n tailPermutation second) := by
  rcases equivalent with ⟨iso⟩
  refine ⟨{ dataIso := iso.dataIso, label_map := ?_ }⟩
  intro line
  change definition538CarrierNaturalRootFixedAmbientTailPermutation s n tailPermutation
      (second.1.labels
        (iso.dataIso.incidenceIso.lineEquiv line)) =
    definition538CarrierNaturalRootFixedAmbientTailPermutation s n tailPermutation
      (first.1.labels line)
  rw [iso.label_map line]

private def definition538CarrierPhysicalRetainedClassRelabel
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    Definition510Equation517PhysicalRetainedClass
        (s + n) ell s parameters →
      Definition510Equation517PhysicalRetainedClass
        (s + n) ell s parameters :=
  Quotient.map
    (definition538CarrierRelabelPhysicalRetainedRepresentative
      s n tailPermutation)
    (fun {first second} equivalent ↦ by
      exact definition538CarrierRelabelPhysicalRetainedRepresentative_equivalent
        s n tailPermutation equivalent)

private theorem definition538CarrierPhysicalRetainedClassRelabel_inverse
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (retainedClass : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    definition538CarrierPhysicalRetainedClassRelabel s n tailPermutation.symm
        (definition538CarrierPhysicalRetainedClassRelabel
          s n tailPermutation retainedClass) =
      retainedClass := by
  refine Quotient.inductionOn retainedClass ?_
  intro retained
  apply Quotient.sound
  exact ⟨(definition538CarrierRelabelPhysicalLabels_doubleIso retained.1
    (definition538CarrierNaturalRootFixedAmbientTailPermutation
      s n tailPermutation)).symm⟩

private noncomputable def definition538CarrierPhysicalRetainedClassRelabelEquiv
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    Definition510Equation517PhysicalRetainedClass
        (s + n) ell s parameters ≃
      Definition510Equation517PhysicalRetainedClass
        (s + n) ell s parameters where
  toFun := definition538CarrierPhysicalRetainedClassRelabel s n tailPermutation
  invFun := definition538CarrierPhysicalRetainedClassRelabel s n tailPermutation.symm
  left_inv := definition538CarrierPhysicalRetainedClassRelabel_inverse
    s n tailPermutation
  right_inv := by
    intro retainedClass
    simpa using definition538CarrierPhysicalRetainedClassRelabel_inverse
      s n tailPermutation.symm retainedClass

private theorem definition538CarrierPhysicalPairClassRelabel_projection
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (pairClass : Definition510Equation526PhysicalPairClass
      (s + n) ell s parameters) :
    definition510Equation517PhysicalPairClassToRetainedClass
        (definition538CarrierPhysicalPairClassRelabel
          s n tailPermutation pairClass) =
      definition538CarrierPhysicalRetainedClassRelabel s n tailPermutation
        (definition510Equation517PhysicalPairClassToRetainedClass
          pairClass) := by
  refine Quotient.inductionOn pairClass ?_
  intro pair
  apply Quotient.sound
  exact ⟨PhysicalLabeledMoleculeIso.refl
    (definition538CarrierRelabelPhysicalLabels pair.retained.1
      (definition538CarrierNaturalRootFixedAmbientTailPermutation
        s n tailPermutation))⟩

private theorem definition538CarrierPhysicalPairClassRelabel_isRegular
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (pairClass : Definition510Equation526PhysicalPairClass
      (s + n) ell s parameters)
    (regular : Definition510Equation526PhysicalPairClassIsRegular
      pairClass) :
    Definition510Equation526PhysicalPairClassIsRegular
      (definition538CarrierPhysicalPairClassRelabel
        s n tailPermutation pairClass) := by
  refine Quotient.inductionOn pairClass ?_ regular
  intro pair pairRegular
  exact definition538CarrierPhysicalExactIsFRepresentative_relabel
    pair.retained.1 pairRegular
    (definition538CarrierNaturalRootFixedAmbientTailPermutation s n tailPermutation)
    (fun _ label_mem ↦
      definition538CarrierNaturalRootFixedAmbientTailPermutation_fixes_root
        s n tailPermutation label_mem)

private theorem definition538CarrierPhysicalPairClassRelabel_isError
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (pairClass : Definition510Equation526PhysicalPairClass
      (s + n) ell s parameters)
    (error : Definition510Equation526PhysicalPairClassIsError pairClass) :
    Definition510Equation526PhysicalPairClassIsError
      (definition538CarrierPhysicalPairClassRelabel
        s n tailPermutation pairClass) := by
  refine Quotient.inductionOn pairClass ?_ error
  intro pair pairError
  exact definition538CarrierPhysicalExactIsFErrorRepresentative_relabel
    pair.retained.1 pairError
    (definition538CarrierNaturalRootFixedAmbientTailPermutation s n tailPermutation)
    (fun _ label_mem ↦
      definition538CarrierNaturalRootFixedAmbientTailPermutation_fixes_root
        s n tailPermutation label_mem)

private theorem definition538CarrierPhysicalRetainedClassRelabel_isRegular
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (retainedClass : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (regular : Definition510Equation517PhysicalRetainedClassIsRegular
      retainedClass) :
    Definition510Equation517PhysicalRetainedClassIsRegular
      (definition538CarrierPhysicalRetainedClassRelabel
        s n tailPermutation retainedClass) := by
  refine Quotient.inductionOn retainedClass ?_ regular
  intro retained retainedRegular
  exact definition538CarrierPhysicalExactIsFRepresentative_relabel
    retained.1 retainedRegular
    (definition538CarrierNaturalRootFixedAmbientTailPermutation s n tailPermutation)
    (fun _ label_mem ↦
      definition538CarrierNaturalRootFixedAmbientTailPermutation_fixes_root
        s n tailPermutation label_mem)

private theorem definition538CarrierPhysicalRetainedClassRelabel_isError
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (retainedClass : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (error : Definition510Equation517PhysicalRetainedClassIsError
      retainedClass) :
    Definition510Equation517PhysicalRetainedClassIsError
      (definition538CarrierPhysicalRetainedClassRelabel
        s n tailPermutation retainedClass) := by
  refine Quotient.inductionOn retainedClass ?_ error
  intro retained retainedError
  exact definition538CarrierPhysicalExactIsFErrorRepresentative_relabel
    retained.1 retainedError
    (definition538CarrierNaturalRootFixedAmbientTailPermutation s n tailPermutation)
    (fun _ label_mem ↦
      definition538CarrierNaturalRootFixedAmbientTailPermutation_fixes_root
        s n tailPermutation label_mem)

private noncomputable def definition538CarrierPhysicalRegularPairClassRelabelEquiv
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    Definition510Equation526PhysicalRegularPairClass
        (s + n) ell s parameters ≃
      Definition510Equation526PhysicalRegularPairClass
        (s + n) ell s parameters where
  toFun pair :=
    ⟨definition538CarrierPhysicalPairClassRelabel s n tailPermutation pair.1,
      definition538CarrierPhysicalPairClassRelabel_isRegular
        s n tailPermutation pair.1 pair.2⟩
  invFun pair :=
    ⟨definition538CarrierPhysicalPairClassRelabel s n tailPermutation.symm pair.1,
      definition538CarrierPhysicalPairClassRelabel_isRegular
        s n tailPermutation.symm pair.1 pair.2⟩
  left_inv pair := by
    apply Subtype.ext
    exact definition538CarrierPhysicalPairClassRelabel_inverse
      s n tailPermutation pair.1
  right_inv pair := by
    apply Subtype.ext
    simpa using definition538CarrierPhysicalPairClassRelabel_inverse
      s n tailPermutation.symm pair.1

private noncomputable def definition538CarrierPhysicalErrorPairClassRelabelEquiv
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    Definition510Equation526PhysicalErrorPairClass
        (s + n) ell s parameters ≃
      Definition510Equation526PhysicalErrorPairClass
        (s + n) ell s parameters where
  toFun pair :=
    ⟨definition538CarrierPhysicalPairClassRelabel s n tailPermutation pair.1,
      definition538CarrierPhysicalPairClassRelabel_isError
        s n tailPermutation pair.1 pair.2⟩
  invFun pair :=
    ⟨definition538CarrierPhysicalPairClassRelabel s n tailPermutation.symm pair.1,
      definition538CarrierPhysicalPairClassRelabel_isError
        s n tailPermutation.symm pair.1 pair.2⟩
  left_inv pair := by
    apply Subtype.ext
    exact definition538CarrierPhysicalPairClassRelabel_inverse
      s n tailPermutation pair.1
  right_inv pair := by
    apply Subtype.ext
    simpa using definition538CarrierPhysicalPairClassRelabel_inverse
      s n tailPermutation.symm pair.1

private noncomputable def definition538CarrierPhysicalRegularRetainedClassRelabelEquiv
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    Definition510Equation517PhysicalRegularRetainedClass
        (s + n) ell s parameters ≃
      Definition510Equation517PhysicalRegularRetainedClass
        (s + n) ell s parameters where
  toFun retained :=
    ⟨definition538CarrierPhysicalRetainedClassRelabel s n tailPermutation retained.1,
      definition538CarrierPhysicalRetainedClassRelabel_isRegular
        s n tailPermutation retained.1 retained.2⟩
  invFun retained :=
    ⟨definition538CarrierPhysicalRetainedClassRelabel s n tailPermutation.symm retained.1,
      definition538CarrierPhysicalRetainedClassRelabel_isRegular
        s n tailPermutation.symm retained.1 retained.2⟩
  left_inv retained := by
    apply Subtype.ext
    exact definition538CarrierPhysicalRetainedClassRelabel_inverse
      s n tailPermutation retained.1
  right_inv retained := by
    apply Subtype.ext
    simpa using definition538CarrierPhysicalRetainedClassRelabel_inverse
      s n tailPermutation.symm retained.1

private noncomputable def definition538CarrierPhysicalErrorRetainedClassRelabelEquiv
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    Definition510Equation517PhysicalErrorRetainedClass
        (s + n) ell s parameters ≃
      Definition510Equation517PhysicalErrorRetainedClass
        (s + n) ell s parameters where
  toFun retained :=
    ⟨definition538CarrierPhysicalRetainedClassRelabel s n tailPermutation retained.1,
      definition538CarrierPhysicalRetainedClassRelabel_isError
        s n tailPermutation retained.1 retained.2⟩
  invFun retained :=
    ⟨definition538CarrierPhysicalRetainedClassRelabel s n tailPermutation.symm retained.1,
      definition538CarrierPhysicalRetainedClassRelabel_isError
        s n tailPermutation.symm retained.1 retained.2⟩
  left_inv retained := by
    apply Subtype.ext
    exact definition538CarrierPhysicalRetainedClassRelabel_inverse
      s n tailPermutation retained.1
  right_inv retained := by
    apply Subtype.ext
    simpa using definition538CarrierPhysicalRetainedClassRelabel_inverse
      s n tailPermutation.symm retained.1

private theorem definition538CarrierPhysicalRegularPairClassRelabel_projection
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (pair : Definition510Equation526PhysicalRegularPairClass
      (s + n) ell s parameters) :
    definition510Equation517PhysicalRegularPairToRetainedClass
        (definition538CarrierPhysicalRegularPairClassRelabelEquiv
          s n tailPermutation pair) =
      definition538CarrierPhysicalRegularRetainedClassRelabelEquiv s n tailPermutation
        (definition510Equation517PhysicalRegularPairToRetainedClass pair) := by
  apply Subtype.ext
  exact definition538CarrierPhysicalPairClassRelabel_projection
    s n tailPermutation pair.1

private theorem definition538CarrierPhysicalErrorPairClassRelabel_projection
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (pair : Definition510Equation526PhysicalErrorPairClass
      (s + n) ell s parameters) :
    definition510Equation517PhysicalErrorPairToRetainedClass
        (definition538CarrierPhysicalErrorPairClassRelabelEquiv
          s n tailPermutation pair) =
      definition538CarrierPhysicalErrorRetainedClassRelabelEquiv s n tailPermutation
        (definition510Equation517PhysicalErrorPairToRetainedClass pair) := by
  apply Subtype.ext
  exact definition538CarrierPhysicalPairClassRelabel_projection
    s n tailPermutation pair.1

private noncomputable def
    definition538CarrierPhysicalRegularDiscardedComplementFiberRelabelEquiv
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      (s + n) ell s parameters) :
    Definition510Equation517PhysicalRegularDiscardedComplementFiber
        retained ≃
      Definition510Equation517PhysicalRegularDiscardedComplementFiber
        (definition538CarrierPhysicalRegularRetainedClassRelabelEquiv
          s n tailPermutation retained) where
  toFun fiber :=
    ⟨definition538CarrierPhysicalRegularPairClassRelabelEquiv
        s n tailPermutation fiber.1,
      (definition538CarrierPhysicalRegularPairClassRelabel_projection
        s n tailPermutation fiber.1).trans
        (congrArg
          (definition538CarrierPhysicalRegularRetainedClassRelabelEquiv
            s n tailPermutation)
          fiber.2)⟩
  invFun fiber :=
    ⟨(definition538CarrierPhysicalRegularPairClassRelabelEquiv
        s n tailPermutation).symm fiber.1, by
      calc
        definition510Equation517PhysicalRegularPairToRetainedClass
            ((definition538CarrierPhysicalRegularPairClassRelabelEquiv
              s n tailPermutation).symm fiber.1) =
            (definition538CarrierPhysicalRegularRetainedClassRelabelEquiv
              s n tailPermutation).symm
              (definition510Equation517PhysicalRegularPairToRetainedClass
                fiber.1) := by
          exact definition538CarrierPhysicalRegularPairClassRelabel_projection
            s n tailPermutation.symm fiber.1
        _ = (definition538CarrierPhysicalRegularRetainedClassRelabelEquiv
              s n tailPermutation).symm
              (definition538CarrierPhysicalRegularRetainedClassRelabelEquiv
                s n tailPermutation retained) :=
          congrArg
            (definition538CarrierPhysicalRegularRetainedClassRelabelEquiv
              s n tailPermutation).symm fiber.2
        _ = retained :=
          (definition538CarrierPhysicalRegularRetainedClassRelabelEquiv
            s n tailPermutation).symm_apply_apply retained⟩
  left_inv fiber := by
    apply Subtype.ext
    exact (definition538CarrierPhysicalRegularPairClassRelabelEquiv
      s n tailPermutation).left_inv fiber.1
  right_inv fiber := by
    apply Subtype.ext
    exact (definition538CarrierPhysicalRegularPairClassRelabelEquiv
      s n tailPermutation).right_inv fiber.1

private noncomputable def
    definition538CarrierPhysicalErrorDiscardedComplementFiberRelabelEquiv
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      (s + n) ell s parameters) :
    Definition510Equation517PhysicalErrorDiscardedComplementFiber
        retained ≃
      Definition510Equation517PhysicalErrorDiscardedComplementFiber
        (definition538CarrierPhysicalErrorRetainedClassRelabelEquiv
          s n tailPermutation retained) where
  toFun fiber :=
    ⟨definition538CarrierPhysicalErrorPairClassRelabelEquiv
        s n tailPermutation fiber.1,
      (definition538CarrierPhysicalErrorPairClassRelabel_projection
        s n tailPermutation fiber.1).trans
        (congrArg
          (definition538CarrierPhysicalErrorRetainedClassRelabelEquiv
            s n tailPermutation)
          fiber.2)⟩
  invFun fiber :=
    ⟨(definition538CarrierPhysicalErrorPairClassRelabelEquiv
        s n tailPermutation).symm fiber.1, by
      calc
        definition510Equation517PhysicalErrorPairToRetainedClass
            ((definition538CarrierPhysicalErrorPairClassRelabelEquiv
              s n tailPermutation).symm fiber.1) =
            (definition538CarrierPhysicalErrorRetainedClassRelabelEquiv
              s n tailPermutation).symm
              (definition510Equation517PhysicalErrorPairToRetainedClass
                fiber.1) := by
          exact definition538CarrierPhysicalErrorPairClassRelabel_projection
            s n tailPermutation.symm fiber.1
        _ = (definition538CarrierPhysicalErrorRetainedClassRelabelEquiv
              s n tailPermutation).symm
              (definition538CarrierPhysicalErrorRetainedClassRelabelEquiv
                s n tailPermutation retained) :=
          congrArg
            (definition538CarrierPhysicalErrorRetainedClassRelabelEquiv
              s n tailPermutation).symm fiber.2
        _ = retained :=
          (definition538CarrierPhysicalErrorRetainedClassRelabelEquiv
            s n tailPermutation).symm_apply_apply retained⟩
  left_inv fiber := by
    apply Subtype.ext
    exact (definition538CarrierPhysicalErrorPairClassRelabelEquiv
      s n tailPermutation).left_inv fiber.1
  right_inv fiber := by
    apply Subtype.ext
    exact (definition538CarrierPhysicalErrorPairClassRelabelEquiv
      s n tailPermutation).right_inv fiber.1

/-! ## Representative-free quotient characterizations -/

private theorem definition538CarrierPhysicalPairClassRelabel_eq_of_component_label_map
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (source target : Definition510Equation526PhysicalPairRepresentative
      (s + n) ell s parameters)
    (retainedDataIso : MoleculeDataIso
      source.retained.1.data target.retained.1.data)
    (discardedDataIso : MoleculeDataIso
      source.discarded.data target.discarded.data)
    (retainedLabelMap : ∀ line,
      target.retained.1.labels
          (retainedDataIso.incidenceIso.lineEquiv line) =
        definition538CarrierNaturalRootFixedAmbientTailPermutation
          s n tailPermutation (source.retained.1.labels line))
    (discardedLabelMap : ∀ line,
      target.discarded.labels
          (discardedDataIso.incidenceIso.lineEquiv line) =
        definition538CarrierNaturalRootFixedAmbientTailPermutation
          s n tailPermutation (source.discarded.labels line)) :
    definition538CarrierPhysicalPairClassRelabel s n tailPermutation
        (definition510Equation526PhysicalPairClass source) =
      definition510Equation526PhysicalPairClass target := by
  apply Quotient.sound
  constructor
  · exact ⟨{
      dataIso := retainedDataIso
      label_map := retainedLabelMap }⟩
  · exact ⟨{
      dataIso := discardedDataIso
      label_map := discardedLabelMap }⟩

private theorem definition538CarrierPhysicalRetainedClassRelabel_eq_of_component_label_map
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (source target : Definition510Equation517PhysicalRetainedRepresentative
      (s + n) ell s parameters)
    (dataIso : MoleculeDataIso source.1.data target.1.data)
    (labelMap : ∀ line,
      target.1.labels (dataIso.incidenceIso.lineEquiv line) =
        definition538CarrierNaturalRootFixedAmbientTailPermutation
          s n tailPermutation (source.1.labels line)) :
    definition538CarrierPhysicalRetainedClassRelabel s n tailPermutation
        (definition510Equation517PhysicalRetainedClass source) =
      definition510Equation517PhysicalRetainedClass target := by
  apply Quotient.sound
  exact ⟨{
    dataIso := dataIso
    label_map := labelMap }⟩

/-! ## Minimal quotient-level public API -/

/-- Conjugate the generic zero-based root-fixed permutation to the paper's
one-based ambient particle-label carrier. -/
def definition510Equation526OneBasedRootFixedAmbientTailPermutation
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    Equiv.Perm (Definition46ParticleLabel (s + n)) :=
  definition538CarrierOneBasedRootFixedAmbientTailPermutation s n tailPermutation

/-- Extend the one-based ambient permutation to all natural labels by the
identity outside `[1,s+n]`.  Only the ambient interval enters the quotient
transport below.  The older subset-specific normalization uses
`Equiv.extendSubtype`, whose action outside the ambient interval is an
arbitrary complement equivalence, so no false global equality of the two
natural-number permutations is asserted; the exact zero- and one-based
bridges are the relevant statements. -/
def definition510Equation526NaturalRootFixedAmbientTailPermutation
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) : Equiv.Perm ℕ :=
  definition538CarrierNaturalRootFixedAmbientTailPermutation s n tailPermutation

@[simp]
theorem definition510Equation526NaturalRootFixedAmbientTailPermutation_symm
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    definition510Equation526NaturalRootFixedAmbientTailPermutation
        s n tailPermutation.symm =
      (definition510Equation526NaturalRootFixedAmbientTailPermutation
        s n tailPermutation).symm :=
  definition538CarrierNaturalRootFixedAmbientTailPermutation_symm
    s n tailPermutation

/-- The one-based specialization agrees definitionally with the existing
equation-(5.37) subset-specific construction. -/
theorem
    definition510Equation526OneBasedRootFixedAmbientTailPermutation_eq_definition537
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q) :
    definition510Equation526OneBasedRootFixedAmbientTailPermutation s n
        (definition537TailSubsetPermutation first second) =
      definition537OneBasedRootFixedTailSubsetPermutation
        s first second :=
  rfl

/-- Simultaneous root-fixed relabeling of a strict regular pair class. -/
noncomputable def definition510Equation526PhysicalRegularPairClassRelabelEquiv
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    Definition510Equation526PhysicalRegularPairClass
        (s + n) ell s parameters ≃
      Definition510Equation526PhysicalRegularPairClass
        (s + n) ell s parameters :=
  definition538CarrierPhysicalRegularPairClassRelabelEquiv s n tailPermutation

/-- Simultaneous root-fixed relabeling of a strict exact-error pair class. -/
noncomputable def definition510Equation526PhysicalErrorPairClassRelabelEquiv
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    Definition510Equation526PhysicalErrorPairClass
        (s + n) ell s parameters ≃
      Definition510Equation526PhysicalErrorPairClass
        (s + n) ell s parameters :=
  definition538CarrierPhysicalErrorPairClassRelabelEquiv s n tailPermutation

/-- Root-fixed relabeling of a strict regular retained class. -/
noncomputable def
    definition510Equation517PhysicalRegularRetainedClassRelabelEquiv
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    Definition510Equation517PhysicalRegularRetainedClass
        (s + n) ell s parameters ≃
      Definition510Equation517PhysicalRegularRetainedClass
        (s + n) ell s parameters :=
  definition538CarrierPhysicalRegularRetainedClassRelabelEquiv s n tailPermutation

/-- Root-fixed relabeling of a strict exact-error retained class. -/
noncomputable def
    definition510Equation517PhysicalErrorRetainedClassRelabelEquiv
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    Definition510Equation517PhysicalErrorRetainedClass
        (s + n) ell s parameters ≃
      Definition510Equation517PhysicalErrorRetainedClass
        (s + n) ell s parameters :=
  definition538CarrierPhysicalErrorRetainedClassRelabelEquiv s n tailPermutation

/-- Characterize the relabeled regular pair class by public component data
isomorphisms and their complete transformed physical-label laws.  No raw
relabeling representative is exposed. -/
theorem
    definition510Equation526PhysicalRegularPairClassRelabelEquiv_eq_of_component_label_map
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (source target : Definition510Equation526PhysicalRegularPairRepresentative
      (s + n) ell s parameters)
    (retainedDataIso : MoleculeDataIso
      source.1.retained.1.data target.1.retained.1.data)
    (discardedDataIso : MoleculeDataIso
      source.1.discarded.data target.1.discarded.data)
    (retainedLabelMap : ∀ line,
      target.1.retained.1.labels
          (retainedDataIso.incidenceIso.lineEquiv line) =
        definition510Equation526NaturalRootFixedAmbientTailPermutation
          s n tailPermutation (source.1.retained.1.labels line))
    (discardedLabelMap : ∀ line,
      target.1.discarded.labels
          (discardedDataIso.incidenceIso.lineEquiv line) =
        definition510Equation526NaturalRootFixedAmbientTailPermutation
          s n tailPermutation (source.1.discarded.labels line)) :
    definition510Equation526PhysicalRegularPairClassRelabelEquiv
        s n tailPermutation
        ⟨definition510Equation526PhysicalPairClass source.1, source.2⟩ =
      ⟨definition510Equation526PhysicalPairClass target.1, target.2⟩ := by
  apply Subtype.ext
  exact definition538CarrierPhysicalPairClassRelabel_eq_of_component_label_map
    s n tailPermutation source.1 target.1 retainedDataIso discardedDataIso
    (by
      intro line
      simpa [definition510Equation526NaturalRootFixedAmbientTailPermutation]
        using retainedLabelMap line)
    (by
      intro line
      simpa [definition510Equation526NaturalRootFixedAmbientTailPermutation]
        using discardedLabelMap line)

/-- Characterize the relabeled exact-error pair class by public component
data isomorphisms and their complete transformed physical-label laws. -/
theorem
    definition510Equation526PhysicalErrorPairClassRelabelEquiv_eq_of_component_label_map
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (source target : Definition510Equation526PhysicalErrorPairRepresentative
      (s + n) ell s parameters)
    (retainedDataIso : MoleculeDataIso
      source.1.retained.1.data target.1.retained.1.data)
    (discardedDataIso : MoleculeDataIso
      source.1.discarded.data target.1.discarded.data)
    (retainedLabelMap : ∀ line,
      target.1.retained.1.labels
          (retainedDataIso.incidenceIso.lineEquiv line) =
        definition510Equation526NaturalRootFixedAmbientTailPermutation
          s n tailPermutation (source.1.retained.1.labels line))
    (discardedLabelMap : ∀ line,
      target.1.discarded.labels
          (discardedDataIso.incidenceIso.lineEquiv line) =
        definition510Equation526NaturalRootFixedAmbientTailPermutation
          s n tailPermutation (source.1.discarded.labels line)) :
    definition510Equation526PhysicalErrorPairClassRelabelEquiv
        s n tailPermutation
        ⟨definition510Equation526PhysicalPairClass source.1, source.2⟩ =
      ⟨definition510Equation526PhysicalPairClass target.1, target.2⟩ := by
  apply Subtype.ext
  exact definition538CarrierPhysicalPairClassRelabel_eq_of_component_label_map
    s n tailPermutation source.1 target.1 retainedDataIso discardedDataIso
    (by
      intro line
      simpa [definition510Equation526NaturalRootFixedAmbientTailPermutation]
        using retainedLabelMap line)
    (by
      intro line
      simpa [definition510Equation526NaturalRootFixedAmbientTailPermutation]
        using discardedLabelMap line)

/-- Characterize the relabeled regular retained class from a public data
isomorphism and its complete transformed physical-label law. -/
theorem
    definition510Equation517PhysicalRegularRetainedClassRelabelEquiv_eq_of_component_label_map
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (source target :
      Definition510Equation517PhysicalRegularRetainedRepresentative
        (s + n) ell s parameters)
    (dataIso : MoleculeDataIso source.1.1.data target.1.1.data)
    (labelMap : ∀ line,
      target.1.1.labels (dataIso.incidenceIso.lineEquiv line) =
        definition510Equation526NaturalRootFixedAmbientTailPermutation
          s n tailPermutation (source.1.1.labels line)) :
    definition510Equation517PhysicalRegularRetainedClassRelabelEquiv
        s n tailPermutation
        ⟨definition510Equation517PhysicalRetainedClass source.1, source.2⟩ =
      ⟨definition510Equation517PhysicalRetainedClass target.1, target.2⟩ := by
  apply Subtype.ext
  exact definition538CarrierPhysicalRetainedClassRelabel_eq_of_component_label_map
    s n tailPermutation source.1 target.1 dataIso (by
      intro line
      simpa [definition510Equation526NaturalRootFixedAmbientTailPermutation]
        using labelMap line)

/-- Characterize the relabeled exact-error retained class from a public
data isomorphism and its complete transformed physical-label law. -/
theorem
    definition510Equation517PhysicalErrorRetainedClassRelabelEquiv_eq_of_component_label_map
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (source target :
      Definition510Equation517PhysicalErrorRetainedRepresentative
        (s + n) ell s parameters)
    (dataIso : MoleculeDataIso source.1.1.data target.1.1.data)
    (labelMap : ∀ line,
      target.1.1.labels (dataIso.incidenceIso.lineEquiv line) =
        definition510Equation526NaturalRootFixedAmbientTailPermutation
          s n tailPermutation (source.1.1.labels line)) :
    definition510Equation517PhysicalErrorRetainedClassRelabelEquiv
        s n tailPermutation
        ⟨definition510Equation517PhysicalRetainedClass source.1, source.2⟩ =
      ⟨definition510Equation517PhysicalRetainedClass target.1, target.2⟩ := by
  apply Subtype.ext
  exact definition538CarrierPhysicalRetainedClassRelabel_eq_of_component_label_map
    s n tailPermutation source.1 target.1 dataIso (by
      intro line
      simpa [definition510Equation526NaturalRootFixedAmbientTailPermutation]
        using labelMap line)

/-- The regular pair-to-retained projection commutes with root-fixed
physical-label relabeling. -/
theorem definition510Equation517PhysicalRegularPairClassRelabel_projection
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (pair : Definition510Equation526PhysicalRegularPairClass
      (s + n) ell s parameters) :
    definition510Equation517PhysicalRegularPairToRetainedClass
        (definition510Equation526PhysicalRegularPairClassRelabelEquiv
          s n tailPermutation pair) =
      definition510Equation517PhysicalRegularRetainedClassRelabelEquiv
        s n tailPermutation
        (definition510Equation517PhysicalRegularPairToRetainedClass pair) :=
  definition538CarrierPhysicalRegularPairClassRelabel_projection
    s n tailPermutation pair

/-- The exact-error pair-to-retained projection commutes with root-fixed
physical-label relabeling. -/
theorem definition510Equation517PhysicalErrorPairClassRelabel_projection
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (pair : Definition510Equation526PhysicalErrorPairClass
      (s + n) ell s parameters) :
    definition510Equation517PhysicalErrorPairToRetainedClass
        (definition510Equation526PhysicalErrorPairClassRelabelEquiv
          s n tailPermutation pair) =
      definition510Equation517PhysicalErrorRetainedClassRelabelEquiv
        s n tailPermutation
        (definition510Equation517PhysicalErrorPairToRetainedClass pair) :=
  definition538CarrierPhysicalErrorPairClassRelabel_projection
    s n tailPermutation pair

/-- Root-fixed relabeling restricts to the genuine regular
discarded-complement fiber. -/
noncomputable def
    definition510Equation517PhysicalRegularDiscardedComplementFiberRelabelEquiv
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      (s + n) ell s parameters) :
    Definition510Equation517PhysicalRegularDiscardedComplementFiber
        retained ≃
      Definition510Equation517PhysicalRegularDiscardedComplementFiber
        (definition510Equation517PhysicalRegularRetainedClassRelabelEquiv
          s n tailPermutation retained) :=
  definition538CarrierPhysicalRegularDiscardedComplementFiberRelabelEquiv
    s n tailPermutation retained

/-- Root-fixed relabeling restricts to the genuine exact-error
discarded-complement fiber. -/
noncomputable def
    definition510Equation517PhysicalErrorDiscardedComplementFiberRelabelEquiv
    {ell : ℕ} {parameters : Definition57Parameters}
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      (s + n) ell s parameters) :
    Definition510Equation517PhysicalErrorDiscardedComplementFiber
        retained ≃
      Definition510Equation517PhysicalErrorDiscardedComplementFiber
        (definition510Equation517PhysicalErrorRetainedClassRelabelEquiv
          s n tailPermutation retained) :=
  definition538CarrierPhysicalErrorDiscardedComplementFiberRelabelEquiv
    s n tailPermutation retained

end

end Boltzmann.HardSphere
