module

public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailFibers
public import Boltzmann.HardSphere.Remark513Definition511SubtypeAverage

/-!
# Residual physical-label normalization after equation (5.37)

After the retained nonroot label set has been fixed, the remaining fiber in
`Proposition512Equation537Definition511TailFibers` records the assignment of
those labels to the nonroot particle lines, modulo strict physical molecule
isomorphism.  On one fixed molecule carrier, these assignments are
parametrized by the root-fixing permutation group and therefore form a
factorial family.

This file relates the two objects exactly.  An anchored physical
representative determines a canonical map from its finite nonroot
permutation family onto the honest residual tail-placement fiber.  The map is
surjective: a representative of any point of the residual fiber can be
pulled back along its Definition-3.3 molecule isomorphism to a labeling on
the anchored carrier.  Its kernel is precisely the possible identification
caused by strict physical molecule isomorphisms.  Consequently, the residual
fiber is canonically the kernel quotient of the factorial family and its
cardinality is at most the printed factorial.

Equality with the factorial requires injectivity of this concrete map.  That
faithfulness condition is exposed explicitly rather than inferred from the
current molecule axioms, which do not exclude nontrivial automorphisms.  Under
faithfulness, exact `tsum` reindexing and a constant-orbit sum collapse are
proved.  No concrete equation-(5.36) operator covariance, tail-subset
transport, integral interchange, or Proposition-5.12 recurrence is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-! ## Label-set reconstruction from a physical tail subset -/

/-- On the strict physical retained quotient, the root interval is fixed.
Hence equality of the nonroot tail subsets determines equality of the full
physical label sets. -/
theorem definition537PhysicalRetainedLabelSet_eq_of_nonrootTailSubset_eq
    {ell s n : ℕ} {parameters : Definition57Parameters}
    {first second : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters}
    (tail_eq : definition537PhysicalNonrootTailSubset first =
      definition537PhysicalNonrootTailSubset second) :
    definition537PhysicalRetainedLabelSet first =
      definition537PhysicalRetainedLabelSet second := by
  have mapped_eq := congrArg
    (fun subset : Finset (Fin n) =>
      subset.map (definition537PhysicalTailLabelEmbedding s n)) tail_eq
  rw [definition537PhysicalNonrootTailSubset_map_eq_sdiff,
    definition537PhysicalNonrootTailSubset_map_eq_sdiff] at mapped_eq
  calc
    definition537PhysicalRetainedLabelSet first =
        Finset.Icc 1 s ∪
          (definition537PhysicalRetainedLabelSet first \ Finset.Icc 1 s) :=
      (Finset.union_sdiff_of_subset
        (definition537_Icc_subset_physicalRetainedLabelSet first)).symm
    _ = Finset.Icc 1 s ∪
          (definition537PhysicalRetainedLabelSet second \ Finset.Icc 1 s) := by
      rw [mapped_eq]
    _ = definition537PhysicalRetainedLabelSet second :=
      Finset.union_sdiff_of_subset
        (definition537_Icc_subset_physicalRetainedLabelSet second)

/-! ## A labeling pulled back along a Definition-3.3 isomorphism -/

/-- Pull the target labels of a Definition-3.3 isomorphism back to its source
molecule-data carrier. -/
def definition537PullbackLabeling
    {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target) :
    LineLabeling source.data.incidence ℕ where
  toEmbedding := iso.dataIso.incidenceIso.lineEquiv.toEmbedding.trans
    target.labels.toEmbedding

@[simp]
theorem definition537PullbackLabeling_apply
    {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target)
    (line : source.data.incidence.Line) :
    definition537PullbackLabeling iso line =
      target.labels (iso.dataIso.incidenceIso.lineEquiv line) :=
  rfl

/-- Pullback preserves the complete finite label set. -/
theorem definition537PullbackLabeling_labelSet
    {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target) :
    (definition537PullbackLabeling iso).labelSet =
      target.labels.labelSet := by
  ext label
  simp only [LineLabeling.mem_labelSet,
    definition537PullbackLabeling_apply]
  constructor
  · rintro ⟨line, rfl⟩
    exact ⟨iso.dataIso.incidenceIso.lineEquiv line, rfl⟩
  · rintro ⟨line, rfl⟩
    exact ⟨iso.dataIso.incidenceIso.lineEquiv.symm line, by simp⟩

/-- The pulled-back labeling agrees with the source labeling on every root
line, exactly as required by the fixed-carrier permutation family. -/
theorem definition537PullbackLabeling_rootEquivalent
    {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target) :
    RootEquivalent source.data.layers source.labels
      (definition537PullbackLabeling iso) := by
  intro line root
  exact (iso.rootLabel_map line root).symm

/-! ## Regular residual fibers -/

/-- A raw regular physical representative anchored over one specified
Definition-5.11 class and one specified admissible tail subset. -/
structure Definition537PhysicalRegularTailPlacementAnchor
    {parameters : Definition57Parameters} {ell s n : ℕ}
    (definition511Class : Definition511F parameters ell s)
    (subset :
      Definition537PhysicalRegularAdmissibleTailSubset n
        definition511Class) where
  representative : Definition510Equation517PhysicalRetainedRepresentative
    (s + n) ell s parameters
  regular : Definition57PhysicalExactIsFRepresentative
    parameters ell s representative.1
  definition511_eq :
    definition510Equation517PhysicalRegularRetainedClassToDefinition511F
        ⟨definition510Equation517PhysicalRetainedClass representative,
          regular⟩ =
      definition511Class
  tailSubset_eq :
    definition537PhysicalNonrootTailSubset
        (definition510Equation517PhysicalRetainedClass representative) =
      subset.1

namespace Definition537PhysicalRegularTailPlacementAnchor

variable {parameters : Definition57Parameters} {ell s n : ℕ}
  {definition511Class : Definition511F parameters ell s}
  {subset : Definition537PhysicalRegularAdmissibleTailSubset n
    definition511Class}

/-- The residual-fiber point represented by the anchor itself. -/
def baseFiber
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset) :
    Definition537PhysicalRegularTailPlacementFiber subset :=
  ⟨⟨⟨definition510Equation517PhysicalRetainedClass
          anchor.representative,
        anchor.regular⟩,
      anchor.definition511_eq⟩,
    Subtype.ext anchor.tailSubset_eq⟩

/-- Relabel the anchor by one root-fixing nonroot permutation while retaining
the physical regular predicate and ambient label bound. -/
def relabeledRepresentative
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    Definition510Equation517PhysicalRetainedRepresentative
      (s + n) ell s parameters := by
  let exact : Definition57ExactF parameters ell s :=
    ⟨anchor.representative.1, anchor.regular.1⟩
  let relabeled := definition57ExactFRelabelByNonrootPermutation
    parameters ell s exact permutation
  refine ⟨relabeled.1, ⟨Or.inl ⟨relabeled.2, ?_⟩, ?_⟩⟩
  · exact anchor.regular.2
  · change (anchor.representative.1.relabelByNonrootPermutation
      permutation).labels.labelSet ⊆ Finset.Icc 1 (s + n)
    rw [relabelByNonrootPermutation_labelSet]
    exact anchor.representative.2.2

@[simp]
theorem relabeledRepresentative_val
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    (anchor.relabeledRepresentative permutation).1 =
      anchor.representative.1.relabelByNonrootPermutation permutation :=
  rfl

/-- The relabeled anchor remains in the physical regular branch. -/
theorem relabeledRepresentative_regular
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    Definition57PhysicalExactIsFRepresentative parameters ell s
      (anchor.relabeledRepresentative permutation).1 := by
  let exact : Definition57ExactF parameters ell s :=
    ⟨anchor.representative.1, anchor.regular.1⟩
  exact ⟨(definition57ExactFRelabelByNonrootPermutation
    parameters ell s exact permutation).2, anchor.regular.2⟩

/-- The fixed-carrier nonroot permutation family maps canonically to the
honest residual placement fiber. -/
def permutationToFiber
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    Definition537PhysicalRegularTailPlacementFiber subset := by
  let relabeled := anchor.relabeledRepresentative permutation
  have relabeledRegular : Definition57PhysicalExactIsFRepresentative
      parameters ell s relabeled.1 :=
    anchor.relabeledRepresentative_regular permutation
  have class_eq :
      definition510Equation517PhysicalRegularRetainedClassToDefinition511F
          ⟨definition510Equation517PhysicalRetainedClass relabeled,
            relabeledRegular⟩ =
        definition511Class := by
    calc
      definition510Equation517PhysicalRegularRetainedClassToDefinition511F
          ⟨definition510Equation517PhysicalRetainedClass relabeled,
            relabeledRegular⟩ =
          definition511FClass parameters ell s
            ⟨relabeled.1, relabeledRegular.1⟩ := by
        rw [definition510Equation517PhysicalRegularRetainedClassToDefinition511F_mk]
      _ = definition511FClass parameters ell s
          ⟨anchor.representative.1, anchor.regular.1⟩ := by
        apply (definition511FClass_eq_iff parameters ell s _ _).2
        exact ⟨(anchor.representative.1
          |>.relabelByNonrootPermutationIso permutation).symm⟩
      _ = definition511Class := by
        simpa only [
          definition510Equation517PhysicalRegularRetainedClassToDefinition511F_mk]
          using anchor.definition511_eq
  let fiber :
      Definition510Equation517PhysicalRegularRetainedDefinition511Fiber
        (N := s + n) definition511Class :=
    ⟨⟨definition510Equation517PhysicalRetainedClass relabeled,
        relabeledRegular⟩,
      class_eq⟩
  refine ⟨fiber, ?_⟩
  apply Subtype.ext
  change definition537PhysicalNonrootTailSubset
      (definition510Equation517PhysicalRetainedClass relabeled) = subset.1
  calc
    definition537PhysicalNonrootTailSubset
        (definition510Equation517PhysicalRetainedClass relabeled) =
      definition537PhysicalNonrootTailSubset
        (definition510Equation517PhysicalRetainedClass
          anchor.representative) := by
      ext index
      simp only [definition537_mem_physicalNonrootTailSubset_iff]
      change s + 1 + index.1 ∈
          (anchor.representative.1.relabelByNonrootPermutation
            permutation).labels.labelSet ↔
        s + 1 + index.1 ∈ anchor.representative.1.labels.labelSet
      rw [relabelByNonrootPermutation_labelSet]
    _ = subset.1 := anchor.tailSubset_eq

@[simp]
theorem permutationToFiber_one
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset) :
    anchor.permutationToFiber
        (1 : NonrootLinePermutation anchor.representative.1) =
      anchor.baseFiber := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  rfl

/-- Choose a raw anchored representative from any existing point of the
regular residual fiber.  Thus an anchor adds no existence assumption beyond
nonemptiness of that fiber. -/
noncomputable def ofFiber
    (fiber : Definition537PhysicalRegularTailPlacementFiber subset) :
    Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset := by
  let targetClass : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters := fiber.1.1.1
  let representative : Definition510Equation517PhysicalRetainedRepresentative
      (s + n) ell s parameters := Quotient.out targetClass
  have class_eq :
      definition510Equation517PhysicalRetainedClass representative =
        targetClass := Quotient.out_eq targetClass
  have regular : Definition57PhysicalExactIsFRepresentative
      parameters ell s representative.1 := by
    have retainedRegular := fiber.1.1.2
    change Definition510Equation517PhysicalRetainedClassIsRegular
      targetClass at retainedRegular
    rw [← class_eq] at retainedRegular
    exact retainedRegular
  refine {
    representative := representative
    regular := regular
    definition511_eq := ?_
    tailSubset_eq := ?_ }
  · calc
      definition510Equation517PhysicalRegularRetainedClassToDefinition511F
          ⟨definition510Equation517PhysicalRetainedClass representative,
            regular⟩ =
          definition510Equation517PhysicalRegularRetainedClassToDefinition511F
            fiber.1.1 := by
        congr 1
        exact Subtype.ext class_eq
      _ = definition511Class := fiber.1.2
  · calc
      definition537PhysicalNonrootTailSubset
          (definition510Equation517PhysicalRetainedClass representative) =
          definition537PhysicalNonrootTailSubset targetClass := by
        rw [class_eq]
      _ = subset.1 := congrArg Subtype.val fiber.2

/-- Choosing an anchor from a residual point and then taking its base class
recovers that point. -/
@[simp]
theorem baseFiber_ofFiber
    (fiber : Definition537PhysicalRegularTailPlacementFiber subset) :
    (ofFiber fiber).baseFiber = fiber := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact Quotient.out_eq fiber.1.1.1

/-- Anchors exist exactly when the honest regular residual fiber is
nonempty. -/
theorem nonempty_anchor_iff :
    Nonempty (Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset) ↔
      Nonempty (Definition537PhysicalRegularTailPlacementFiber subset) := by
  constructor
  · rintro ⟨anchor⟩
    exact ⟨anchor.baseFiber⟩
  · rintro ⟨fiber⟩
    exact ⟨ofFiber fiber⟩

/-- Every strict residual placement class is represented by a root-fixing
nonroot relabeling of the anchor.  The proof pulls the target labeling back
along the Definition-3.3 isomorphism supplied by equality of the two
Definition-5.11 classes. -/
theorem permutationToFiber_surjective
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset) :
    Function.Surjective anchor.permutationToFiber := by
  intro targetFiber
  let targetClass : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters := targetFiber.1.1.1
  let targetRepresentative :
      Definition510Equation517PhysicalRetainedRepresentative
        (s + n) ell s parameters :=
    Quotient.out targetClass
  have targetClass_eq :
      definition510Equation517PhysicalRetainedClass targetRepresentative =
        targetClass :=
    Quotient.out_eq targetClass
  have targetRegular : Definition57PhysicalExactIsFRepresentative
      parameters ell s targetRepresentative.1 := by
    have regular := targetFiber.1.1.2
    change Definition510Equation517PhysicalRetainedClassIsRegular
      targetClass at regular
    rw [← targetClass_eq] at regular
    exact regular
  let targetExact : Definition57ExactF parameters ell s :=
    ⟨targetRepresentative.1, targetRegular.1⟩
  let anchorExact : Definition57ExactF parameters ell s :=
    ⟨anchor.representative.1, anchor.regular.1⟩
  have targetDefinition511_eq :
      definition511FClass parameters ell s targetExact =
        definition511Class := by
    calc
      definition511FClass parameters ell s targetExact =
          definition510Equation517PhysicalRegularRetainedClassToDefinition511F
            ⟨definition510Equation517PhysicalRetainedClass
                targetRepresentative,
              targetRegular⟩ := by
        rw [definition510Equation517PhysicalRegularRetainedClassToDefinition511F_mk]
      _ = definition510Equation517PhysicalRegularRetainedClassToDefinition511F
          targetFiber.1.1 := by
        congr 1
        exact Subtype.ext targetClass_eq
      _ = definition511Class := targetFiber.1.2
  have anchorDefinition511_eq :
      definition511FClass parameters ell s anchorExact =
        definition511Class := by
    simpa only [anchorExact,
      definition510Equation517PhysicalRegularRetainedClassToDefinition511F_mk]
      using anchor.definition511_eq
  obtain ⟨iso⟩ : LabeledMoleculeEquivalent anchorExact.1 targetExact.1 :=
    (definition511FClass_eq_iff parameters ell s
      anchorExact targetExact).mp
      (anchorDefinition511_eq.trans targetDefinition511_eq.symm)
  have targetTail_eq :
      definition537PhysicalNonrootTailSubset targetClass = subset.1 := by
    have projected := congrArg Subtype.val targetFiber.2
    exact projected
  have anchorTargetTail_eq :
      definition537PhysicalNonrootTailSubset
          (definition510Equation517PhysicalRetainedClass
            anchor.representative) =
        definition537PhysicalNonrootTailSubset
          (definition510Equation517PhysicalRetainedClass
            targetRepresentative) := by
    calc
      definition537PhysicalNonrootTailSubset
          (definition510Equation517PhysicalRetainedClass
            anchor.representative) = subset.1 := anchor.tailSubset_eq
      _ = definition537PhysicalNonrootTailSubset targetClass :=
        targetTail_eq.symm
      _ = definition537PhysicalNonrootTailSubset
          (definition510Equation517PhysicalRetainedClass
            targetRepresentative) := by
        rw [targetClass_eq]
  have anchorTargetLabelSet_eq :
      anchor.representative.1.labels.labelSet =
        targetRepresentative.1.labels.labelSet := by
    simpa only [definition537PhysicalRetainedLabelSet_mk] using
      definition537PhysicalRetainedLabelSet_eq_of_nonrootTailSubset_eq
        anchorTargetTail_eq
  have pulledLabelSet_eq :
      (definition537PullbackLabeling iso).labelSet =
        anchor.representative.1.labels.labelSet :=
    (definition537PullbackLabeling_labelSet iso).trans
      anchorTargetLabelSet_eq.symm
  have pulledRootEquivalent :
      RootEquivalent anchor.representative.1.data.layers
        anchor.representative.1.labels
        (definition537PullbackLabeling iso) :=
    definition537PullbackLabeling_rootEquivalent iso
  let permutation : NonrootLinePermutation anchor.representative.1 :=
    NonrootLinePermutation.ofLabeling anchor.representative.1
      (definition537PullbackLabeling iso)
      pulledLabelSet_eq pulledRootEquivalent
  let physicalIso : PhysicalLabeledMoleculeIso
      (anchor.representative.1.relabelByNonrootPermutation permutation)
      targetRepresentative.1 := {
    dataIso := iso.dataIso
    label_map line := by
      exact (NonrootLinePermutation.ofLabeling_label
        anchor.representative.1 (definition537PullbackLabeling iso)
        pulledLabelSet_eq pulledRootEquivalent line).symm }
  refine ⟨permutation, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  calc
    definition510Equation517PhysicalRetainedClass
        (anchor.relabeledRepresentative permutation) =
        definition510Equation517PhysicalRetainedClass
          targetRepresentative := by
      apply (definition510Equation517PhysicalRetainedClass_eq_iff _ _).2
      exact ⟨physicalIso⟩
    _ = targetFiber.1.1.1 := targetClass_eq

/-- The intrinsic nonroot-line count of an anchor is the particle count of
its Definition-5.11 class minus the number of roots. -/
theorem nonrootLineNumber_eq_definition511ParticleCount_sub
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset) :
    anchor.representative.1.data.layers.nonrootLineNumber =
      definition537Definition511FParticleCount definition511Class - s := by
  have particleCount_eq :
      anchor.representative.1.data.incidence.particleLineNumber =
        definition537Definition511FParticleCount definition511Class := by
    have preserved :=
      definition537_physicalRegularRetainedParticleCount_eq_definition511
        ⟨definition510Equation517PhysicalRetainedClass
            anchor.representative,
          anchor.regular⟩
    rw [anchor.definition511_eq] at preserved
    exact preserved
  calc
    anchor.representative.1.data.layers.nonrootLineNumber =
        anchor.representative.1.data.incidence.particleLineNumber - s :=
      nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
        anchor.representative.1 s
        (definition57ExactF_rootLabelSet_eq_Icc parameters ell s
          ⟨anchor.representative.1, anchor.regular.1⟩)
    _ = definition537Definition511FParticleCount definition511Class - s := by
      rw [particleCount_eq]

/-- The finite source family of the residual-placement map has exactly the
factorial printed in Remark 5.13. -/
theorem permutation_card_eq_definition511Factorial
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset) :
    Fintype.card (NonrootLinePermutation anchor.representative.1) =
      (definition537Definition511FParticleCount definition511Class - s).factorial := by
  rw [NonrootLinePermutation.card,
    anchor.nonrootLineNumber_eq_definition511ParticleCount_sub]

/-- The exact equivalence relation on fixed-carrier placements which strict
physical molecule isomorphism identifies in the residual fiber. -/
abbrev permutationKernel
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset) :
    Setoid (NonrootLinePermutation anchor.representative.1) :=
  Setoid.ker anchor.permutationToFiber

/-- Unconditionally, the honest residual fiber is the quotient of the
factorial placement family by the concrete kernel of its class map. -/
noncomputable def permutationKernelQuotientEquiv
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset) :
    Quotient anchor.permutationKernel ≃
      Definition537PhysicalRegularTailPlacementFiber subset :=
  Setoid.quotientKerEquivOfSurjective
    anchor.permutationToFiber anchor.permutationToFiber_surjective

/-- Without an automorphism-rigidity hypothesis, the residual fiber can only
be bounded above by the factorial placement family. -/
theorem residual_card_le_definition511Factorial
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset) :
    Nat.card (Definition537PhysicalRegularTailPlacementFiber subset) ≤
      (definition537Definition511FParticleCount definition511Class - s).factorial := by
  calc
    Nat.card (Definition537PhysicalRegularTailPlacementFiber subset) ≤
        Nat.card (NonrootLinePermutation anchor.representative.1) :=
      Nat.card_le_card_of_surjective anchor.permutationToFiber
        anchor.permutationToFiber_surjective
    _ = Fintype.card (NonrootLinePermutation anchor.representative.1) :=
      Nat.card_eq_fintype_card
    _ = (definition537Definition511FParticleCount definition511Class - s).factorial :=
      anchor.permutation_card_eq_definition511Factorial

/-- The exact missing rigidity condition: distinct fixed-carrier nonroot
placements remain distinct after passage to the strict physical residual
fiber. -/
def Faithful
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset) : Prop :=
  Function.Injective anchor.permutationToFiber

/-- Under the explicit faithfulness condition, the factorial placement
family and the honest residual fiber are equivalent. -/
noncomputable def permutationEquiv
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset)
    (faithful : anchor.Faithful) :
    NonrootLinePermutation anchor.representative.1 ≃
      Definition537PhysicalRegularTailPlacementFiber subset :=
  Equiv.ofBijective anchor.permutationToFiber
    ⟨faithful, anchor.permutationToFiber_surjective⟩

/-- Faithfulness upgrades the unconditional upper bound to the exact
factorial cardinality. -/
theorem residual_card_eq_definition511Factorial
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset)
    (faithful : anchor.Faithful) :
    Nat.card (Definition537PhysicalRegularTailPlacementFiber subset) =
      (definition537Definition511FParticleCount definition511Class - s).factorial := by
  calc
    Nat.card (Definition537PhysicalRegularTailPlacementFiber subset) =
        Nat.card (NonrootLinePermutation anchor.representative.1) :=
      Nat.card_congr (anchor.permutationEquiv faithful).symm
    _ = Fintype.card (NonrootLinePermutation anchor.representative.1) :=
      Nat.card_eq_fintype_card
    _ = (definition537Definition511FParticleCount definition511Class - s).factorial :=
      anchor.permutation_card_eq_definition511Factorial

/-- The finite fixed-carrier presentation of a term on the honest residual
fiber.  This sum is meaningful without faithfulness; repeated strict classes
are then counted with their placement multiplicity. -/
def permutationSum
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset)
    (term : Definition537PhysicalRegularTailPlacementFiber subset → ℝ) : ℝ :=
  ∑ permutation : NonrootLinePermutation anchor.representative.1,
    term (anchor.permutationToFiber permutation)

/-- Under faithfulness, the genuine residual `tsum` is exactly the finite
factorial-family sum. -/
theorem tsum_eq_permutationSum
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset)
    (faithful : anchor.Faithful)
    (term : Definition537PhysicalRegularTailPlacementFiber subset → ℝ) :
    (∑' fiber, term fiber) = anchor.permutationSum term := by
  let equivalence := anchor.permutationEquiv faithful
  letI : Fintype (Definition537PhysicalRegularTailPlacementFiber subset) :=
    Fintype.ofEquiv
      (NonrootLinePermutation anchor.representative.1) equivalence
  rw [tsum_fintype]
  exact (Equiv.sum_comp equivalence term).symm

/-- Concrete term constancy on the fixed-carrier placement family.  The
paper explicitly warns that this does not hold for an arbitrary Penrose term;
it must come from a separately proved covariance or symmetry statement. -/
def TermConstant
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset)
    (term : Definition537PhysicalRegularTailPlacementFiber subset → ℝ) : Prop :=
  ∀ permutation : NonrootLinePermutation anchor.representative.1,
    term (anchor.permutationToFiber permutation) = term anchor.baseFiber

/-- A constant placement term collapses the finite placement sum to the
printed factorial times its anchored value. -/
theorem permutationSum_eq_factorial_mul
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset)
    (term : Definition537PhysicalRegularTailPlacementFiber subset → ℝ)
    (constant : anchor.TermConstant term) :
    anchor.permutationSum term =
      ((definition537Definition511FParticleCount definition511Class - s).factorial : ℝ) *
        term anchor.baseFiber := by
  rw [permutationSum]
  calc
    (∑ permutation : NonrootLinePermutation anchor.representative.1,
        term (anchor.permutationToFiber permutation)) =
        ∑ _permutation : NonrootLinePermutation anchor.representative.1,
          term anchor.baseFiber := by
      apply Finset.sum_congr rfl
      intro permutation _
      exact constant permutation
    _ = ((definition537Definition511FParticleCount definition511Class - s).factorial : ℝ) *
          term anchor.baseFiber := by
      rw [Finset.sum_const, Finset.card_univ,
        anchor.permutation_card_eq_definition511Factorial]
      simp

/-- Combining faithfulness and term constancy collapses the actual residual
fiber sum, with neither condition hidden in the statement. -/
theorem tsum_eq_factorial_mul
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset)
    (faithful : anchor.Faithful)
    (term : Definition537PhysicalRegularTailPlacementFiber subset → ℝ)
    (constant : anchor.TermConstant term) :
    (∑' fiber, term fiber) =
      ((definition537Definition511FParticleCount definition511Class - s).factorial : ℝ) *
        term anchor.baseFiber := by
  rw [anchor.tsum_eq_permutationSum faithful term,
    anchor.permutationSum_eq_factorial_mul term constant]

end Definition537PhysicalRegularTailPlacementAnchor

/-! ## Exact-error residual fibers -/

/-- A raw exact-error physical representative anchored over one specified
Definition-5.11 error class and one admissible tail subset. -/
structure Definition537PhysicalErrorTailPlacementAnchor
    {parameters : Definition57Parameters} {ell s n : ℕ}
    (definition511Class : Definition511FError parameters ell s)
    (subset :
      Definition537PhysicalErrorAdmissibleTailSubset n
        definition511Class) where
  representative : Definition510Equation517PhysicalRetainedRepresentative
    (s + n) ell s parameters
  error : Definition57PhysicalExactIsFErrorRepresentative
    parameters ell s representative.1
  definition511_eq :
    definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
        ⟨definition510Equation517PhysicalRetainedClass representative,
          error⟩ =
      definition511Class
  tailSubset_eq :
    definition537PhysicalNonrootTailSubset
        (definition510Equation517PhysicalRetainedClass representative) =
      subset.1

namespace Definition537PhysicalErrorTailPlacementAnchor

variable {parameters : Definition57Parameters} {ell s n : ℕ}
  {definition511Class : Definition511FError parameters ell s}
  {subset : Definition537PhysicalErrorAdmissibleTailSubset n
    definition511Class}

/-- The residual exact-error fiber point represented by the anchor itself. -/
def baseFiber
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset) :
    Definition537PhysicalErrorTailPlacementFiber subset :=
  ⟨⟨⟨definition510Equation517PhysicalRetainedClass
          anchor.representative,
        anchor.error⟩,
      anchor.definition511_eq⟩,
    Subtype.ext anchor.tailSubset_eq⟩

/-- Relabel an exact-error anchor by a root-fixing nonroot permutation while
retaining the exact-error predicate and ambient label bound. -/
def relabeledRepresentative
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    Definition510Equation517PhysicalRetainedRepresentative
      (s + n) ell s parameters := by
  let exactError : Definition57ExactFError parameters ell s :=
    ⟨anchor.representative.1, anchor.error.1⟩
  let relabeled := definition57ExactFErrorRelabelByNonrootPermutation
    parameters ell s exactError permutation
  refine ⟨relabeled.1, ⟨Or.inr ⟨relabeled.2, ?_⟩, ?_⟩⟩
  · exact anchor.error.2
  · change (anchor.representative.1.relabelByNonrootPermutation
      permutation).labels.labelSet ⊆ Finset.Icc 1 (s + n)
    rw [relabelByNonrootPermutation_labelSet]
    exact anchor.representative.2.2

@[simp]
theorem relabeledRepresentative_val
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    (anchor.relabeledRepresentative permutation).1 =
      anchor.representative.1.relabelByNonrootPermutation permutation :=
  rfl

/-- The relabeled anchor remains in the physical exact-error branch. -/
theorem relabeledRepresentative_error
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    Definition57PhysicalExactIsFErrorRepresentative parameters ell s
      (anchor.relabeledRepresentative permutation).1 := by
  let exactError : Definition57ExactFError parameters ell s :=
    ⟨anchor.representative.1, anchor.error.1⟩
  exact ⟨(definition57ExactFErrorRelabelByNonrootPermutation
    parameters ell s exactError permutation).2, anchor.error.2⟩

/-- The fixed-carrier nonroot permutation family maps canonically to the
honest residual exact-error placement fiber. -/
def permutationToFiber
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    Definition537PhysicalErrorTailPlacementFiber subset := by
  let relabeled := anchor.relabeledRepresentative permutation
  have relabeledError : Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s relabeled.1 :=
    anchor.relabeledRepresentative_error permutation
  have class_eq :
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
          ⟨definition510Equation517PhysicalRetainedClass relabeled,
            relabeledError⟩ =
        definition511Class := by
    calc
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
          ⟨definition510Equation517PhysicalRetainedClass relabeled,
            relabeledError⟩ =
          definition511FErrorClass parameters ell s
            ⟨relabeled.1, relabeledError.1⟩ := by
        rw [definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk]
      _ = definition511FErrorClass parameters ell s
          ⟨anchor.representative.1, anchor.error.1⟩ := by
        apply (definition511FErrorClass_eq_iff parameters ell s _ _).2
        exact ⟨(anchor.representative.1
          |>.relabelByNonrootPermutationIso permutation).symm⟩
      _ = definition511Class := by
        simpa only [
          definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk]
          using anchor.definition511_eq
  let fiber :
      Definition510Equation517PhysicalErrorRetainedDefinition511Fiber
        (N := s + n) definition511Class :=
    ⟨⟨definition510Equation517PhysicalRetainedClass relabeled,
        relabeledError⟩,
      class_eq⟩
  refine ⟨fiber, ?_⟩
  apply Subtype.ext
  change definition537PhysicalNonrootTailSubset
      (definition510Equation517PhysicalRetainedClass relabeled) = subset.1
  calc
    definition537PhysicalNonrootTailSubset
        (definition510Equation517PhysicalRetainedClass relabeled) =
      definition537PhysicalNonrootTailSubset
        (definition510Equation517PhysicalRetainedClass
          anchor.representative) := by
      ext index
      simp only [definition537_mem_physicalNonrootTailSubset_iff]
      change s + 1 + index.1 ∈
          (anchor.representative.1.relabelByNonrootPermutation
            permutation).labels.labelSet ↔
        s + 1 + index.1 ∈ anchor.representative.1.labels.labelSet
      rw [relabelByNonrootPermutation_labelSet]
    _ = subset.1 := anchor.tailSubset_eq

@[simp]
theorem permutationToFiber_one
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset) :
    anchor.permutationToFiber
        (1 : NonrootLinePermutation anchor.representative.1) =
      anchor.baseFiber := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  rfl

/-- Choose a raw anchored representative from any existing exact-error
residual point.  No hypothesis beyond residual-fiber nonemptiness is added. -/
noncomputable def ofFiber
    (fiber : Definition537PhysicalErrorTailPlacementFiber subset) :
    Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset := by
  let targetClass : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters := fiber.1.1.1
  let representative : Definition510Equation517PhysicalRetainedRepresentative
      (s + n) ell s parameters := Quotient.out targetClass
  have class_eq :
      definition510Equation517PhysicalRetainedClass representative =
        targetClass := Quotient.out_eq targetClass
  have error : Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s representative.1 := by
    have retainedError := fiber.1.1.2
    change Definition510Equation517PhysicalRetainedClassIsError
      targetClass at retainedError
    rw [← class_eq] at retainedError
    exact retainedError
  refine {
    representative := representative
    error := error
    definition511_eq := ?_
    tailSubset_eq := ?_ }
  · calc
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
          ⟨definition510Equation517PhysicalRetainedClass representative,
            error⟩ =
          definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
            fiber.1.1 := by
        congr 1
        exact Subtype.ext class_eq
      _ = definition511Class := fiber.1.2
  · calc
      definition537PhysicalNonrootTailSubset
          (definition510Equation517PhysicalRetainedClass representative) =
          definition537PhysicalNonrootTailSubset targetClass := by
        rw [class_eq]
      _ = subset.1 := congrArg Subtype.val fiber.2

/-- Choosing an exact-error anchor from a residual point and taking its base
class recovers that point. -/
@[simp]
theorem baseFiber_ofFiber
    (fiber : Definition537PhysicalErrorTailPlacementFiber subset) :
    (ofFiber fiber).baseFiber = fiber := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact Quotient.out_eq fiber.1.1.1

/-- Exact-error anchors exist exactly when the corresponding honest residual
fiber is nonempty. -/
theorem nonempty_anchor_iff :
    Nonempty (Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset) ↔
      Nonempty (Definition537PhysicalErrorTailPlacementFiber subset) := by
  constructor
  · rintro ⟨anchor⟩
    exact ⟨anchor.baseFiber⟩
  · rintro ⟨fiber⟩
    exact ⟨ofFiber fiber⟩

/-- Every strict exact-error residual placement class is represented by a
root-fixing nonroot relabeling of the anchor. -/
theorem permutationToFiber_surjective
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset) :
    Function.Surjective anchor.permutationToFiber := by
  intro targetFiber
  let targetClass : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters := targetFiber.1.1.1
  let targetRepresentative :
      Definition510Equation517PhysicalRetainedRepresentative
        (s + n) ell s parameters :=
    Quotient.out targetClass
  have targetClass_eq :
      definition510Equation517PhysicalRetainedClass targetRepresentative =
        targetClass :=
    Quotient.out_eq targetClass
  have targetError : Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s targetRepresentative.1 := by
    have error := targetFiber.1.1.2
    change Definition510Equation517PhysicalRetainedClassIsError
      targetClass at error
    rw [← targetClass_eq] at error
    exact error
  let targetExact : Definition57ExactFError parameters ell s :=
    ⟨targetRepresentative.1, targetError.1⟩
  let anchorExact : Definition57ExactFError parameters ell s :=
    ⟨anchor.representative.1, anchor.error.1⟩
  have targetDefinition511_eq :
      definition511FErrorClass parameters ell s targetExact =
        definition511Class := by
    calc
      definition511FErrorClass parameters ell s targetExact =
          definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
            ⟨definition510Equation517PhysicalRetainedClass
                targetRepresentative,
              targetError⟩ := by
        rw [definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk]
      _ = definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
          targetFiber.1.1 := by
        congr 1
        exact Subtype.ext targetClass_eq
      _ = definition511Class := targetFiber.1.2
  have anchorDefinition511_eq :
      definition511FErrorClass parameters ell s anchorExact =
        definition511Class := by
    simpa only [anchorExact,
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk]
      using anchor.definition511_eq
  obtain ⟨iso⟩ : LabeledMoleculeEquivalent anchorExact.1 targetExact.1 :=
    (definition511FErrorClass_eq_iff parameters ell s
      anchorExact targetExact).mp
      (anchorDefinition511_eq.trans targetDefinition511_eq.symm)
  have targetTail_eq :
      definition537PhysicalNonrootTailSubset targetClass = subset.1 := by
    have projected := congrArg Subtype.val targetFiber.2
    exact projected
  have anchorTargetTail_eq :
      definition537PhysicalNonrootTailSubset
          (definition510Equation517PhysicalRetainedClass
            anchor.representative) =
        definition537PhysicalNonrootTailSubset
          (definition510Equation517PhysicalRetainedClass
            targetRepresentative) := by
    calc
      definition537PhysicalNonrootTailSubset
          (definition510Equation517PhysicalRetainedClass
            anchor.representative) = subset.1 := anchor.tailSubset_eq
      _ = definition537PhysicalNonrootTailSubset targetClass :=
        targetTail_eq.symm
      _ = definition537PhysicalNonrootTailSubset
          (definition510Equation517PhysicalRetainedClass
            targetRepresentative) := by
        rw [targetClass_eq]
  have anchorTargetLabelSet_eq :
      anchor.representative.1.labels.labelSet =
        targetRepresentative.1.labels.labelSet := by
    simpa only [definition537PhysicalRetainedLabelSet_mk] using
      definition537PhysicalRetainedLabelSet_eq_of_nonrootTailSubset_eq
        anchorTargetTail_eq
  have pulledLabelSet_eq :
      (definition537PullbackLabeling iso).labelSet =
        anchor.representative.1.labels.labelSet :=
    (definition537PullbackLabeling_labelSet iso).trans
      anchorTargetLabelSet_eq.symm
  have pulledRootEquivalent :
      RootEquivalent anchor.representative.1.data.layers
        anchor.representative.1.labels
        (definition537PullbackLabeling iso) :=
    definition537PullbackLabeling_rootEquivalent iso
  let permutation : NonrootLinePermutation anchor.representative.1 :=
    NonrootLinePermutation.ofLabeling anchor.representative.1
      (definition537PullbackLabeling iso)
      pulledLabelSet_eq pulledRootEquivalent
  let physicalIso : PhysicalLabeledMoleculeIso
      (anchor.representative.1.relabelByNonrootPermutation permutation)
      targetRepresentative.1 := {
    dataIso := iso.dataIso
    label_map line := by
      exact (NonrootLinePermutation.ofLabeling_label
        anchor.representative.1 (definition537PullbackLabeling iso)
        pulledLabelSet_eq pulledRootEquivalent line).symm }
  refine ⟨permutation, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  calc
    definition510Equation517PhysicalRetainedClass
        (anchor.relabeledRepresentative permutation) =
        definition510Equation517PhysicalRetainedClass
          targetRepresentative := by
      apply (definition510Equation517PhysicalRetainedClass_eq_iff _ _).2
      exact ⟨physicalIso⟩
    _ = targetFiber.1.1.1 := targetClass_eq

/-- The intrinsic nonroot-line count of an exact-error anchor is the particle
count of its Definition-5.11 error class minus the number of roots. -/
theorem nonrootLineNumber_eq_definition511ParticleCount_sub
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset) :
    anchor.representative.1.data.layers.nonrootLineNumber =
      definition537Definition511FErrorParticleCount definition511Class - s := by
  have particleCount_eq :
      anchor.representative.1.data.incidence.particleLineNumber =
        definition537Definition511FErrorParticleCount definition511Class := by
    have preserved :=
      definition537_physicalErrorRetainedParticleCount_eq_definition511
        ⟨definition510Equation517PhysicalRetainedClass
            anchor.representative,
          anchor.error⟩
    rw [anchor.definition511_eq] at preserved
    exact preserved
  calc
    anchor.representative.1.data.layers.nonrootLineNumber =
        anchor.representative.1.data.incidence.particleLineNumber - s :=
      nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
        anchor.representative.1 s
        (definition57ExactFError_rootLabelSet_eq_Icc parameters ell s
          ⟨anchor.representative.1, anchor.error.1⟩)
    _ = definition537Definition511FErrorParticleCount definition511Class - s := by
      rw [particleCount_eq]

/-- The finite source family of the exact-error residual-placement map has
the factorial printed in Remark 5.13. -/
theorem permutation_card_eq_definition511Factorial
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset) :
    Fintype.card (NonrootLinePermutation anchor.representative.1) =
      (definition537Definition511FErrorParticleCount definition511Class - s).factorial := by
  rw [NonrootLinePermutation.card,
    anchor.nonrootLineNumber_eq_definition511ParticleCount_sub]

/-- The exact kernel on fixed-carrier placements induced by the strict
physical exact-error residual class map. -/
abbrev permutationKernel
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset) :
    Setoid (NonrootLinePermutation anchor.representative.1) :=
  Setoid.ker anchor.permutationToFiber

/-- Unconditionally, the honest exact-error residual fiber is the quotient
of its factorial placement family by the concrete class-map kernel. -/
noncomputable def permutationKernelQuotientEquiv
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset) :
    Quotient anchor.permutationKernel ≃
      Definition537PhysicalErrorTailPlacementFiber subset :=
  Setoid.quotientKerEquivOfSurjective
    anchor.permutationToFiber anchor.permutationToFiber_surjective

/-- The exact-error residual fiber has cardinality at most the factorial
placement family without any rigidity assumption. -/
theorem residual_card_le_definition511Factorial
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset) :
    Nat.card (Definition537PhysicalErrorTailPlacementFiber subset) ≤
      (definition537Definition511FErrorParticleCount definition511Class - s).factorial := by
  calc
    Nat.card (Definition537PhysicalErrorTailPlacementFiber subset) ≤
        Nat.card (NonrootLinePermutation anchor.representative.1) :=
      Nat.card_le_card_of_surjective anchor.permutationToFiber
        anchor.permutationToFiber_surjective
    _ = Fintype.card (NonrootLinePermutation anchor.representative.1) :=
      Nat.card_eq_fintype_card
    _ = (definition537Definition511FErrorParticleCount definition511Class - s).factorial :=
      anchor.permutation_card_eq_definition511Factorial

/-- Exact-error placement faithfulness: strict physical quotienting does not
identify two distinct fixed-carrier nonroot placements. -/
def Faithful
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset) : Prop :=
  Function.Injective anchor.permutationToFiber

/-- Under faithfulness, the exact-error factorial placement family is
equivalent to the honest residual fiber. -/
noncomputable def permutationEquiv
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (faithful : anchor.Faithful) :
    NonrootLinePermutation anchor.representative.1 ≃
      Definition537PhysicalErrorTailPlacementFiber subset :=
  Equiv.ofBijective anchor.permutationToFiber
    ⟨faithful, anchor.permutationToFiber_surjective⟩

/-- Faithfulness gives the exact factorial cardinality in the exact-error
branch. -/
theorem residual_card_eq_definition511Factorial
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (faithful : anchor.Faithful) :
    Nat.card (Definition537PhysicalErrorTailPlacementFiber subset) =
      (definition537Definition511FErrorParticleCount definition511Class - s).factorial := by
  calc
    Nat.card (Definition537PhysicalErrorTailPlacementFiber subset) =
        Nat.card (NonrootLinePermutation anchor.representative.1) :=
      Nat.card_congr (anchor.permutationEquiv faithful).symm
    _ = Fintype.card (NonrootLinePermutation anchor.representative.1) :=
      Nat.card_eq_fintype_card
    _ = (definition537Definition511FErrorParticleCount definition511Class - s).factorial :=
      anchor.permutation_card_eq_definition511Factorial

/-- The finite fixed-carrier presentation of a term on the exact-error
residual fiber. -/
def permutationSum
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (term : Definition537PhysicalErrorTailPlacementFiber subset → ℝ) : ℝ :=
  ∑ permutation : NonrootLinePermutation anchor.representative.1,
    term (anchor.permutationToFiber permutation)

/-- Under exact-error placement faithfulness, the genuine residual `tsum`
is the finite factorial-family sum. -/
theorem tsum_eq_permutationSum
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (faithful : anchor.Faithful)
    (term : Definition537PhysicalErrorTailPlacementFiber subset → ℝ) :
    (∑' fiber, term fiber) = anchor.permutationSum term := by
  let equivalence := anchor.permutationEquiv faithful
  letI : Fintype (Definition537PhysicalErrorTailPlacementFiber subset) :=
    Fintype.ofEquiv
      (NonrootLinePermutation anchor.representative.1) equivalence
  rw [tsum_fintype]
  exact (Equiv.sum_comp equivalence term).symm

/-- Concrete term constancy on the exact-error fixed-carrier placement
family.  It remains a visible covariance hypothesis. -/
def TermConstant
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (term : Definition537PhysicalErrorTailPlacementFiber subset → ℝ) : Prop :=
  ∀ permutation : NonrootLinePermutation anchor.representative.1,
    term (anchor.permutationToFiber permutation) = term anchor.baseFiber

/-- A constant exact-error placement term collapses the finite placement
sum to the printed factorial times its anchored value. -/
theorem permutationSum_eq_factorial_mul
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (term : Definition537PhysicalErrorTailPlacementFiber subset → ℝ)
    (constant : anchor.TermConstant term) :
    anchor.permutationSum term =
      ((definition537Definition511FErrorParticleCount definition511Class - s).factorial : ℝ) *
        term anchor.baseFiber := by
  rw [permutationSum]
  calc
    (∑ permutation : NonrootLinePermutation anchor.representative.1,
        term (anchor.permutationToFiber permutation)) =
        ∑ _permutation : NonrootLinePermutation anchor.representative.1,
          term anchor.baseFiber := by
      apply Finset.sum_congr rfl
      intro permutation _
      exact constant permutation
    _ = ((definition537Definition511FErrorParticleCount definition511Class - s).factorial : ℝ) *
          term anchor.baseFiber := by
      rw [Finset.sum_const, Finset.card_univ,
        anchor.permutation_card_eq_definition511Factorial]
      simp

/-- Exact-error faithfulness and term constancy collapse the actual residual
fiber sum with both hypotheses stated explicitly. -/
theorem tsum_eq_factorial_mul
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (faithful : anchor.Faithful)
    (term : Definition537PhysicalErrorTailPlacementFiber subset → ℝ)
    (constant : anchor.TermConstant term) :
    (∑' fiber, term fiber) =
      ((definition537Definition511FErrorParticleCount definition511Class - s).factorial : ℝ) *
        term anchor.baseFiber := by
  rw [anchor.tsum_eq_permutationSum faithful term,
    anchor.permutationSum_eq_factorial_mul term constant]

end Definition537PhysicalErrorTailPlacementAnchor

end

end Boltzmann.HardSphere
