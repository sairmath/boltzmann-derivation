module

public import Boltzmann.HardSphere.Definition514CanonicalResidualRootDescent
public import Boltzmann.HardSphere.Definition514SingleComponentExactT
public import Boltzmann.HardSphere.Proposition516Equations567To569ClassAverageFactorization
public import Boltzmann.HardSphere.Definition514MarkedClassComponentRepresentation

/-!
# Retained-class eligibility for equations (5.61) and (5.69)

Printed pages 51--54 split a regular one-layer molecule into the union of
all non-single components and the components that contain exactly one current
root and no line bearing a previous label.  The retained molecule must be a
regular Definition-5.11 object, its roots must descend into the previous
label set, and every discarded component contributes a one-root `T` class.

The canonical component restriction already proves those statements at the
retained molecule's literal root-label set.  Equation (5.69), however, is
implemented over `Definition511F parameters ell s`, whose root labels are the
fixed interval `[1,s]`.  This file supplies the missing explicit bridge.  A
finite-set equivalence is extended to a permutation of `Nat`; it sends the
literal retained roots to `[1,s]` and simultaneously sends the previous-label
marking to its image.  Root descent is transported by an exact equality of
the two pulled-back line finsets, not by identifying labels with lines.

The resulting existential eligibility predicate is deliberately a predicate
on the coarse Definition-5.11 class.  Definition 3.3 does not preserve
non-root labels, so no statement that *every* representative carries the same
literal previous-label set is made.  The canonical normalized residual is a
witness.  No ambient-molecule/class-family bijection, summand factorization,
or Proposition 5.16 recurrence is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Classical

noncomputable section

/-! ## Simultaneous transport of a previous-label marking -/

/-- Postcomposition by a permutation sends the pullback of a literal label
finset to the pullback of its image.  Both sides are finsets of the same
unchanged raw line carrier. -/
theorem definition514_postcomposeLabels_linesLabeledBy_image
    (M : LabeledMolecule) (H : Finset ℕ) (sigma : Equiv.Perm ℕ) :
    (M.postcomposeLabels sigma).labels.linesLabeledBy (H.image sigma) =
      M.labels.linesLabeledBy H := by
  simp only [LabeledMolecule.postcomposeLabels, LineLabeling.linesLabeledBy]
  apply Finset.filter_congr
  intro line _
  change sigma (M.labels line) ∈ H.image sigma ↔ M.labels line ∈ H
  constructor
  · intro hmapped
    obtain ⟨label, hlabel, heq⟩ := Finset.mem_image.mp hmapped
    exact (sigma.injective heq).symm ▸ hlabel
  · intro hlabel
    exact Finset.mem_image.mpr ⟨M.labels line, hlabel, rfl⟩

/-- Label-level Definition 5.14 is equivariant when both the molecule labels
and the literal previous-label set are transported by the same permutation.
The printed containment premise is transported with the descent clause. -/
theorem definition514RootDescendsIntoLabels_postcomposeLabels_image_iff
    (M : LabeledMolecule) (H : Finset ℕ) (sigma : Equiv.Perm ℕ) :
    Definition514RootDescendsIntoLabels (M.postcomposeLabels sigma)
        (H.image sigma) ↔
      Definition514RootDescendsIntoLabels M H := by
  unfold Definition514RootDescendsIntoLabels
  change
    (H.image sigma ⊆ (M.postcomposeLabels sigma).labels.labelSet ∧
      Definition514RootDescendsInto M.data
        ((M.postcomposeLabels sigma).labels.linesLabeledBy (H.image sigma))) ↔
      H ⊆ M.labels.labelSet ∧
        Definition514RootDescendsInto M.data (M.labels.linesLabeledBy H)
  rw [LabeledMolecule.postcomposeLabels_labelSet,
    Finset.image_subset_image_iff sigma.injective,
    definition514_postcomposeLabels_linesLabeledBy_image]

/-- Exact carrier equivalence between a literal finite label set and its
image under an ambient permutation. -/
def definition514FinsetImageEquiv (H : Finset ℕ) (sigma : Equiv.Perm ℕ) :
    {label : ℕ // label ∈ H} ≃
      {label : ℕ // label ∈ H.image sigma} :=
  Equiv.ofBijective
    (fun label ↦ ⟨sigma label.1,
      Finset.mem_image.mpr ⟨label.1, label.2, rfl⟩⟩)
    ⟨by
      intro first second heq
      apply Subtype.ext
      exact sigma.injective (congrArg Subtype.val heq),
    by
      intro target
      obtain ⟨source, hsource, hvalue⟩ := Finset.mem_image.mp target.2
      refine ⟨⟨source, hsource⟩, ?_⟩
      exact Subtype.ext hvalue⟩

@[simp]
theorem definition514FinsetImageEquiv_apply_val
    (H : Finset ℕ) (sigma : Equiv.Perm ℕ)
    (label : {label : ℕ // label ∈ H}) :
    (definition514FinsetImageEquiv H sigma label).1 = sigma label.1 :=
  rfl

/-! ## Normalization of the retained root carrier -/

/-- A chosen equivalence from an arbitrary literal finite root set to the
paper interval `[1, |roots|]`.  The equality of cardinalities is explicit. -/
noncomputable def definition514RootSetNormalizationEquiv (roots : Finset ℕ) :
    roots ≃ {label : ℕ // label ∈ Finset.Icc 1 roots.card} :=
  roots.equivOfCardEq (by
    simp only [Nat.card_Icc]
    omega)

/-- Extend the exact finite root-set equivalence to all natural-number
labels.  Its behavior outside the two root finsets is intentionally
unspecified. -/
noncomputable def definition514RootSetNormalizationPermutation
    (roots : Finset ℕ) : Equiv.Perm ℕ :=
  (definition514RootSetNormalizationEquiv roots).extendSubtype

/-- The chosen ambient permutation maps the literal roots onto the exact
paper root interval. -/
theorem definition514RootSetNormalizationPermutation_image
    (roots : Finset ℕ) :
    roots.image (definition514RootSetNormalizationPermutation roots) =
      Finset.Icc 1 roots.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro label hlabel
    obtain ⟨source, hsource, rfl⟩ := Finset.mem_image.mp hlabel
    exact Equiv.extendSubtype_mem
      (definition514RootSetNormalizationEquiv roots) source hsource
  · rw [Finset.card_image_of_injective _
      (definition514RootSetNormalizationPermutation roots).injective]
    simp only [Nat.card_Icc]
    omega

/-- Literal canonical residual used throughout this file. -/
abbrev definition514Equation569CanonicalResidual
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    LabeledMolecule :=
  canonicalComponentRestrictionLabeledMolecule M.1
    (definition514CanonicalResidualComponents M.1 Hprev)

/-- The literal root-label finset of the canonical residual. -/
def definition514Equation569RetainedRootLabels
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    Finset ℕ :=
  (definition514Equation569CanonicalResidual M Hprev).labels.rootLabelSet
    (definition514Equation569CanonicalResidual M Hprev).data.layers

/-- Number of retained roots, the `s` used by the normalized
Definition-5.11 carrier. -/
def definition514Equation569RetainedRootCount
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) : ℕ :=
  (definition514Equation569RetainedRootLabels M Hprev).card

/-- The exact ambient permutation used to normalize the retained roots. -/
noncomputable def definition514Equation569RetainedRootNormalization
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    Equiv.Perm ℕ :=
  definition514RootSetNormalizationPermutation
    (definition514Equation569RetainedRootLabels M Hprev)

/-- The previous-label marking transported through the same normalization
used on the retained molecule. -/
def definition514Equation569NormalizedPreviousLabels
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    Finset ℕ :=
  Hprev.image (definition514Equation569RetainedRootNormalization M Hprev)

/-- Root-normalized canonical residual.  Its molecule data and line carrier
are definitionally the original canonical residual's data and line carrier. -/
noncomputable def definition514Equation569NormalizedRetainedMolecule
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    LabeledMolecule :=
  (definition514Equation569CanonicalResidual M Hprev).postcomposeLabels
    (definition514Equation569RetainedRootNormalization M Hprev)

/-- The normalized retained molecule has exactly the root interval required
by the `Definition511F` implementation. -/
theorem definition514Equation569NormalizedRetainedMolecule_rootLabelSet
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    (definition514Equation569NormalizedRetainedMolecule M Hprev).labels.rootLabelSet
        (definition514Equation569NormalizedRetainedMolecule M Hprev).data.layers =
      Finset.Icc 1 (definition514Equation569RetainedRootCount M Hprev) := by
  rw [definition514Equation569NormalizedRetainedMolecule,
    LabeledMolecule.postcomposeLabels_rootLabelSet]
  exact definition514RootSetNormalizationPermutation_image
    (definition514Equation569RetainedRootLabels M Hprev)

/-- The two literal previous-line pullbacks are equal on the unchanged line
carrier.  This is the representation bridge used to transport root descent. -/
theorem definition514Equation569NormalizedRetained_linesLabeledBy
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    (definition514Equation569NormalizedRetainedMolecule M Hprev).labels.linesLabeledBy
        (definition514Equation569NormalizedPreviousLabels M Hprev) =
      (definition514Equation569CanonicalResidual M Hprev).labels.linesLabeledBy
        Hprev := by
  exact definition514_postcomposeLabels_linesLabeledBy_image
    (definition514Equation569CanonicalResidual M Hprev) Hprev
    (definition514Equation569RetainedRootNormalization M Hprev)

/-- Explicit identity-on-lines equivalence between the old and normalized
previous-line carriers.  The proof fields use the exact finset equality
above; line identities themselves are unchanged. -/
def definition514Equation569NormalizedPreviousLineEquiv
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    {line : (definition514Equation569CanonicalResidual M Hprev).data.incidence.Line //
      line ∈ (definition514Equation569CanonicalResidual M Hprev).labels.linesLabeledBy
        Hprev} ≃
    {line : (definition514Equation569NormalizedRetainedMolecule M Hprev).data.incidence.Line //
      line ∈ (definition514Equation569NormalizedRetainedMolecule M Hprev).labels.linesLabeledBy
        (definition514Equation569NormalizedPreviousLabels M Hprev)} where
  toFun line := ⟨line.1, by
    rw [definition514Equation569NormalizedRetained_linesLabeledBy]
    exact line.2⟩
  invFun line := ⟨line.1, by
    rw [← definition514Equation569NormalizedRetained_linesLabeledBy]
    exact line.2⟩
  left_inv line := Subtype.ext rfl
  right_inv line := Subtype.ext rfl

/-- Exact carrier equivalence between the previous labels before and after
retained-root normalization. -/
def definition514Equation569NormalizedPreviousLabelEquiv
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    {label : ℕ // label ∈ Hprev} ≃
      {label : ℕ // label ∈
        definition514Equation569NormalizedPreviousLabels M Hprev} :=
  definition514FinsetImageEquiv Hprev
    (definition514Equation569RetainedRootNormalization M Hprev)

/-- Root-label normalization does not change the size of the previous-label
marking. -/
theorem definition514Equation569NormalizedPreviousLabels_card
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    (definition514Equation569NormalizedPreviousLabels M Hprev).card =
      Hprev.card := by
  rw [definition514Equation569NormalizedPreviousLabels,
    Finset.card_image_of_injective _
      (definition514Equation569RetainedRootNormalization M Hprev).injective]

/-- Exact Definition-5.7 regularity of the normalized retained residual. -/
theorem definition514Equation569NormalizedRetained_exactIsFRepresentative
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    Definition57ExactIsFRepresentative parameters ell
      (definition514Equation569RetainedRootCount M Hprev)
      (definition514Equation569NormalizedRetainedMolecule M Hprev) := by
  let components := definition514CanonicalResidualComponents M.1 Hprev
  let residual := canonicalComponentRestrictionLabeledMolecule M.1 components
  let roots := residual.labels.rootLabelSet residual.data.layers
  let sigma := definition514RootSetNormalizationPermutation roots
  have hregular : Definition57ExactIsFRepresentativeAtRoot parameters ell roots
      residual := by
    exact definition57ExactFAtRoot_canonicalComponentRestriction M components
  have hmapped := hregular.postcomposeLabels sigma
  have hrootImage : roots.image sigma = Finset.Icc 1 roots.card :=
    definition514RootSetNormalizationPermutation_image roots
  rw [hrootImage] at hmapped
  exact (definition57ExactIsFRepresentativeAtRoot_Icc_iff
    parameters ell roots.card (residual.postcomposeLabels sigma)).mp hmapped

/-- Subtype packaging of the normalized retained residual in the exact
Definition-5.7 carrier underlying `Definition511F`. -/
noncomputable def definition514Equation569NormalizedRetainedExactF
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    Definition57ExactF parameters ell
      (definition514Equation569RetainedRootCount M Hprev) :=
  ⟨definition514Equation569NormalizedRetainedMolecule M Hprev,
    definition514Equation569NormalizedRetained_exactIsFRepresentative M Hprev⟩

/-- Under exactly the printed source-containment premise, simultaneous root
and marking normalization preserves the canonical residual's Definition-5.14
qualification. -/
theorem definition514Equation569NormalizedRetained_rootDescends
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (hprevious : Hprev ⊆ M.1.labels.labelSet) :
    Definition514RootDescendsIntoLabels
      (definition514Equation569NormalizedRetainedMolecule M Hprev)
      (definition514Equation569NormalizedPreviousLabels M Hprev) := by
  apply (definition514RootDescendsIntoLabels_postcomposeLabels_image_iff
    (definition514Equation569CanonicalResidual M Hprev) Hprev
    (definition514Equation569RetainedRootNormalization M Hprev)).mpr
  exact (definition514CanonicalResidual_rootDescendsIntoLabels_iff
    M Hprev).mpr hprevious

/-! ## A concrete Eq. (5.69) retained eligibility predicate -/

/-- The honest retained-class predicate for a fixed normalized previous-label
set.  It asks for an actual representative of the coarse Definition-5.11
class carrying the literal Definition-5.14 qualification.  Existence, rather
than a universal representative statement, is necessary because Definition
3.3 can rename non-root labels. -/
def Definition514Equation569RetainedClassEligible
    (parameters : Definition57Parameters) (ell s : ℕ)
    (previousLabels : Finset ℕ)
    (definition511Class : Definition511F parameters ell s) : Prop :=
  ∃ representative : Definition57ExactF parameters ell s,
    definition511FClass parameters ell s representative = definition511Class ∧
      Definition514RootDescendsIntoLabels representative.1 previousLabels

/-- Evaluation of the quotient-stable eligibility predicate at a displayed
representative.  The witness may be any Definition-3.3-equivalent
representative, which is the exact information retained by the coarse
quotient. -/
theorem definition514Equation569RetainedClassEligible_mk_iff
    (parameters : Definition57Parameters) (ell s : ℕ)
    (previousLabels : Finset ℕ)
    (representative : Definition57ExactF parameters ell s) :
    Definition514Equation569RetainedClassEligible parameters ell s
        previousLabels
        (definition511FClass parameters ell s representative) ↔
      ∃ witness : Definition57ExactF parameters ell s,
        LabeledMoleculeEquivalent witness.1 representative.1 ∧
          Definition514RootDescendsIntoLabels witness.1 previousLabels := by
  constructor
  · rintro ⟨witness, hclass, hdescends⟩
    exact ⟨witness,
      (definition511FClass_eq_iff parameters ell s witness representative).mp
        hclass,
      hdescends⟩
  · rintro ⟨witness, hequivalent, hdescends⟩
    exact ⟨witness,
      (definition511FClass_eq_iff parameters ell s witness representative).mpr
        hequivalent,
      hdescends⟩

/-- The normalized canonical residual gives a genuine Definition-5.11 class. -/
noncomputable def definition514Equation569NormalizedRetainedClass
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    Definition511F parameters ell
      (definition514Equation569RetainedRootCount M Hprev) :=
  definition511FClass parameters ell
    (definition514Equation569RetainedRootCount M Hprev)
    (definition514Equation569NormalizedRetainedExactF M Hprev)

/-- The canonical retained class inhabits the exact eligibility subtype used
by the retained equation-(5.69) reindexing. -/
theorem definition514Equation569NormalizedRetainedClass_eligible
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (hprevious : Hprev ⊆ M.1.labels.labelSet) :
    Definition514Equation569RetainedClassEligible parameters ell
      (definition514Equation569RetainedRootCount M Hprev)
      (definition514Equation569NormalizedPreviousLabels M Hprev)
      (definition514Equation569NormalizedRetainedClass M Hprev) := by
  refine ⟨definition514Equation569NormalizedRetainedExactF M Hprev, rfl, ?_⟩
  exact definition514Equation569NormalizedRetained_rootDescends
    M Hprev hprevious

/-- The canonical retained class packaged in the exact eligible subtype
accepted by `proposition516Equation569_definition511F_eligible_sizeFiber_tsum`. -/
noncomputable def definition514Equation569NormalizedEligibleRetainedClass
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (hprevious : Hprev ⊆ M.1.labels.labelSet) :
    {definition511Class : Definition511F parameters ell
        (definition514Equation569RetainedRootCount M Hprev) //
      Definition514Equation569RetainedClassEligible parameters ell
        (definition514Equation569RetainedRootCount M Hprev)
        (definition514Equation569NormalizedPreviousLabels M Hprev)
        definition511Class} :=
  ⟨definition514Equation569NormalizedRetainedClass M Hprev,
    definition514Equation569NormalizedRetainedClass_eligible
      M Hprev hprevious⟩

/-- The quotient particle count of the normalized retained class is exactly
the particle count of the literal canonical residual.  Root normalization
changes only labels. -/
theorem definition514Equation569NormalizedRetainedClass_particleCount
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    definition537Definition511FParticleCount
        (definition514Equation569NormalizedRetainedClass M Hprev) =
      (definition514Equation569CanonicalResidual M Hprev).data.incidence.particleLineNumber := by
  rw [definition514Equation569NormalizedRetainedClass,
    definition537Definition511FParticleCount_mk]
  rfl

/-- The exact non-root grading used in equation (5.69) agrees with the
canonical residual's intrinsic non-root-line number. -/
theorem definition514Equation569NormalizedRetainedClass_nonrootCount
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    definition537Definition511FParticleCount
          (definition514Equation569NormalizedRetainedClass M Hprev) -
        definition514Equation569RetainedRootCount M Hprev =
      (definition514Equation569CanonicalResidual M Hprev).data.layers.nonrootLineNumber := by
  let normalized := definition514Equation569NormalizedRetainedMolecule M Hprev
  have hroot : normalized.labels.rootLabelSet normalized.data.layers =
      Finset.Icc 1 (definition514Equation569RetainedRootCount M Hprev) :=
    definition514Equation569NormalizedRetainedMolecule_rootLabelSet M Hprev
  have hnonroot :=
    nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
      normalized (definition514Equation569RetainedRootCount M Hprev) hroot
  rw [definition514Equation569NormalizedRetainedClass_particleCount]
  change
    (definition514Equation569CanonicalResidual M Hprev).data.incidence.particleLineNumber -
        definition514Equation569RetainedRootCount M Hprev =
      (definition514Equation569CanonicalResidual M Hprev).data.layers.nonrootLineNumber
  exact hnonroot.symm

/-! ## Exact adapter to the C301 equation-(5.69) carrier -/

/-- The paper-specific eligible retained-class carrier obtained by
specializing C301's abstract predicate slot. -/
abbrev Definition514Equation569EligibleRetainedClass
    (parameters : Definition57Parameters) (ell s : ℕ)
    (previousLabels : Finset ℕ) :=
  Proposition516Equation569EligibleRetainedClass parameters ell s
    (Definition514Equation569RetainedClassEligible parameters ell s
      previousLabels)

/-- The canonical normalized residual is literally a point of C301's
eligible retained-class carrier. -/
noncomputable def definition514Equation569CanonicalEligibleRetainedClass
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (hprevious : Hprev ⊆ M.1.labels.labelSet) :
    Definition514Equation569EligibleRetainedClass parameters ell
      (definition514Equation569RetainedRootCount M Hprev)
      (definition514Equation569NormalizedPreviousLabels M Hprev) :=
  definition514Equation569NormalizedEligibleRetainedClass M Hprev hprevious

/-- Concrete retained-eligibility specialization of the second equality in
equation (5.69).  This is exact size-fiber reindexing; it does not assert that
the marked Penrose summand descends to this coarser carrier. -/
theorem proposition516Equation569_definition514EligibleRetained_sizeFiber_tsum
    (parameters : Definition57Parameters) (ell s : ℕ)
    (previousLabels : Finset ℕ)
    (term : Definition514Equation569EligibleRetainedClass parameters ell s
      previousLabels → ℝ) :
    (∑' indexed : Σ nonrootCount : ℕ,
        {definition511Class :
            Definition514Equation569EligibleRetainedClass parameters ell s
              previousLabels //
          definition537Definition511FParticleCount definition511Class.1 - s =
            nonrootCount},
      term indexed.2.1) =
      ∑' definition511Class, term definition511Class := by
  exact proposition516Equation569_definition511F_eligible_sizeFiber_tsum
    parameters ell s
    (Definition514Equation569RetainedClassEligible parameters ell s
      previousLabels)
    term

/-- Concrete retained-class-average specialization of C301's equation-(5.69)
template.  The only non-algebraic input is the same explicit raw-term
invariance already required by that template. -/
theorem proposition516Equation569_definition514EligibleRetainedClassAverage_sizeFiber_tsum
    (parameters : Definition57Parameters) (ell s : ℕ)
    (previousLabels : Finset ℕ)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm) :
    (∑' indexed : Σ nonrootCount : ℕ,
        {definition511Class :
            Definition514Equation569EligibleRetainedClass parameters ell s
              previousLabels //
          definition537Definition511FParticleCount definition511Class.1 - s =
            nonrootCount},
      definition511FRemark513Average parameters ell s rawTerm rawInvariant
        indexed.2.1.1) =
      ∑' definition511Class :
          Definition514Equation569EligibleRetainedClass parameters ell s
            previousLabels,
        definition511FRemark513Average parameters ell s rawTerm rawInvariant
          definition511Class.1 := by
  exact proposition516Equation569_retainedClassAverage_eligible_sizeFiber_tsum
    parameters ell s
    (Definition514Equation569RetainedClassEligible parameters ell s
      previousLabels)
    rawTerm rawInvariant

/-! ## Discarded single-root components -/

/-- The normalized class of the actual discarded component indexed by a
source root. -/
noncomputable def definition514Equation569DiscardedSingleClass
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (root : Definition514SingleRoot M Hprev) :
    Definition511T parameters ell :=
  definition511FClass parameters ell 1
    (definition514NormalizedSingleComponentExactT M Hprev root)

/-- The chosen representative of every discarded single class has the exact
paper singleton root interval `[1,1]`. -/
theorem definition514Equation569DiscardedSingle_rootLabelSet
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (root : Definition514SingleRoot M Hprev) :
    (definition514NormalizedSingleComponent M Hprev root).labels.rootLabelSet
        (definition514NormalizedSingleComponent M Hprev root).data.layers =
      Finset.Icc 1 1 := by
  simpa using definition514NormalizedSingleComponent_rootLabelSet M Hprev root

/-- Normalizing a discarded component's root label changes no particle
carrier, so its Definition-5.11 class count is the literal component count. -/
theorem definition514Equation569DiscardedSingleClass_particleCount
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (root : Definition514SingleRoot M Hprev) :
    definition537Definition511FParticleCount
        (definition514Equation569DiscardedSingleClass M Hprev root) =
      (definition514SingleComponent M Hprev root).data.incidence.particleLineNumber := by
  rw [definition514Equation569DiscardedSingleClass,
    definition537Definition511FParticleCount_mk]
  rfl

/-- The equation-(5.69) single-component grading `|M(r)|_p - 1` is exactly
the intrinsic non-root-line number of the actual discarded restriction. -/
theorem definition514Equation569DiscardedSingleClass_nonrootCount
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (root : Definition514SingleRoot M Hprev) :
    definition537Definition511FParticleCount
          (definition514Equation569DiscardedSingleClass M Hprev root) - 1 =
      (definition514SingleComponent M Hprev root).data.layers.nonrootLineNumber := by
  let normalized := definition514NormalizedSingleComponent M Hprev root
  have hroot : normalized.labels.rootLabelSet normalized.data.layers =
      Finset.Icc 1 1 :=
    definition514Equation569DiscardedSingle_rootLabelSet M Hprev root
  have hnonroot :=
    nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
      normalized 1 hroot
  rw [definition514Equation569DiscardedSingleClass_particleCount]
  change
    (definition514SingleComponent M Hprev root).data.incidence.particleLineNumber - 1 =
      (definition514SingleComponent M Hprev root).data.layers.nonrootLineNumber
  exact hnonroot.symm

/-! ## Adapter from the C614 canonical forward decomposition -/

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- C614's retained root finset is definitionally the root finset normalized
by this file. -/
@[simp]
theorem definition514Equation569RetainedRootLabels_eq_canonicalMarked
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514Equation569RetainedRootLabels marked.molecule
        marked.previousLabels =
      definition514CanonicalRetainedRootLabels marked :=
  rfl

/-- C614's normalized discarded `T` class and the class constructed here are
the same object. -/
@[simp]
theorem definition514Equation569DiscardedSingleClass_eq_canonicalMarked
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    definition514Equation569DiscardedSingleClass marked.molecule
        marked.previousLabels root =
      definition514CanonicalSingleDefinition511TClass marked root :=
  rfl

/-- The root-normalized retained class obtained from C614's actual residual,
packaged directly in C301's paper-specific eligibility subtype. -/
noncomputable def definition514CanonicalMarkedEquation569EligibleRetainedClass
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514Equation569EligibleRetainedClass parameters ell
      (definition514Equation569RetainedRootCount marked.molecule
        marked.previousLabels)
      (definition514Equation569NormalizedPreviousLabels marked.molecule
        marked.previousLabels) :=
  definition514Equation569CanonicalEligibleRetainedClass marked.molecule
    marked.previousLabels marked.previousLabels_subset

/-- The normalized retained class has the same intrinsic particle count as
C614's unnormalized marked retained class.  This compares the two actual
quotient implementations rather than only their cardinalities. -/
theorem definition514CanonicalMarkedEquation569_retainedParticleCount_eq
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition537Definition511FParticleCount
        (definition514CanonicalMarkedEquation569EligibleRetainedClass marked).1 =
      definition514MarkedExactFAtRootClassParticleCount parameters ell
        (definition514CanonicalRetainedRootLabels marked)
        (definition514CanonicalRetainedMarkedClass marked) := by
  change
    definition537Definition511FParticleCount
        (definition514Equation569NormalizedRetainedClass marked.molecule
          marked.previousLabels) = _
  rw [definition514Equation569NormalizedRetainedClass_particleCount,
    definition514CanonicalRetainedMarkedClass,
    definition514MarkedExactFAtRootClassParticleCount_mk]
  rfl

/-- The retained entry's C301 non-root grading is exactly the size of C614's
actual ambient-label allocation block. -/
theorem definition514CanonicalMarkedEquation569_retainedNonrootCount
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition537Definition511FParticleCount
          (definition514CanonicalMarkedEquation569EligibleRetainedClass marked).1 -
        definition514Equation569RetainedRootCount marked.molecule
          marked.previousLabels =
      (definition514ActualComponentNonrootLabelSet marked.molecule
        marked.previousLabels none).card := by
  change
    definition537Definition511FParticleCount
          (definition514Equation569NormalizedRetainedClass marked.molecule
            marked.previousLabels) -
        definition514Equation569RetainedRootCount marked.molecule
          marked.previousLabels = _
  rw [definition514Equation569NormalizedRetainedClass_nonrootCount]
  exact (definition514ActualComponentNonrootLabelSet_card
    marked.molecule marked.previousLabels none).symm

/-- Every discarded entry's C301 single-root grading is exactly the size of
its C614 ambient-label allocation block. -/
theorem definition514CanonicalMarkedEquation569_singleNonrootCount
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    definition537Definition511FParticleCount
          (definition514Equation569DiscardedSingleClass marked.molecule
            marked.previousLabels root) - 1 =
      (definition514ActualComponentNonrootLabelSet marked.molecule
        marked.previousLabels (some root)).card := by
  simpa only [definition514Equation569DiscardedSingleClass_eq_canonicalMarked]
    using definition514CanonicalSingleDefinition511TClass_nonrootCount
      marked root

/-- The exact C301 dependent component-class carrier specialized to C614's
actual single-root index and to the retained eligibility predicate above. -/
abbrev Definition514CanonicalMarkedEquation569ComponentClass
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :=
  Proposition516Equation569ComponentClass
    (SingleRoot := Definition514SingleRoot marked.molecule
      marked.previousLabels)
    parameters ell
    (definition514Equation569RetainedRootCount marked.molecule
      marked.previousLabels)
    (Definition514Equation569RetainedClassEligible parameters ell
      (definition514Equation569RetainedRootCount marked.molecule
        marked.previousLabels)
      (definition514Equation569NormalizedPreviousLabels marked.molecule
        marked.previousLabels))

/-- Canonical forward map from one marked ambient representative into the
exact dependent component-class implementation consumed by C301.  It uses
the eligible normalized residual at `none` and C614's actual normalized `T`
class at each discarded root. -/
noncomputable def definition514CanonicalMarkedEquation569ComponentClasses
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    ∀ part : Option
        (Definition514SingleRoot marked.molecule marked.previousLabels),
      Definition514CanonicalMarkedEquation569ComponentClass marked part
  | none => definition514CanonicalMarkedEquation569EligibleRetainedClass marked
  | some root => definition514CanonicalSingleDefinition511TClass marked root

@[simp]
theorem definition514CanonicalMarkedEquation569ComponentClasses_none
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514CanonicalMarkedEquation569ComponentClasses marked none =
      definition514CanonicalMarkedEquation569EligibleRetainedClass marked :=
  rfl

@[simp]
theorem definition514CanonicalMarkedEquation569ComponentClasses_some
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    definition514CanonicalMarkedEquation569ComponentClasses marked (some root) =
      definition514CanonicalSingleDefinition511TClass marked root :=
  rfl

/-- For every dependent component slot, C301's class-derived non-root count
is exactly C614's literal allocated block size. -/
theorem definition514CanonicalMarkedEquation569ComponentClasses_nonrootCount
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (part : Option
      (Definition514SingleRoot marked.molecule marked.previousLabels)) :
    proposition516Equation569ComponentNonrootCount
        (SingleRoot := Definition514SingleRoot marked.molecule
          marked.previousLabels)
        parameters ell
        (definition514Equation569RetainedRootCount marked.molecule
          marked.previousLabels)
        (Definition514Equation569RetainedClassEligible parameters ell
          (definition514Equation569RetainedRootCount marked.molecule
            marked.previousLabels)
          (definition514Equation569NormalizedPreviousLabels marked.molecule
            marked.previousLabels))
        part (definition514CanonicalMarkedEquation569ComponentClasses marked part) =
      (definition514ActualComponentNonrootLabelSet marked.molecule
        marked.previousLabels part).card := by
  cases part with
  | none =>
      exact definition514CanonicalMarkedEquation569_retainedNonrootCount marked
  | some root =>
      exact definition514CanonicalMarkedEquation569_singleNonrootCount marked root

/-- The component-class non-root gradings sum to the actual ambient
non-root-line number.  This is derived from the literal C614 block partition,
not used in place of that partition. -/
theorem definition514CanonicalMarkedEquation569ComponentClasses_count_sum
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (∑ part : Option
        (Definition514SingleRoot marked.molecule marked.previousLabels),
      proposition516Equation569ComponentNonrootCount
        (SingleRoot := Definition514SingleRoot marked.molecule
          marked.previousLabels)
        parameters ell
        (definition514Equation569RetainedRootCount marked.molecule
          marked.previousLabels)
        (Definition514Equation569RetainedClassEligible parameters ell
          (definition514Equation569RetainedRootCount marked.molecule
            marked.previousLabels)
          (definition514Equation569NormalizedPreviousLabels marked.molecule
            marked.previousLabels))
        part (definition514CanonicalMarkedEquation569ComponentClasses marked part)) =
      marked.molecule.1.data.layers.nonrootLineNumber := by
  calc
    _ = ∑ part : Option
          (Definition514SingleRoot marked.molecule marked.previousLabels),
        (definition514ActualComponentNonrootLabelSet marked.molecule
          marked.previousLabels part).card := by
      apply Finset.sum_congr rfl
      intro part _
      exact
        definition514CanonicalMarkedEquation569ComponentClasses_nonrootCount
          marked part
    _ = (marked.molecule.1.labels.nonrootLabelSet
          marked.molecule.1.data.layers).card :=
      (definition514ActualComponentNonrootLabelSet_card_sum
        marked.molecule marked.previousLabels).symm
    _ = marked.molecule.1.data.layers.nonrootLineNumber :=
      LineLabeling.card_nonrootLabelSet marked.molecule.1.labels
        marked.molecule.1.data.layers

/-- C301's total-size-fiber carrier specialized to the actual C614
decomposition of one marked ambient representative. -/
abbrev Definition514CanonicalMarkedEquation569ActualClassFiber
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :=
  Proposition516Equation569ActualClassFiber
    (SingleRoot := Definition514SingleRoot marked.molecule
      marked.previousLabels)
    parameters ell
    (definition514Equation569RetainedRootCount marked.molecule
      marked.previousLabels)
    (Definition514Equation569RetainedClassEligible parameters ell
      (definition514Equation569RetainedRootCount marked.molecule
        marked.previousLabels)
      (definition514Equation569NormalizedPreviousLabels marked.molecule
        marked.previousLabels))

/-- The canonical C614 decomposition determines a genuine point of C301's
total-size fiber, at the ambient molecule's exact non-root count. -/
noncomputable def definition514CanonicalMarkedEquation569ActualClassFiber
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514CanonicalMarkedEquation569ActualClassFiber marked :=
  ⟨marked.molecule.1.data.layers.nonrootLineNumber,
    ⟨definition514CanonicalMarkedEquation569ComponentClasses marked,
      definition514CanonicalMarkedEquation569ComponentClasses_count_sum
        marked⟩⟩

@[simp]
theorem definition514CanonicalMarkedEquation569ActualClassFiber_total
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514CanonicalMarkedEquation569ActualClassFiber marked).1 =
      marked.molecule.1.data.layers.nonrootLineNumber :=
  rfl

@[simp]
theorem definition514CanonicalMarkedEquation569ActualClassFiber_classes
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514CanonicalMarkedEquation569ActualClassFiber marked).2.1 =
      definition514CanonicalMarkedEquation569ComponentClasses marked :=
  rfl

/-- Compact package of the canonical C614-to-C301 eligibility adapter.  Each
field is about the actual normalized Definition-5.11 carriers and the actual
C614 label blocks; no converse assembly is part of the package. -/
structure Definition514CanonicalMarkedEquation569EligibilityData
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) where
  classes : ∀ part : Option
      (Definition514SingleRoot marked.molecule marked.previousLabels),
    Definition514CanonicalMarkedEquation569ComponentClass marked part
  classes_eq : classes =
    definition514CanonicalMarkedEquation569ComponentClasses marked
  count_eq : ∀ part,
    proposition516Equation569ComponentNonrootCount
        (SingleRoot := Definition514SingleRoot marked.molecule
          marked.previousLabels)
        parameters ell
        (definition514Equation569RetainedRootCount marked.molecule
          marked.previousLabels)
        (Definition514Equation569RetainedClassEligible parameters ell
          (definition514Equation569RetainedRootCount marked.molecule
            marked.previousLabels)
          (definition514Equation569NormalizedPreviousLabels marked.molecule
            marked.previousLabels))
        part (classes part) =
      (definition514ActualComponentNonrootLabelSet marked.molecule
        marked.previousLabels part).card
  previousLabelCard :
    (definition514Equation569NormalizedPreviousLabels marked.molecule
      marked.previousLabels).card = marked.previousLabels.card
  retainedRootLabels :
    (definition514Equation569NormalizedRetainedMolecule marked.molecule
      marked.previousLabels).labels.rootLabelSet
        (definition514Equation569NormalizedRetainedMolecule marked.molecule
          marked.previousLabels).data.layers =
      Finset.Icc 1 (definition514Equation569RetainedRootCount marked.molecule
        marked.previousLabels)

/-- Canonical construction of this forward eligibility adapter. -/
noncomputable def definition514CanonicalMarkedEquation569EligibilityData
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514CanonicalMarkedEquation569EligibilityData marked where
  classes := definition514CanonicalMarkedEquation569ComponentClasses marked
  classes_eq := rfl
  count_eq :=
    definition514CanonicalMarkedEquation569ComponentClasses_nonrootCount marked
  previousLabelCard :=
    definition514Equation569NormalizedPreviousLabels_card marked.molecule
      marked.previousLabels
  retainedRootLabels :=
    definition514Equation569NormalizedRetainedMolecule_rootLabelSet
      marked.molecule marked.previousLabels

end

end Boltzmann.HardSphere
