module

public import Boltzmann.HardSphere.Definition57PostcomposeLabelsCarrierInvariance
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalSubsetNormalizationCertificate

/-!
# The ambient label action on retained classes

The previous module made postcomposition by a root-fixing, bound-preserving
ambient permutation an operation on retained representatives, but its two
hypotheses were stated linewise and so depended on the representative.  This
module replaces them by a single condition on the permutation alone and
descends the resulting action to the retained quotient of equation (5.17).

The representative-independent condition is that the permutation fixes
`Finset.Icc 1 s` pointwise and maps `Finset.Icc 1 N` into itself.  Every
retained representative has its root labels equal to `Finset.Icc 1 s`, so at
any single representative the first clause and the linewise root-fixing
hypothesis say the same thing; stated on the permutation alone it says it
uniformly, which is what descent to the quotient needs.

Descent is immediate once postcomposition is seen to be functorial for
physical-label-preserving isomorphisms: the same data isomorphism works, and
the label equality is the original one with the permutation applied to both
sides.

The physical retained label set of a normalized class is then the image of the
original one, and membership in the equation-(5.37) admissible tail subset is
read off that image.

The equation-(5.37) tail-subset normalization permutation is then shown to
satisfy the admissibility condition, so it acts on retained classes.

What this module still does not do: it does not prove that the normalized
class carries the normalized tail subset, does not address the Definition-5.11
image of a normalized class, and does not touch the aggregate covariance
hypothesis `subset_eq_normalized`.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

noncomputable section

/-! ## Functoriality of postcomposition -/

/-- Postcomposition by an ambient permutation is functorial for
physical-label-preserving isomorphisms.  The data isomorphism is unchanged and
the label equality is the original one with the permutation applied. -/
def PhysicalLabeledMoleculeIso.postcomposeLabels
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) (sigma : Equiv.Perm ℕ) :
    PhysicalLabeledMoleculeIso (source.postcomposeLabels sigma)
      (target.postcomposeLabels sigma) where
  dataIso := iso.dataIso
  label_map line := congrArg sigma (iso.label_map line)

/-- The same statement for the bare equivalence relation. -/
theorem PhysicalLabeledMoleculeEquivalent.postcomposeLabels
    {source target : LabeledMolecule}
    (equivalent : PhysicalLabeledMoleculeEquivalent source target)
    (sigma : Equiv.Perm ℕ) :
    PhysicalLabeledMoleculeEquivalent (source.postcomposeLabels sigma)
      (target.postcomposeLabels sigma) := by
  rcases equivalent with ⟨iso⟩
  exact ⟨iso.postcomposeLabels sigma⟩

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Admissible ambient permutations -/

/-- The representative-independent condition under which postcomposition acts
on the retained coordinate of equation (5.17): the permutation fixes the root
label block pointwise and preserves the ambient label bound. -/
structure Definition537AmbientNormalizationPermutation (N s : ℕ)
    (sigma : Equiv.Perm ℕ) : Prop where
  /-- Every root label is fixed. -/
  fixes_root : ∀ label ∈ Finset.Icc 1 s, sigma label = label
  /-- The ambient label bound is preserved. -/
  maps_bound : ∀ label ∈ Finset.Icc 1 N, sigma label ∈ Finset.Icc 1 N

/-- A permutation fixing the root label block fixes the label of every root
line of a representative whose root labels are the initial segment. -/
theorem definition537AmbientNormalization_root_fixed
    {s : ℕ} {M : LabeledMolecule} {sigma : Equiv.Perm ℕ}
    (fixes_root : ∀ label ∈ Finset.Icc 1 s, sigma label = label)
    (initial : Definition57RootLabelsAreInitialSegment s M) :
    ∀ line : M.data.incidence.Line,
      M.data.layers.IsRootLine line →
        sigma (M.labels line) = M.labels line := by
  classical
  intro line hroot
  refine fixes_root (M.labels line) ?_
  rw [← initial, LineLabeling.rootLabelSet]
  exact Finset.mem_image.mpr
    ⟨line, (M.data.layers.mem_rootLines line).mpr hroot, rfl⟩

/-- Every retained representative has its root labels equal to the initial
segment, on either branch of its carrier disjunction. -/
theorem Definition510Equation517PhysicalRetainedRepresentative.rootLabels_initial
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :
    Definition57RootLabelsAreInitialSegment s retained.1 :=
  retained.2.1.elim (fun isRegular ↦ isRegular.1.1.2.2.1)
    (fun isError ↦ isError.1.1.2.2.1)

/-! ## The action on representatives and on classes -/

/-- Postcomposition by an admissible ambient permutation, as an operation on
retained representatives with no hypothesis depending on the representative. -/
def Definition510Equation517PhysicalRetainedRepresentative.normalize
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma) :
    Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters :=
  Definition510Equation517PhysicalRetainedRepresentative.postcomposeLabels
    retained sigma
    (definition537AmbientNormalization_root_fixed admissible.fixes_root
      (Definition510Equation517PhysicalRetainedRepresentative.rootLabels_initial
        retained))
    admissible.maps_bound

@[simp]
theorem Definition510Equation517PhysicalRetainedRepresentative.normalize_molecule
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma) :
    (Definition510Equation517PhysicalRetainedRepresentative.normalize retained
        sigma admissible).1 =
      retained.1.postcomposeLabels sigma := rfl

/-- The action descends to the retained class of equation (5.17). -/
def Definition510Equation517PhysicalRetainedClass.normalize
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters)
    (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma) :
    Definition510Equation517PhysicalRetainedClass N ell s parameters :=
  Quotient.map
    (fun representative ↦
      Definition510Equation517PhysicalRetainedRepresentative.normalize
        representative sigma admissible)
    (fun _ _ equivalent ↦
      Boltzmann.Molecule.PhysicalLabeledMoleculeEquivalent.postcomposeLabels
        equivalent sigma)
    retained

@[simp]
theorem Definition510Equation517PhysicalRetainedClass.normalize_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma) :
    Definition510Equation517PhysicalRetainedClass.normalize
        (definition510Equation517PhysicalRetainedClass retained) sigma
        admissible =
      definition510Equation517PhysicalRetainedClass
        (Definition510Equation517PhysicalRetainedRepresentative.normalize
          retained sigma admissible) := rfl

/-! ## Label sets and tail subsets of a normalized class -/

/-- The physical retained label set of a normalized class is the image of the
original retained label set. -/
theorem definition537PhysicalRetainedLabelSet_normalize
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters)
    (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma) :
    definition537PhysicalRetainedLabelSet
        (Definition510Equation517PhysicalRetainedClass.normalize retained sigma
          admissible) =
      (definition537PhysicalRetainedLabelSet retained).image sigma := by
  classical
  refine Quotient.inductionOn retained ?_
  intro representative
  exact definition537PhysicalRetainedLabelSet_postcomposeLabels representative
    sigma
    (definition537AmbientNormalization_root_fixed admissible.fixes_root
      (Definition510Equation517PhysicalRetainedRepresentative.rootLabels_initial
        representative))
    admissible.maps_bound

/-- Membership in the equation-(5.37) admissible tail subset of a normalized
class, read off the image of the original retained label set. -/
theorem definition537_mem_physicalNonrootTailSubset_normalize_iff
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (sigma : Equiv.Perm ℕ)
    (admissible :
      Definition537AmbientNormalizationPermutation (s + n) s sigma)
    (index : Fin n) :
    index ∈ definition537PhysicalNonrootTailSubset
        (Definition510Equation517PhysicalRetainedClass.normalize retained sigma
          admissible) ↔
      s + 1 + index.1 ∈
        (definition537PhysicalRetainedLabelSet retained).image sigma := by
  classical
  rw [definition537_mem_physicalNonrootTailSubset_iff,
    definition537PhysicalRetainedLabelSet_normalize]

/-! ## The equation-(5.37) normalization permutation is admissible -/

/-- The tail-subset normalization permutation of equation (5.37) is an
admissible ambient permutation at ambient count `s + n`.

Root fixing is the already proved extension lemma.  The ambient bound is
preserved because the permutation extends a permutation of the ambient label
subtype itself. -/
theorem definition537TailSubsetNormalizationNatPermutation_admissible
    (s : ℕ) {n q : ℕ} (first second : Definition537FixedCardTailSubset n q) :
    Definition537AmbientNormalizationPermutation (s + n) s
      (definition537TailSubsetNormalizationNatPermutation s first second) where
  fixes_root _ label_mem :=
    definition537TailSubsetNormalizationNatPermutation_fixes_root s first
      second label_mem
  maps_bound label label_mem := by
    have apply_eq :=
      definition537TailSubsetNormalizationNatPermutation_apply_ambient s first
        second ⟨label, label_mem⟩
    rw [apply_eq]
    exact
      (definition537OneBasedRootFixedTailSubsetPermutation s first second
        ⟨label, label_mem⟩).2

end

end Boltzmann.HardSphere
