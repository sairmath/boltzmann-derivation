module

public import Boltzmann.HardSphere.Definition57PostcomposeLabelsRetainedClassAction
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517RetainedFibers

/-!
# The ambient normalization action on equation-(5.26) pair representatives

The realized regular support-transport hypothesis of the equation-(5.37)
covariance reduction asks that the ambient label action preserve membership in
the range of the paper-root pair-to-retained map.  That map is the composite of
the paper-root inclusion into the broad pair classes with the pair-to-retained
projection, so the hypothesis decomposes into an action on the paper-root
created carrier, its compatibility with the broad inclusion, and naturality of
the projection.

This module supplies the last of the three, at the level of representatives,
together with the arithmetic fact it needs.

The action itself is the one already used on retained representatives.  What is
new is that a pair representative also carries a discarded molecule whose label
set is pinned to the complement `Finset.Icc 1 N \ retained.labelSet`, and the
complement is preserved only because an admissible ambient permutation restricts
to a bijection of `Finset.Icc 1 N`.  That restriction is proved here from the
bound field alone: an injective self-map of a finite set is surjective onto it.

Nothing about the paper-root carrier is proved here, and the support hypothesis
is not discharged.  What this module removes is the projection half of the
decomposition.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false

noncomputable section

/-! ## An admissible ambient permutation restricts to `Finset.Icc 1 N` -/

/-- An admissible ambient normalization permutation maps the ambient label
window onto itself.

The bound field gives only one inclusion.  The reverse inclusion is a counting
argument: the image of a finite set under an injection has the same cardinality
as the set. -/
theorem Definition537AmbientNormalizationPermutation.image_Icc
    {N s : ℕ} {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N s sigma) :
    (Finset.Icc 1 N).image sigma = Finset.Icc 1 N := by
  classical
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro label hlabel
    obtain ⟨source, hsource, rfl⟩ := Finset.mem_image.1 hlabel
    exact admissible.maps_bound source hsource
  · exact le_of_eq
      (Finset.card_image_of_injective (Finset.Icc 1 N) sigma.injective).symm

/-- The complement of a retained label set inside the ambient window is
preserved by an admissible ambient permutation. -/
theorem Definition537AmbientNormalizationPermutation.image_sdiff_Icc
    {N s : ℕ} {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (retainedLabels : Finset ℕ) :
    (Finset.Icc 1 N \ retainedLabels).image sigma =
      Finset.Icc 1 N \ retainedLabels.image sigma := by
  classical
  rw [Finset.image_sdiff _ _ sigma.injective, admissible.image_Icc]

/-! ## The action on pair representatives -/

/-- Postcomposition by an admissible ambient permutation, as an operation on
equation-(5.26) pair representatives.

The retained half is the existing retained-representative action.  The
discarded half is plain postcomposition: every discarded certificate except the
label-complement identity depends on the molecule only through its data, which
postcomposition leaves unchanged, and the complement identity is the `Finset`
lemma above. -/
def Definition510Equation526PhysicalPairRepresentative.normalize
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters)
    (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma) :
    Definition510Equation526PhysicalPairRepresentative N ell s parameters where
  retained :=
    ⟨pair.retained.1.postcomposeLabels sigma,
      (Definition510Equation517PhysicalRetainedRepresentative.normalize
        (N := N)
        ⟨pair.retained.1, ⟨pair.retained.2, pair.retainedLabels_subset⟩⟩
        sigma admissible).2.1⟩
  retainedLabels_subset :=
    (Definition510Equation517PhysicalRetainedRepresentative.normalize
      (N := N)
      ⟨pair.retained.1, ⟨pair.retained.2, pair.retainedLabels_subset⟩⟩
      sigma admissible).2.2
  discarded := pair.discarded.postcomposeLabels sigma
  discarded_singleLayer := pair.discarded_singleLayer
  discarded_isCMolecule := pair.discarded_isCMolecule
  discarded_bounded := pair.discarded_bounded
  discardedLabels_eq := by
    classical
    rw [LabeledMolecule.postcomposeLabels_labelSet, pair.discardedLabels_eq,
      admissible.image_sdiff_Icc, LabeledMolecule.postcomposeLabels_labelSet]
  discarded_linkCount_eq_zero := pair.discarded_linkCount_eq_zero

/-- The action leaves both underlying molecule data unchanged. -/
@[simp]
theorem Definition510Equation526PhysicalPairRepresentative.normalize_retained
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters)
    (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma) :
    (Definition510Equation526PhysicalPairRepresentative.normalize pair sigma
        admissible).retained.1 =
      pair.retained.1.postcomposeLabels sigma := rfl

/-- Naturality of the retained projection at the level of representatives.

Projecting a normalized pair representative to its retained representative is
the same as normalizing the projection.  Both sides are the same molecule with
the same certificate shape, so the identity is definitional. -/
theorem Definition510Equation526PhysicalPairRepresentative.normalize_toRetained
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters)
    (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma) :
    ((Definition510Equation526PhysicalPairRepresentative.normalize pair sigma
          admissible).retained.1 :
        LabeledMolecule) =
      (Definition510Equation517PhysicalRetainedRepresentative.normalize
        (N := N)
        ⟨pair.retained.1, ⟨pair.retained.2, pair.retainedLabels_subset⟩⟩
        sigma admissible).1 := rfl

/-! ## Descent to pair classes, and naturality of the retained projection -/

/-- The action respects the componentwise physical equivalence of pair
representatives. -/
theorem Definition510Equation526PhysicalPairEquivalent.normalize
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {first second : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters}
    (equivalent : Definition510Equation526PhysicalPairEquivalent first second)
    (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma) :
    Definition510Equation526PhysicalPairEquivalent
      (Definition510Equation526PhysicalPairRepresentative.normalize first sigma
        admissible)
      (Definition510Equation526PhysicalPairRepresentative.normalize second
        sigma admissible) :=
  ⟨Boltzmann.Molecule.PhysicalLabeledMoleculeEquivalent.postcomposeLabels
      equivalent.1 sigma,
    Boltzmann.Molecule.PhysicalLabeledMoleculeEquivalent.postcomposeLabels
      equivalent.2 sigma⟩

/-- The action descends to the equation-(5.26) pair class. -/
def Definition510Equation526PhysicalPairClass.normalize
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairClass N ell s parameters)
    (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma) :
    Definition510Equation526PhysicalPairClass N ell s parameters :=
  Quotient.map
    (fun representative ↦
      Definition510Equation526PhysicalPairRepresentative.normalize
        representative sigma admissible)
    (fun _ _ equivalent ↦
      Definition510Equation526PhysicalPairEquivalent.normalize equivalent sigma
        admissible)
    pair

/-- Naturality of the retained projection on classes.

Projecting a normalized pair class is the same as normalizing the projected
retained class.  Both quotient maps act on the same underlying molecule by the
same postcomposition, so the identity holds representativewise. -/
theorem definition510Equation517PhysicalPairClassToRetainedClass_normalize
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairClass N ell s parameters)
    (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma) :
    definition510Equation517PhysicalPairClassToRetainedClass
        (Definition510Equation526PhysicalPairClass.normalize pair sigma
          admissible) =
      Definition510Equation517PhysicalRetainedClass.normalize
        (definition510Equation517PhysicalPairClassToRetainedClass pair) sigma
        admissible := by
  refine Quotient.inductionOn pair ?_
  intro representative
  rfl

end

end Boltzmann.HardSphere
