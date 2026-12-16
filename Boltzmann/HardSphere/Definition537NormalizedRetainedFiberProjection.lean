module

public import Boltzmann.HardSphere.Definition537NormalizedTailSubsetTransport
public import Boltzmann.HardSphere.Proposition512Equation537RetainedDefinition511Fibers
public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailFibers

/-!
# The normalized class over the retained projection

The equation-(5.37) subset normalization must move a point of the
Definition-5.11 fiber over one admissible tail subset to a point of the fiber
over another.  A fiber point is a retained class carrying two pieces of data:
that it is an error class, and that its Definition-5.11 image is the given
class.  Both are now shown to survive the ambient label action.

Being an error class survives because the underlying representative predicate
does.  The Definition-5.11 image is unchanged because Definition 3.3 constrains
labels only on root lines, which the previous module established for
representatives; here that is transported through the retained-class
projection.

The module also records the composition law of the action.  Two successive
ambient permutations act as their composite, and an action that is pointwise
the identity on the physical retained label set does nothing.  These are the
two facts a round trip between the two tail subsets will need.

The round trip is then proved: the two normalization permutations compose to
the identity on every physical retained label of a class carrying the first
tail subset, because both restrict to mutually inverse maps of the two
subsets, both being built from the same increasing enumerations.

That yields the placement-fiber correspondence itself, an equivalence between
the equation-(5.37) placement fibers over any two admissible tail subsets of
one Definition-5.11 error class.

What is still missing: pointwise covariance of the source tail term under the
relabeling, which is the genuine Definition-5.7(2c) content.  The aggregate
covariance hypothesis `subset_eq_normalized` is untouched.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

noncomputable section

/-- Two successive postcompositions are the postcomposition by the
composite. -/
@[simp]
theorem LabeledMolecule.postcomposeLabels_postcomposeLabels
    (M : LabeledMolecule) (first second : Equiv.Perm ℕ) :
    (M.postcomposeLabels first).postcomposeLabels second =
      M.postcomposeLabels (first.trans second) := rfl

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## The error predicate and the Definition-5.11 image -/

/-- Being an error class survives the ambient label action. -/
theorem definition510Equation517PhysicalRetainedClassIsError_normalize
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters)
    (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (isError : Definition510Equation517PhysicalRetainedClassIsError
      retained) :
    Definition510Equation517PhysicalRetainedClassIsError
      (Definition510Equation517PhysicalRetainedClass.normalize retained sigma
        admissible) := by
  revert isError
  refine Quotient.inductionOn retained ?_
  intro representative isError
  exact Definition57PhysicalExactIsFErrorRepresentative.postcomposeLabels
    (definition537AmbientNormalization_root_fixed admissible.fixes_root
      (Definition510Equation517PhysicalRetainedRepresentative.rootLabels_initial
        representative))
    isError

/-- The Definition-5.11 error class of a retained class is unchanged by the
ambient label action. -/
theorem definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_normalize
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters)
    (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (isError : Definition510Equation517PhysicalRetainedClassIsError
      retained) :
    definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
        ⟨Definition510Equation517PhysicalRetainedClass.normalize retained sigma
            admissible,
          definition510Equation517PhysicalRetainedClassIsError_normalize
            retained sigma admissible isError⟩ =
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
        ⟨retained, isError⟩ := by
  revert isError
  refine Quotient.inductionOn retained ?_
  intro representative isError
  exact definition511FErrorClass_postcomposeLabels ⟨representative.1, isError.1⟩
    sigma
    (definition537AmbientNormalization_root_fixed admissible.fixes_root
      (Definition510Equation517PhysicalRetainedRepresentative.rootLabels_initial
        representative))

/-! ## Composition law of the action -/

/-- Admissible ambient permutations compose. -/
theorem Definition537AmbientNormalizationPermutation.trans
    {N s : ℕ} {first second : Equiv.Perm ℕ}
    (firstAdmissible : Definition537AmbientNormalizationPermutation N s first)
    (secondAdmissible :
      Definition537AmbientNormalizationPermutation N s second) :
    Definition537AmbientNormalizationPermutation N s (first.trans second) where
  fixes_root label label_mem := by
    change second (first label) = label
    rw [firstAdmissible.fixes_root label label_mem,
      secondAdmissible.fixes_root label label_mem]
  maps_bound label label_mem :=
    secondAdmissible.maps_bound (first label)
      (firstAdmissible.maps_bound label label_mem)

/-- Two successive actions are the action of the composite permutation. -/
theorem Definition510Equation517PhysicalRetainedClass.normalize_normalize
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters)
    {first second : Equiv.Perm ℕ}
    (firstAdmissible : Definition537AmbientNormalizationPermutation N s first)
    (secondAdmissible :
      Definition537AmbientNormalizationPermutation N s second) :
    Definition510Equation517PhysicalRetainedClass.normalize
        (Definition510Equation517PhysicalRetainedClass.normalize retained first
          firstAdmissible)
        second secondAdmissible =
      Definition510Equation517PhysicalRetainedClass.normalize retained
        (first.trans second)
        (firstAdmissible.trans secondAdmissible) := by
  refine Quotient.inductionOn retained ?_
  intro _
  rfl

/-- An action that is pointwise the identity on the physical retained label
set does nothing. -/
theorem Definition510Equation517PhysicalRetainedClass.normalize_eq_self
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters)
    (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (pointwise : ∀ label ∈ definition537PhysicalRetainedLabelSet retained,
      sigma label = label) :
    Definition510Equation517PhysicalRetainedClass.normalize retained sigma
        admissible = retained := by
  revert pointwise
  refine Quotient.inductionOn retained ?_
  intro representative pointwise
  refine Quotient.sound ⟨?_⟩
  refine
    { dataIso := MoleculeDataIso.refl representative.1.data
      label_map := ?_ }
  intro line
  change representative.1.labels
      ((RawIncidenceIso.refl representative.1.data.incidence).lineEquiv line) =
    sigma (representative.1.labels line)
  rw [RawIncidenceIso.refl_lineEquiv_apply]
  exact
    (pointwise (representative.1.labels line)
      ((LineLabeling.mem_labelSet representative.1.labels
        (representative.1.labels line)).mpr ⟨line, rfl⟩)).symm

/-! ## The round trip between two admissible tail subsets -/

/-- The selected subset equivalences of the two directions are mutually
inverse, because both are built from the same increasing enumerations. -/
theorem definition537TailSubsetEquiv_leftInverse
    {n q : ℕ} (first second : Definition537FixedCardTailSubset n q)
    (point : first.1) :
    definition537TailSubsetEquiv second first
        (definition537TailSubsetEquiv first second point) = point := by
  show (definition537TailSubsetOrderIso second first)
      ((definition537TailSubsetOrderIso first second) point) = point
  rw [definition537TailSubsetOrderIso, definition537TailSubsetOrderIso]
  simp

/-- On the first subset the two tail permutations are mutually inverse. -/
theorem definition537TailSubsetPermutation_leftInverse
    {n q : ℕ} (first second : Definition537FixedCardTailSubset n q)
    (index : Fin n) (index_mem : index ∈ first.1) :
    definition537TailSubsetPermutation second first
        (definition537TailSubsetPermutation first second index) = index := by
  have forward :
      definition537TailSubsetPermutation first second index =
        (definition537TailSubsetEquiv first second
          ⟨index, index_mem⟩).1 :=
    Equiv.extendSubtype_apply_of_mem
      (definition537TailSubsetEquiv first second) index index_mem
  have image_mem :
      (definition537TailSubsetEquiv first second ⟨index, index_mem⟩).1 ∈
        second.1 :=
    (definition537TailSubsetEquiv first second ⟨index, index_mem⟩).2
  have backward :
      definition537TailSubsetPermutation second first
          ((definition537TailSubsetEquiv first second
            ⟨index, index_mem⟩).1) =
        (definition537TailSubsetEquiv second first
          ⟨(definition537TailSubsetEquiv first second
            ⟨index, index_mem⟩).1, image_mem⟩).1 :=
    Equiv.extendSubtype_apply_of_mem
      (definition537TailSubsetEquiv second first) _ image_mem
  rw [forward, backward]
  exact congrArg Subtype.val
    (definition537TailSubsetEquiv_leftInverse first second
      ⟨index, index_mem⟩)

/-- On every physical retained label of a class carrying the first tail
subset, the two normalization permutations compose to the identity. -/
theorem definition537TailSubsetNormalizationNatPermutation_roundTrip_apply
    {ell s n q : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (first second : Definition537FixedCardTailSubset n q)
    (carries : definition537PhysicalNonrootTailSubset retained = first.1)
    (label : ℕ)
    (label_mem : label ∈ definition537PhysicalRetainedLabelSet retained) :
    definition537TailSubsetNormalizationNatPermutation s second first
        (definition537TailSubsetNormalizationNatPermutation s first second
          label) = label := by
  classical
  have label_bounds :=
    Finset.mem_Icc.mp
      (definition537PhysicalRetainedLabelSet_subset_Icc retained label_mem)
  by_cases root_label : label ≤ s
  · have root_mem : label ∈ Finset.Icc 1 s :=
      Finset.mem_Icc.mpr ⟨label_bounds.1, root_label⟩
    rw [definition537TailSubsetNormalizationNatPermutation_fixes_root s first
        second root_mem,
      definition537TailSubsetNormalizationNatPermutation_fixes_root s second
        first root_mem]
  · have source_lt : label - (s + 1) < n := by omega
    have source_value : label = s + 1 + (label - (s + 1)) := by omega
    have source_mem : (⟨label - (s + 1), source_lt⟩ : Fin n) ∈ first.1 := by
      rw [← carries, definition537_mem_physicalNonrootTailSubset_iff,
        ← source_value]
      exact label_mem
    have forward :=
      definition537TailSubsetNormalizationNatPermutation_tail s first second
        (⟨label - (s + 1), source_lt⟩ : Fin n)
    have backward :=
      definition537TailSubsetNormalizationNatPermutation_tail s second first
        (definition537TailSubsetPermutation first second
          ⟨label - (s + 1), source_lt⟩)
    have inverse :=
      definition537TailSubsetPermutation_leftInverse first second
        (⟨label - (s + 1), source_lt⟩ : Fin n) source_mem
    rw [← source_value] at forward
    rw [forward, backward, inverse]
    show s + 1 + (label - (s + 1)) = label
    omega

/-- Normalizing to the second tail subset and back is the identity on any
retained class carrying the first tail subset. -/
theorem Definition510Equation517PhysicalRetainedClass.normalize_roundTrip
    {ell s n q : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (first second : Definition537FixedCardTailSubset n q)
    (carries : definition537PhysicalNonrootTailSubset retained = first.1) :
    Definition510Equation517PhysicalRetainedClass.normalize
        (Definition510Equation517PhysicalRetainedClass.normalize retained
          (definition537TailSubsetNormalizationNatPermutation s first second)
          (definition537TailSubsetNormalizationNatPermutation_admissible s
            first second))
        (definition537TailSubsetNormalizationNatPermutation s second first)
        (definition537TailSubsetNormalizationNatPermutation_admissible s second
          first) =
      retained := by
  rw [Definition510Equation517PhysicalRetainedClass.normalize_normalize]
  refine Definition510Equation517PhysicalRetainedClass.normalize_eq_self
    retained _ _ ?_
  intro label label_mem
  exact definition537TailSubsetNormalizationNatPermutation_roundTrip_apply
    retained first second carries label label_mem

/-! ## The placement-fiber correspondence -/

/-- Move a placement over the first admissible tail subset to one over the
second, by the equation-(5.37) normalization permutation. -/
def definition537PhysicalErrorTailPlacementFiberNormalize
    {ell s n : ℕ} {parameters : Definition57Parameters}
    {definition511Class : Definition511FError parameters ell s}
    (first second :
      Definition537PhysicalErrorAdmissibleTailSubset n definition511Class)
    (placement : Definition537PhysicalErrorTailPlacementFiber first) :
    Definition537PhysicalErrorTailPlacementFiber second := by
  refine ⟨⟨⟨Definition510Equation517PhysicalRetainedClass.normalize
      placement.1.1.1
      (definition537TailSubsetNormalizationNatPermutation s first second)
      (definition537TailSubsetNormalizationNatPermutation_admissible s first
        second),
    definition510Equation517PhysicalRetainedClassIsError_normalize _ _ _
      placement.1.1.2⟩, ?_⟩, ?_⟩
  · exact
      (definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_normalize
        _ _ _ placement.1.1.2).trans placement.1.2
  · exact Subtype.ext
      (definition537PhysicalNonrootTailSubset_normalize placement.1.1.1 first
        second (congrArg Subtype.val placement.2))

/-- The equation-(5.37) placement fibers over any two admissible tail subsets
of one Definition-5.11 error class are equivalent.

The two directions are the two normalization permutations, and they are
mutually inverse because both restrict to mutually inverse maps of the two
subsets. -/
def definition537PhysicalErrorTailPlacementFiberNormalizeEquiv
    {ell s n : ℕ} {parameters : Definition57Parameters}
    {definition511Class : Definition511FError parameters ell s}
    (first second :
      Definition537PhysicalErrorAdmissibleTailSubset n definition511Class) :
    Definition537PhysicalErrorTailPlacementFiber first ≃
      Definition537PhysicalErrorTailPlacementFiber second where
  toFun placement :=
    definition537PhysicalErrorTailPlacementFiberNormalize first second placement
  invFun placement :=
    definition537PhysicalErrorTailPlacementFiberNormalize second first placement
  left_inv placement := by
    refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    exact Definition510Equation517PhysicalRetainedClass.normalize_roundTrip
      placement.1.1.1 first second (congrArg Subtype.val placement.2)
  right_inv placement := by
    refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    exact Definition510Equation517PhysicalRetainedClass.normalize_roundTrip
      placement.1.1.1 second first (congrArg Subtype.val placement.2)

end

end Boltzmann.HardSphere
