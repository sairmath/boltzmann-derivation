module

public import Boltzmann.HardSphere.Definition537NormalizedRetainedFiberProjection
public import Boltzmann.HardSphere.Proposition512Equation537RetainedDefinition511Fibers

/-!
# The regular branch of the ambient label action

The ambient label action of the equation-(5.37) normalization was built on the
common strict retained quotient, and only its two branch-specific consequences
were proved on the error side: that being an error class survives the action,
and that the Definition-5.11 error class is unchanged.

Both branches of the retained quotient are cut out of the same quotient by
`Quotient.liftOn` of the corresponding representative predicate, so the regular
statements are the exact mirror images.  This module supplies them.

The Definition-5.11 half again needs no order condition, for the same reason as
on the error side: Definition-3.3 equivalence constrains labels only on root
lines, and the identity data isomorphism witnesses it.

With those two branch facts the regular placement-fiber correspondence follows
as well, because everything else it uses -- the action itself, its descent to
the quotient, the transport of the admissible tail subset, and the round trip
between two subsets -- was proved on the common retained quotient and applies
to either branch unchanged.

Not claimed here: the regular pointwise covariance of the source tail term, and
therefore the regular aggregate covariance boundary.  Those remain untouched.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## The source-exact regular representative predicate -/

/-- The source-exact `F_Lambda` representative predicate survives
postcomposition by a root-fixing ambient permutation.

As on the error side, every conjunct except the root-label initial segment
reads only `M.data`, which postcomposition leaves definitionally unchanged. -/
theorem Definition57ExactIsFRepresentative.postcomposeLabels
    {parameters : Definition57Parameters} {ell s : ℕ}
    {M : LabeledMolecule} {sigma : Equiv.Perm ℕ}
    (root_fixed : ∀ line : M.data.incidence.Line,
      M.data.layers.IsRootLine line → sigma (M.labels line) = M.labels line)
    (isRegular : Definition57ExactIsFRepresentative parameters ell s M) :
    Definition57ExactIsFRepresentative parameters ell s
      (M.postcomposeLabels sigma) :=
  ⟨⟨isRegular.1.1, isRegular.1.2.1,
      Definition57RootLabelsAreInitialSegment.postcomposeLabels root_fixed
        isRegular.1.2.2.1,
      isRegular.1.2.2.2.1, isRegular.1.2.2.2.2.1, isRegular.1.2.2.2.2.2⟩,
    isRegular.2⟩

/-- Postcomposition by a root-fixing ambient permutation does not change the
Definition-5.11 regular class of a representative. -/
theorem definition511FClass_postcomposeLabels
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition57ExactF parameters ell s) (sigma : Equiv.Perm ℕ)
    (root_fixed : ∀ line : M.1.data.incidence.Line,
      M.1.data.layers.IsRootLine line →
        sigma (M.1.labels line) = M.1.labels line) :
    definition511FClass parameters ell s
        ⟨M.1.postcomposeLabels sigma,
          Definition57ExactIsFRepresentative.postcomposeLabels root_fixed
            M.2⟩ =
      definition511FClass parameters ell s M :=
  Quotient.sound
    ⟨(LabeledMoleculeIso.ofPostcomposeLabels M.1 sigma root_fixed).symm⟩

/-! ## The regular branch predicate and the Definition-5.11 image -/

/-- Being a regular class survives the ambient label action. -/
theorem definition510Equation517PhysicalRetainedClassIsRegular_normalize
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters)
    (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (isRegular : Definition510Equation517PhysicalRetainedClassIsRegular
      retained) :
    Definition510Equation517PhysicalRetainedClassIsRegular
      (Definition510Equation517PhysicalRetainedClass.normalize retained sigma
        admissible) := by
  revert isRegular
  refine Quotient.inductionOn retained ?_
  intro representative isRegular
  exact Definition57PhysicalExactIsFRepresentative.postcomposeLabels
    (definition537AmbientNormalization_root_fixed admissible.fixes_root
      (Definition510Equation517PhysicalRetainedRepresentative.rootLabels_initial
        representative))
    isRegular

/-- The Definition-5.11 regular class of a retained class is unchanged by the
ambient label action. -/
theorem definition510Equation517PhysicalRegularRetainedClassToDefinition511F_normalize
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters)
    (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (isRegular : Definition510Equation517PhysicalRetainedClassIsRegular
      retained) :
    definition510Equation517PhysicalRegularRetainedClassToDefinition511F
        ⟨Definition510Equation517PhysicalRetainedClass.normalize retained sigma
            admissible,
          definition510Equation517PhysicalRetainedClassIsRegular_normalize
            retained sigma admissible isRegular⟩ =
      definition510Equation517PhysicalRegularRetainedClassToDefinition511F
        ⟨retained, isRegular⟩ := by
  revert isRegular
  refine Quotient.inductionOn retained ?_
  intro representative isRegular
  exact definition511FClass_postcomposeLabels ⟨representative.1, isRegular.1⟩
    sigma
    (definition537AmbientNormalization_root_fixed admissible.fixes_root
      (Definition510Equation517PhysicalRetainedRepresentative.rootLabels_initial
        representative))

/-! ## The regular placement-fiber correspondence -/

/-- Move a regular placement over the first admissible tail subset to one over
the second, by the equation-(5.37) normalization permutation. -/
def definition537PhysicalRegularTailPlacementFiberNormalize
    {ell s n : ℕ} {parameters : Definition57Parameters}
    {definition511Class : Definition511F parameters ell s}
    (first second :
      Definition537PhysicalRegularAdmissibleTailSubset n definition511Class)
    (placement : Definition537PhysicalRegularTailPlacementFiber first) :
    Definition537PhysicalRegularTailPlacementFiber second := by
  refine ⟨⟨⟨Definition510Equation517PhysicalRetainedClass.normalize
      placement.1.1.1
      (definition537TailSubsetNormalizationNatPermutation s first second)
      (definition537TailSubsetNormalizationNatPermutation_admissible s first
        second),
    definition510Equation517PhysicalRetainedClassIsRegular_normalize _ _ _
      placement.1.1.2⟩, ?_⟩, ?_⟩
  · exact
      (definition510Equation517PhysicalRegularRetainedClassToDefinition511F_normalize
        _ _ _ placement.1.1.2).trans placement.1.2
  · exact Subtype.ext
      (definition537PhysicalNonrootTailSubset_normalize placement.1.1.1 first
        second (congrArg Subtype.val placement.2))

/-- The equation-(5.37) regular placement fibers over any two admissible tail
subsets of one Definition-5.11 regular class are equivalent.

The round trip is the common-layer one, so the two directions are mutually
inverse for exactly the reason they are on the error branch. -/
def definition537PhysicalRegularTailPlacementFiberNormalizeEquiv
    {ell s n : ℕ} {parameters : Definition57Parameters}
    {definition511Class : Definition511F parameters ell s}
    (first second :
      Definition537PhysicalRegularAdmissibleTailSubset n definition511Class) :
    Definition537PhysicalRegularTailPlacementFiber first ≃
      Definition537PhysicalRegularTailPlacementFiber second where
  toFun placement :=
    definition537PhysicalRegularTailPlacementFiberNormalize first second
      placement
  invFun placement :=
    definition537PhysicalRegularTailPlacementFiberNormalize second first
      placement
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
