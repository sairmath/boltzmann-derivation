module

public import Boltzmann.HardSphere.Definition537ForwardMapNormalizationNaturality
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517PaperRootSupport

/-!
# Transport of realized paper-root support along the ambient action

The last link of the regular equation-(5.37) support decomposition.

Realized retained support is membership in the range of a composite: the
paper-root realized regular pair carrier includes into the broad regular pair
classes, and those project to retained classes.  The realized pair carrier is
itself the range of the equation-(5.26) forward map on paper-root created
classes.

Every link of that chain now has an ambient action and a naturality statement,
so realized membership transports.  The pieces are the created-class action and
its paper-root restriction, the forward-map naturality, the pair-class action,
and the retained projection naturality.  The one genuinely new ingredient here
is that the regular/error classification is preserved, which follows because the
classification reads only the retained representative and the physical
`F_Lambda` predicate survives a root-fixing permutation.

What this changes, stated exactly.  It does not make anything unconditional.
`Definition537PhysicalPaperRootRealizedRegularNormalizationSupport` stops being
an assumption of its own and becomes a consequence, but only of the
creation-trace transport obligation, which is supplied here as the two named
hypotheses that record it at the existential and raw-data levels.  Those two are
one obligation seen twice, and it is strictly more primitive than the support
condition it replaces: it lives at equations (5.25)--(5.26), where the paper has
content, rather than at a `Set.range` in the (5.37) layer.  The assumption count
does not go down.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false

noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

/-! ## The regular classification survives the action -/

/-- The regular/error classification of a printed-pair class is preserved by an
admissible ambient permutation.

The classification reads only the retained representative, through the physical
`F_Lambda` predicate, and that predicate survives a permutation fixing every
root label. -/
theorem Definition510Equation526PhysicalPairClassIsRegular_normalize
    {sigma : Equiv.Perm ℕ}
    (pairClass : Definition510Equation526PhysicalPairClass N ell s parameters)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (isRegular :
      Definition510Equation526PhysicalPairClassIsRegular pairClass) :
    Definition510Equation526PhysicalPairClassIsRegular
      (Definition510Equation526PhysicalPairClass.normalize pairClass sigma
        admissible) := by
  refine Quotient.inductionOn pairClass
    (motive := fun candidate ↦
      Definition510Equation526PhysicalPairClassIsRegular candidate →
        Definition510Equation526PhysicalPairClassIsRegular
          (Definition510Equation526PhysicalPairClass.normalize candidate sigma
            admissible))
    ?_ isRegular
  intro pair isFRepresentative
  exact Definition57PhysicalExactIsFRepresentative.postcomposeLabels
    (definition537AmbientNormalization_root_fixed admissible.fixes_root
      isFRepresentative.1.1.2.2.1)
    isFRepresentative

/-! ## The realized pair carrier is preserved -/

/-- The exact paper-root realized range of the equation-(5.26) forward map is
closed under the ambient action.

The witness is the normalized paper-root created class, and the forward map is
evaluated there by its naturality. -/
theorem definition510Equation526PhysicalPaperRootRealizedPairClass_normalize_mem
    {sigma : Equiv.Perm ℕ}
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (invariant : Definition510Equation525PhysicalCreatedPredicateAmbientInvariant
      N ell s parameters s_le_N sigma)
    (transport : Definition510Equation526PhysicalSplitAmbientTransport
      N ell s parameters s_le_N sigma admissible invariant)
    {pairClass : Definition510Equation526PhysicalPairClass N ell s parameters}
    (realized : pairClass ∈
      Definition510Equation526PhysicalPaperRootRealizedPairClass
        N ell s parameters s_le_N two_le_Lambda) :
    Definition510Equation526PhysicalPairClass.normalize pairClass sigma
        admissible ∈
      Definition510Equation526PhysicalPaperRootRealizedPairClass
        N ell s parameters s_le_N two_le_Lambda := by
  obtain ⟨createdClass, forward_eq⟩ := realized
  refine ⟨Definition510Equation525PhysicalPaperRootCreatedClass.normalize
    admissible invariant createdClass, ?_⟩
  have naturality :=
    definition510Equation526PhysicalForwardMap_normalize two_le_Lambda
      admissible invariant transport createdClass.1
  simp only [definition510Equation526PhysicalPaperRootForwardMap] at forward_eq ⊢
  exact naturality.trans
    (congrArg
      (fun candidate ↦
        Definition510Equation526PhysicalPairClass.normalize candidate sigma
          admissible)
      forward_eq)

/-! ## The realized regular pair carrier and its retained image -/

/-- The ambient action on the paper-root realized regular pair carrier. -/
def Definition510Equation517PhysicalPaperRootRealizedRegularPairClass.normalize
    {sigma : Equiv.Perm ℕ}
    {two_le_Lambda : 2 ≤ parameters.Lambda}
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (invariant : Definition510Equation525PhysicalCreatedPredicateAmbientInvariant
      N ell s parameters s_le_N sigma)
    (transport : Definition510Equation526PhysicalSplitAmbientTransport
      N ell s parameters s_le_N sigma admissible invariant)
    (pairClass : Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
      N ell s parameters s_le_N two_le_Lambda) :
    Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
      N ell s parameters s_le_N two_le_Lambda :=
  ⟨⟨Definition510Equation526PhysicalPairClass.normalize pairClass.1.1 sigma
      admissible,
    definition510Equation526PhysicalPaperRootRealizedPairClass_normalize_mem
      two_le_Lambda admissible invariant transport pairClass.1.2⟩,
    Definition510Equation526PhysicalPairClassIsRegular_normalize pairClass.1.1
      admissible pairClass.2⟩

/-- The paper-root pair-to-retained map is natural for the ambient action. -/
theorem definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained_normalize
    {sigma : Equiv.Perm ℕ}
    {two_le_Lambda : 2 ≤ parameters.Lambda}
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (invariant : Definition510Equation525PhysicalCreatedPredicateAmbientInvariant
      N ell s parameters s_le_N sigma)
    (transport : Definition510Equation526PhysicalSplitAmbientTransport
      N ell s parameters s_le_N sigma admissible invariant)
    (pairClass : Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
      N ell s parameters s_le_N two_le_Lambda) :
    (definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
        two_le_Lambda
        (Definition510Equation517PhysicalPaperRootRealizedRegularPairClass.normalize
          admissible invariant transport pairClass)).1 =
      Definition510Equation517PhysicalRetainedClass.normalize
        (definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
          two_le_Lambda pairClass).1
        sigma admissible :=
  definition510Equation517PhysicalPairClassToRetainedClass_normalize
    pairClass.1.1 sigma admissible

end

end Boltzmann.HardSphere
