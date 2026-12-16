module

public import Boltzmann.HardSphere.Definition537CreatedClassNormalization
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526ForwardMap

/-!
# Naturality of the equation-(5.26) forward map for the ambient action

The third step of the regular equation-(5.37) support decomposition.  The
projection naturality and the action on paper-root created classes are already
available; what is still needed is that the equation-(5.26) forward map commutes
with the ambient label action.

A correction to how the remaining work was described.  The previous step listed
two outstanding obligations, creation-trace transport for the created predicate
and naturality of the selected split, as if they were independent.  Reading the
split boundary shows they are not.  A split boundary carries the physical source
representative, an overlap schedule over its underlying base, a creation trace
over that base and schedule, and a retained/discarded restriction realization
over that trace.  Relabeling a split therefore means relabeling the base and
transporting schedule, trace, and realization along with it -- the same
primitive obligation as before, now at the level of raw data rather than of an
existential.  There is one open obligation here, not two.

What this module does.  The forward map is defined through a selected split, so
naturality cannot be checked against the selection: the selection is a choice
and commutes with nothing.  The route is the quotient-level choice-independence
theorem, which identifies the forward map with the pair projection of *every*
explicit split boundary.  Given a transport of split boundaries -- stated below,
not proved -- naturality of the forward map follows, and the proof never has to
look at the selection.

The transport hypothesis is stated in terms of the already-assumed created
predicate invariance, so it introduces no circularity: the created-class action
exists as soon as that invariance is supplied, and the transport then only has
to produce, for each split, some split whose two projections are the normalized
projections of the original.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false

noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

/-! ## The split-transport obligation -/

/-- Every explicit equation-(5.25)--(5.26) split boundary has a relabeled
companion whose created and printed-pair projections are the normalizations of
the original projections.

Not proved.  A split boundary carries a source representative, an overlap
schedule over its underlying physical base, a creation trace over that base and
schedule, and a retained/discarded restriction realization over that trace.
Producing the companion means relabeling the base and transporting all three
along with it.  That is the creation-trace transport obligation of the
development, in raw-data form; it is the same obligation that
`Definition510Equation525PhysicalCreatedPredicateAmbientInvariant` records at
the level of the existential, not an additional one. -/
def Definition510Equation526PhysicalSplitAmbientTransport
    (N ell s : ℕ) (parameters : Definition57Parameters) (s_le_N : s ≤ N)
    (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (invariant : Definition510Equation525PhysicalCreatedPredicateAmbientInvariant
      N ell s parameters s_le_N sigma) : Prop :=
  ∀ split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N,
    ∃ transported : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N,
      definition510Equation526PhysicalSplitCreatedProjection transported =
          Definition510Equation525PhysicalCreatedClass.normalize invariant
            (definition510Equation526PhysicalSplitCreatedProjection split) ∧
        definition510Equation526PhysicalSplitPairProjection transported =
          Definition510Equation526PhysicalPairClass.normalize
            (definition510Equation526PhysicalSplitPairProjection split) sigma
            admissible

/-! ## Naturality of the forward map -/

/-- The equation-(5.26) forward map commutes with the ambient label action,
given the split transport.

The selected split above the input class is never inspected.  Its transported
companion lies above the normalized class, and the choice-independence theorem
evaluates the forward map there. -/
theorem definition510Equation526PhysicalForwardMap_normalize
    {sigma : Equiv.Perm ℕ}
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (invariant : Definition510Equation525PhysicalCreatedPredicateAmbientInvariant
      N ell s parameters s_le_N sigma)
    (transport : Definition510Equation526PhysicalSplitAmbientTransport
      N ell s parameters s_le_N sigma admissible invariant)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N) :
    definition510Equation526PhysicalForwardMap two_le_Lambda
        (Definition510Equation525PhysicalCreatedClass.normalize invariant
          createdClass) =
      Definition510Equation526PhysicalPairClass.normalize
        (definition510Equation526PhysicalForwardMap two_le_Lambda createdClass)
        sigma admissible := by
  obtain ⟨transported, created_eq, pair_eq⟩ :=
    transport
      (definition510Equation526PhysicalSelectedSplit two_le_Lambda
        createdClass)
  have selected_created :
      definition510Equation526PhysicalSplitCreatedProjection
          (definition510Equation526PhysicalSelectedSplit two_le_Lambda
            createdClass) =
        createdClass :=
    definition510Equation526PhysicalSelectedSplit_createdProjection
      two_le_Lambda createdClass
  have transported_created :
      definition510Equation526PhysicalSplitCreatedProjection transported =
        Definition510Equation525PhysicalCreatedClass.normalize invariant
          createdClass := by
    rw [created_eq, selected_created]
  calc
    definition510Equation526PhysicalForwardMap two_le_Lambda
        (Definition510Equation525PhysicalCreatedClass.normalize invariant
          createdClass)
        = definition510Equation526PhysicalForwardMap two_le_Lambda
            (definition510Equation526PhysicalSplitCreatedProjection
              transported) := by
          rw [transported_created]
      _ = definition510Equation526PhysicalSplitPairProjection transported :=
          definition510Equation526PhysicalForwardMap_createdProjection
            two_le_Lambda transported
      _ = Definition510Equation526PhysicalPairClass.normalize
            (definition510Equation526PhysicalSplitPairProjection
              (definition510Equation526PhysicalSelectedSplit two_le_Lambda
                createdClass))
            sigma admissible := pair_eq
      _ = Definition510Equation526PhysicalPairClass.normalize
            (definition510Equation526PhysicalForwardMap two_le_Lambda
              createdClass)
            sigma admissible := rfl

end

end Boltzmann.HardSphere
