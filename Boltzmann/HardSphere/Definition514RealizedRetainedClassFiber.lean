module

public import Boltzmann.HardSphere.Definition514AnyRootMarkedClassFiberEquiv

/-!
# The actual retained representative in its fixed-root quotient fiber

Proposition 5.16, printed pp. 52--54, (5.61)--(5.69), retains a marked
component class with a specified literal root set. An independent RHS
realization stores its own retained representative and an equality from
that representative's actual root set to the RHS root set.

The reader below uses exactly that equality to transport the original
fixed-root quotient class. The result is the existing fixed-root fiber of
the stored root-varying retained class. No molecule, marking, or selected
representative is changed. In particular, this is not a normalization or
an invariance statement for a raw orbit average.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Definition514MarkedExactFAtRootIso

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ}

private theorem fixedClassCast_eq_fiber_mk
    {sourceRoots targetRoots : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell sourceRoots)
    (sameRoots : sourceRoots = targetRoots) :
    Eq.mp
        (congrArg (Definition514MarkedExactFAtRootClass parameters ell) sameRoots)
        (definition514MarkedExactFAtRootClass parameters ell sourceRoots marked) =
      definition514AnyRootMarkedExactFClassFiberEquiv parameters ell targetRoots
        ⟨definition514AnyRootMarkedExactFClass parameters ell
          ⟨sourceRoots, marked⟩, sameRoots⟩ := by
  cases sameRoots
  exact (definition514AnyRootMarkedExactFClassFiberEquiv_mk marked).symm

/-- The actual retained component class, transported only along its stored
literal root-set equality, is the fixed-root class determined by the RHS. -/
theorem definition514Equation561RealizedRetainedComponent_markedClass
    {Q : Finset ℕ}
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Eq.mp
        (congrArg (Definition514MarkedExactFAtRootClass parameters ell)
          realization.retainedRootLabels_eq)
        (definition514MarkedExactFAtRootClass parameters ell
          realization.retainedRepresentative.rootLabels
          realization.retainedRepresentative.marked) =
      definition514AnyRootMarkedExactFClassFiberEquiv parameters ell
        rhs.classChoice.retainedRootLabels
        ⟨rhs.classChoice.retainedClass, rhs.classChoice.retainedClass_rootLabels⟩ := by
  have sameFiber :
      (⟨definition514AnyRootMarkedExactFClass parameters ell
          realization.retainedRepresentative,
        realization.retainedRootLabels_eq⟩ :
        {c : Definition514AnyRootMarkedExactFClass parameters ell //
          definition514AnyRootMarkedExactFClassRootLabels parameters ell c =
            rhs.classChoice.retainedRootLabels}) =
        ⟨rhs.classChoice.retainedClass, rhs.classChoice.retainedClass_rootLabels⟩ :=
    Subtype.ext realization.retainedClass_eq
  exact (fixedClassCast_eq_fiber_mk realization.retainedRepresentative.marked
    realization.retainedRootLabels_eq).trans
      (congrArg (definition514AnyRootMarkedExactFClassFiberEquiv parameters ell
        rhs.classChoice.retainedRootLabels) sameFiber)

end

end Boltzmann.HardSphere
