module

public import Boltzmann.HardSphere.Definition514MarkedComponentInverseAssembly

/-!
# A literal-root fiber of the root-varying marked quotient

The retained class in Proposition 5.16, (5.61)--(5.69), printed pp. 52--54,
has a specified literal root set. The root-varying marked quotient already
preserves that set under its genuine marked isomorphisms. Its fiber at H
is therefore equivalent to the existing fixed-H marked quotient, without
normalizing labels, selecting a representative, or weakening isomorphism.

The fixed-to-varying map merely stores H beside the same marked object.
Both quotient relations retain exactly the same molecule isomorphism and
linewise previous-marking law. Injectivity and surjectivity below are
proved from those fields and quotient induction, not assumed.

The final eligibility reader retains the EXISTING existential qualification
and identifies an actual fixed-H representative witnessing it. It does not
assert qualification of every representative, invariance of an old raw
orbit weight, or any infinite-sum factorization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Definition514MarkedExactFAtRootIso

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {H : Finset ℕ}

private def fixedMarkedClassToRootFiber
    (parameters : Definition57Parameters) (ell : ℕ) (H : Finset ℕ) :
    Definition514MarkedExactFAtRootClass parameters ell H →
      {c : Definition514AnyRootMarkedExactFClass parameters ell //
        definition514AnyRootMarkedExactFClassRootLabels parameters ell c = H} :=
  Quotient.lift
    (fun marked ↦ ⟨definition514AnyRootMarkedExactFClass parameters ell
      ⟨H, marked⟩, rfl⟩)
    (by
      intro source target equivalent
      obtain ⟨iso⟩ := equivalent
      apply Subtype.ext
      exact Quotient.sound ⟨{
        moleculeIso := iso.moleculeIso
        previous_mem_map := iso.previous_mem_map }⟩)

private theorem fixedMarkedClassToRootFiber_injective :
    Function.Injective (fixedMarkedClassToRootFiber parameters ell H) := by
  intro first second
  refine Quotient.inductionOn₂ first second ?_
  intro source target equal
  obtain ⟨iso⟩ := Quotient.exact (congrArg Subtype.val equal)
  apply Quotient.sound
  exact ⟨{
    moleculeIso := iso.moleculeIso
    previous_mem_map := iso.previous_mem_map }⟩

private theorem fixedMarkedClassToRootFiber_surjective :
    Function.Surjective (fixedMarkedClassToRootFiber parameters ell H) := by
  rintro ⟨c, rootEq⟩
  revert rootEq
  refine Quotient.inductionOn c ?_
  intro representative rootEq
  rcases representative with ⟨roots, marked⟩
  change roots = H at rootEq
  subst roots
  exact ⟨definition514MarkedExactFAtRootClass parameters ell H marked,
    Subtype.ext rfl⟩

/-- The actual literal-H fiber of the root-varying quotient is precisely
the original fixed-H marked quotient. No normalization premise is needed. -/
def definition514AnyRootMarkedExactFClassFiberEquiv
    (parameters : Definition57Parameters) (ell : ℕ) (H : Finset ℕ) :
    {c : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell c = H} ≃
      Definition514MarkedExactFAtRootClass parameters ell H :=
  (Equiv.ofBijective (fixedMarkedClassToRootFiber parameters ell H)
    ⟨fixedMarkedClassToRootFiber_injective,
      fixedMarkedClassToRootFiber_surjective⟩).symm

/-- A displayed original marked representative has exactly its existing
fixed-root class after passing from the root-varying fiber. -/
theorem definition514AnyRootMarkedExactFClassFiberEquiv_mk
    (marked : Definition514MarkedExactFAtRoot parameters ell H) :
    definition514AnyRootMarkedExactFClassFiberEquiv parameters ell H
        ⟨definition514AnyRootMarkedExactFClass parameters ell ⟨H, marked⟩, rfl⟩ =
      definition514MarkedExactFAtRootClass parameters ell H marked := by
  exact (definition514AnyRootMarkedExactFClassFiberEquiv parameters ell H).apply_symm_apply
    (definition514MarkedExactFAtRootClass parameters ell H marked)

/-- The inverse stores the same literal root set and the same marked
representative; it does not choose or relabel a replacement. -/
theorem definition514AnyRootMarkedExactFClassFiberEquiv_symm_mk
    (marked : Definition514MarkedExactFAtRoot parameters ell H) :
    (definition514AnyRootMarkedExactFClassFiberEquiv parameters ell H).symm
        (definition514MarkedExactFAtRootClass parameters ell H marked) =
      ⟨definition514AnyRootMarkedExactFClass parameters ell ⟨H, marked⟩, rfl⟩ :=
  rfl

/-- Existing retained eligibility is exactly witnessed by an actual
fixed-H representative of the corresponding original marked class. This
does not introduce a new eligibility predicate or a normalization choice. -/
theorem definition514AnyRootMarkedExactFClassFiberEquiv_eligible_iff
    (c : {c : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell c = H}) :
    Definition514Equation561RetainedClassEligible parameters ell c.1 ↔
      ∃ marked : Definition514MarkedExactFAtRoot parameters ell H,
        definition514MarkedExactFAtRootClass parameters ell H marked =
            definition514AnyRootMarkedExactFClassFiberEquiv parameters ell H c ∧
          Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels := by
  constructor
  · rintro ⟨representative, sameClass, qualified⟩
    have rootsEq : representative.rootLabels = H := by
      calc
        _ = definition514AnyRootMarkedExactFClassRootLabels parameters ell
            (definition514AnyRootMarkedExactFClass parameters ell representative) := rfl
        _ = definition514AnyRootMarkedExactFClassRootLabels parameters ell c.1 :=
          congrArg (definition514AnyRootMarkedExactFClassRootLabels parameters ell) sameClass
        _ = H := c.2
    rcases representative with ⟨roots, marked⟩
    change roots = H at rootsEq
    subst roots
    refine ⟨marked, ?_, qualified⟩
    have sameFiber :
        (⟨definition514AnyRootMarkedExactFClass parameters ell ⟨H, marked⟩, rfl⟩ :
          {c : Definition514AnyRootMarkedExactFClass parameters ell //
            definition514AnyRootMarkedExactFClassRootLabels parameters ell c = H}) = c :=
      Subtype.ext sameClass
    exact (definition514AnyRootMarkedExactFClassFiberEquiv_mk marked).symm.trans
      (congrArg (definition514AnyRootMarkedExactFClassFiberEquiv parameters ell H) sameFiber)
  · rintro ⟨marked, sameClass, qualified⟩
    refine ⟨⟨H, marked⟩, ?_, qualified⟩
    have sameFiber :=
      (congrArg (definition514AnyRootMarkedExactFClassFiberEquiv parameters ell H).symm
        sameClass).trans
          ((definition514AnyRootMarkedExactFClassFiberEquiv parameters ell H).symm_apply_apply c)
    exact congrArg Subtype.val sameFiber

end

end Boltzmann.HardSphere
