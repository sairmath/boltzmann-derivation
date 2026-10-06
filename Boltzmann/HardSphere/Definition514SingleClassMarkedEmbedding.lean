module

public import Boltzmann.HardSphere.Definition514MarkedOrbitProductReindexing

/-!
# Empty marking of an original Definition-5.11 single-root class

Definition 5.11, printed p. 48, and the single-component factors in
(5.61), (5.65), and (5.69), printed pp. 52--54, use the original one-root
quotient. Its representative acquires the empty previous-label marking
without changing its molecule, labels, or literal root set `Icc 1 1`.

The quotient map below descends by the genuine original labeled-molecule
isomorphism: both marking-membership propositions are false. Every actual
single slot of any existing independent RHS realization has exactly this
marked class, by its own stored single-class equality. No choice of a new
representative, complete-label normalization, raw-weight invariance, or
operator identity is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Add the empty previous marking to the original single-root quotient,
preserving its exact molecule data and the paper root carrier `Icc 1 1`. -/
def definition514SingleClassMarkedEmbedding
    (parameters : Definition57Parameters) (ell : ℕ) :
    Definition511T parameters ell →
      Definition514MarkedExactFAtRootClass parameters ell (Finset.Icc 1 1) :=
  Quotient.lift
    (fun representative ↦ definition514MarkedExactFAtRootClass parameters ell
      (Finset.Icc 1 1) {
        molecule := ⟨representative.1,
          (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1
            representative.1).mpr representative.2⟩
        previousLabels := ∅
        previousLabels_subset := Finset.empty_subset _ })
    (by
      intro source target equivalent
      obtain ⟨iso⟩ := equivalent
      apply Quotient.sound
      refine ⟨{ moleculeIso := iso, previous_mem_map := ?_ }⟩
      intro line
      change _ ∈ (∅ : Finset ℕ) ↔ _ ∈ (∅ : Finset ℕ)
      simp only [Finset.notMem_empty])

variable {parameters : Definition57Parameters} {ell : ℕ}

/-- On an original representative the map is the literal empty-marked
class, not the class of a normalized or otherwise reselected molecule. -/
theorem definition514SingleClassMarkedEmbedding_mk
    (representative : Definition57ExactF parameters ell 1) :
    definition514SingleClassMarkedEmbedding parameters ell
        (definition511FClass parameters ell 1 representative) =
      definition514MarkedExactFAtRootClass parameters ell (Finset.Icc 1 1) {
        molecule := ⟨representative.1,
          (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1
            representative.1).mpr representative.2⟩
        previousLabels := ∅
        previousLabels_subset := Finset.empty_subset _ } :=
  rfl

/-- The actual single component of any realization has the marked class
determined solely by the original independent single-root class. -/
theorem definition514Equation561RealizedSingleComponent_markedClass
    {Q : Finset ℕ}
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice) :
    definition514MarkedExactFAtRootClass parameters ell (Finset.Icc 1 1)
        (definition514Equation561RealizedMarkedComponent realization (some root)) =
      definition514SingleClassMarkedEmbedding parameters ell
        (rhs.classChoice.singleClasses root) := by
  exact congrArg (definition514SingleClassMarkedEmbedding parameters ell)
    (realization.singleClass_eq root)

end

end Boltzmann.HardSphere
