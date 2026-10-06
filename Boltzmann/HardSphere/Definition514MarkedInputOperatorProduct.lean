module

public import Boltzmann.HardSphere.Definition514NormalizedSeparableOperatorProduct
public import Boltzmann.HardSphere.Definition514MarkedPenroseWeightFactorization

/-!
# Existing local lifts on the actual marked equation-(5.42) input

Proposition 5.16, printed p. 52, uses the marked input in (5.60).
The previously proved input identity on the actual component root/nonroot
assembly extends to every original normalized configuration, because the
existing root and nonroot coordinate equivalences reconstruct every point.
It is exactly the existing lifted component product, in the unchanged
singles-first and residual-last order.

Consequently arbitrary local linear operators, lifted on the actual component
supports, act on this particular marked input by the product of local outputs.
The full joint retained cumulant and the explicit E_empty = 1 convention
remain. No additional input-factorization premise is introduced. This is
not the missing identification of the ambient physical Penrose operator
with the ordered composition, nor an interchange of signed fiber sums.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

private theorem canonicalMarkedAssembly_surjective
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (z : Configuration d marked.molecule.1.data.incidence.lineCount) :
    ∃ roots nonroots,
      definition514CanonicalMarkedAssembleAmbient d marked roots nonroots = z := by
  let labels := MoleculeDataIso.canonicalNormalizedLineLabeling marked.molecule.1.data
  let split := splitMoleculeConfiguration labels z
  let roots := definition514RootConfigurationMeasurableEquiv marked.molecule
    marked.previousLabels d
  let nonroots := definition514NormalizedComponentNonrootConfigurationMeasurableEquiv
    marked.molecule marked.previousLabels d
  refine ⟨roots.symm split.1, nonroots.symm split.2, ?_⟩
  change assembleMoleculeConfiguration labels
    (roots (roots.symm split.1), nonroots (nonroots.symm split.2)) = z
  rw [roots.apply_symm_apply, nonroots.apply_symm_apply]
  exact assemble_split_moleculeConfiguration labels z

/-- The actual marked input is the existing product of local inputs on
every original configuration, not only on a supplied assembly image. -/
theorem definition514CanonicalMarkedEquation542Input_eq_componentProduct
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) :
    definition514MarkedEquation542Input d marked fA
        (cumulant.coherent.value marked.previousLabels) =
      definition514LiftedComponentMultiplierProduct marked.molecule marked.previousLabels d
        (MoleculeDataIso.canonicalNormalizedLineLabeling marked.molecule.1.data)
        (definition514CanonicalMarkedComponentLabels marked)
        (definition514CanonicalMarkedComponentEquation542Input d marked fA cumulant)
        (definition514PaperComponentOrder marked.molecule marked.previousLabels) := by
  funext z
  obtain ⟨roots, nonroots, rfl⟩ := canonicalMarkedAssembly_surjective d marked z
  rw [definition514PaperComponentMultiplierProduct_eq]
  have reader (part : Option
      (Definition514SingleRoot marked.molecule marked.previousLabels)) :
      definition514ComponentConfigurationAt marked.molecule marked.previousLabels d
        (MoleculeDataIso.canonicalNormalizedLineLabeling marked.molecule.1.data)
        part (definition514CanonicalMarkedComponentLabels marked part)
        (definition514CanonicalMarkedAssembleAmbient d marked roots nonroots) =
      definition514CanonicalMarkedAssembleComponent d marked roots nonroots part :=
    definition514CanonicalMarkedAssembleAmbient_readComponent d marked roots nonroots part
  simp_rw [reader]
  exact (definition514CanonicalMarkedEquation542Input_factorization
    d marked fA cumulant roots nonroots).trans (mul_comm _ _)

/-- The genuine lifted local operators act on the actual marked input by
their local outputs, with no assumed factorization of that input. The
physical ambient-operator decomposition is a separate obligation. -/
theorem definition514CanonicalMarkedComposeLifts_equation542Input
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (operator : ∀ part : Option
        (Definition514SingleRoot marked.molecule marked.previousLabels),
      Definition57LinearOperator (Configuration d
        (definition514ComponentPart marked.molecule marked.previousLabels
          part).data.incidence.lineCount))
    (z : Configuration d marked.molecule.1.data.incidence.lineCount) :
    definition57ComposeOperators
        ((definition514PaperComponentOrder marked.molecule marked.previousLabels).map
          fun part => definition514LiftedComponentOperator marked.molecule
            marked.previousLabels d
            (MoleculeDataIso.canonicalNormalizedLineLabeling marked.molecule.1.data)
            part (definition514CanonicalMarkedComponentLabels marked part) (operator part))
        (definition514MarkedEquation542Input d marked fA
          (cumulant.coherent.value marked.previousLabels)) z =
      definition514LiftedComponentMultiplierProduct marked.molecule marked.previousLabels d
        (MoleculeDataIso.canonicalNormalizedLineLabeling marked.molecule.1.data)
        (definition514CanonicalMarkedComponentLabels marked)
        (fun part => operator part
          (definition514CanonicalMarkedComponentEquation542Input d marked fA cumulant part))
        (definition514PaperComponentOrder marked.molecule marked.previousLabels) z := by
  rw [definition514CanonicalMarkedEquation542Input_eq_componentProduct]
  exact definition514PaperComposeNormalizedComponentLifts_separableInput
    marked.molecule marked.previousLabels
    (MoleculeDataIso.canonicalNormalizedLineLabeling marked.molecule.1.data) d
    (definition514CanonicalMarkedComponentLabels marked) operator
    (definition514CanonicalMarkedComponentEquation542Input d marked fA cumulant) z

end

end Boltzmann.HardSphere
