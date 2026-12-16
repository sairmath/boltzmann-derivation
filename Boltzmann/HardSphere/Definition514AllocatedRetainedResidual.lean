module

public import Boltzmann.HardSphere.Definition514AllocatedComponentQualification

/-!
# Every actual allocated retained root is canonically residual

Source: locked `2408.07818v3`, Definition 5.14 and Remark 5.15,
printed p. 49, and Proposition 5.16's single/non-single component split
preceding (5.58)–(5.61), printed p. 52.

The original retained qualification is transported by C1024.  Here its
literal all-atom connectivity is converted to exact complete-component
ownership using the certified single-layer bridge.  A discarded component
would have exactly one root and no previous-label line, contradicting
either alternative of the actual root-descent condition.  Equality of
line identities remains a separate case, so atom-free marked roots are
included without an invented connectivity witness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
variable {rhs : Definition514Equation561IndependentRHS parameters ell Q}

/-- Every original root of the actually allocated retained molecule lies
in its canonical residual relative to the actual allocated previous labels.
No qualification or target-component premise is supplied. -/
theorem definition514Equation561AllocatedRetained_root_mem_canonicalResidual
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : (definition514Equation561AllocatedRetainedMolecule realization
      ).data.incidence.Line)
    (hroot : (definition514Equation561AllocatedRetainedMolecule realization
      ).data.layers.IsRootLine root) :
    definition57ExactComponentOfLine
        (definition514Equation561AllocatedRetainedMolecule realization) root ∈
      definition514CanonicalResidualComponents
        (definition514Equation561AllocatedRetainedMolecule realization)
        (definition514Equation561AllocatedPreviousLabels realization) := by
  classical
  let M := definition514Equation561AllocatedRetainedMolecule realization
  let previous := definition514Equation561AllocatedPreviousLabels realization
  let exactM : Definition57ExactFAtRoot parameters ell rhs.classChoice.retainedRootLabels :=
    ⟨M, definition514Equation561AllocatedRetainedMolecule_exact realization⟩
  have qualified : Definition514RootDescendsIntoLabels M previous :=
    definition514Equation561AllocatedRetained_rootDescends realization
  have ownerOfShare (first second : M.data.incidence.Line)
      (share : Definition514LinesShareComponent M.data first second) :
      definition57ExactComponentOfLine M first =
        definition57ExactComponentOfLine M second := by
    apply (definition57320_componentOfLine_eq_iff_eq_or_linesConnectedVia
      exactM.2.1.2.1 first second).mpr
    simpa only [Definition514LinesShareComponent,
      definition57320_atomsAt_top_eq_atomFinset exactM.2.1.2.1] using share
  by_contra notSelected
  obtain ⟨unmarked, _single, _singleProperty, unique⟩ :=
    (definition514CanonicalResidual_discarded_iff_single exactM previous
      (definition57ExactComponentOfLine M root)).mp notSelected
  rcases qualified.2 root ((M.data.layers.mem_rootLines root).mpr hroot) with
    another | marked
  · obtain ⟨other, otherRoot, different, connected⟩ := another
    have sameOwner := ownerOfShare root other (Or.inr connected)
    have otherEq := unique other
      ⟨(M.data.layers.mem_rootLines other).mp otherRoot, sameOwner.symm⟩
    have rootEq := unique root ⟨hroot, rfl⟩
    exact different (otherEq.trans rootEq.symm)
  · obtain ⟨line, inPrevious, share⟩ := marked
    exact unmarked line (ownerOfShare root line share).symm
      ((M.labels.mem_linesLabeledBy previous line).mp inPrevious)

end

end Boltzmann.HardSphere
