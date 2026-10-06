module

public import Boltzmann.Molecule.RetainedTerminalLocalLaws
public import Boltzmann.Molecule.Definition818ActualTerminalExecutionOrder
public import Boltzmann.Molecule.Definition818FiniteIndependentUpdateIntegral

/-!
# Retained terminal updates at a leaf are the same ordered integral

At an actual leaf, terminalFixedParameters is the literal fixedRestriction
of the retained external tuple. It does not inspect integrated components.
The existing complete update order therefore gives the existing ordered
integral of the SAME full joint test, at EVERY supplied initial tuple.

The local laws are the actual retainedTerminalLocalKernel, with no profiles
or per-component epsilon factor. This is a generic execution identity, not
a generic retained-source theorem: projecting an all-fixed tuple to its
fixed-top subtuple does not assert any bottom-fixed readback. No smallness,
topness, noEmpty, finite mass, or test measurability premise is needed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RetainedTerminalLeafExecution

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalExecutionOrder ActualComponentProfileDensity
open RetainedTerminalLocalLaws
open FiniteDependentUpdateIntegral FiniteIndependentUpdateIntegral FiniteOrderedJointIntegral
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed) (d : ℕ)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (epsilon : ℝ)

private theorem retainedTerminalConfigurationKernel_leaf_eq :
    retainedTerminalConfigurationKernel (.leaf data wf) d presentations epsilon =
      fun component =>
        ((retainedTerminalLocalKernel (.leaf data wf) d presentations epsilon component).comap
          (fun fixed => fixedRestriction data wf d fixed component)
          (measurable_fixedRestriction data wf d component)).comap
          (Prod.fst : Definition73FixedPhaseConfiguration d data.incidence ×
            ((part : TerminalComponent (.leaf data wf)) →
              Definition73RealAssociatedVariables d
                (terminalData (.leaf data wf) part).incidence) →
            Definition73FixedPhaseConfiguration d data.incidence) measurable_fst := by
  funext component
  apply Kernel.ext
  intro state
  rw [retainedTerminalConfigurationKernel_apply]
  rfl

/-- Updating ALL actual leaf components exactly once yields the existing
ordered integral of their actual retained local laws at the literal inherited
fixed boundary. The complete external tuple and joint Q are unchanged, and
every initial integrated tuple is allowed, including the empty carrier. -/
theorem retainedTerminalOrderedIntegral_leaf
    (Q : (Definition73FixedPhaseConfiguration d data.incidence ×
      ((part : TerminalComponent (.leaf data wf)) →
        Definition73RealAssociatedVariables d
          (terminalData (.leaf data wf) part).incidence)) → ℝ≥0∞)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : (part : TerminalComponent (.leaf data wf)) →
      Definition73RealAssociatedVariables d
        (terminalData (.leaf data wf) part).incidence) :
    orderedUpdateIntegral
        (retainedTerminalConfigurationKernel (.leaf data wf) d presentations epsilon)
        (terminalExecutionOrder (.leaf data wf)) Q (originalFixed, inputs) =
      orderedLIntegral (terminalEquivFin (.leaf data wf))
        (fun component =>
          retainedTerminalLocalKernel (.leaf data wf) d presentations epsilon component
            (fixedRestriction data wf d originalFixed component))
        (fun values => Q (originalFixed, values)) := by
  unfold terminalExecutionOrder
  rw [retainedTerminalConfigurationKernel_leaf_eq data wf d presentations epsilon]
  exact orderedUpdateIntegral_comap_fst_eq_orderedLIntegral
    (terminalEquivFin (.leaf data wf))
    (fun component =>
      (retainedTerminalLocalKernel (.leaf data wf) d presentations epsilon component).comap
        (fun fixed => fixedRestriction data wf d fixed component)
        (measurable_fixedRestriction data wf d component))
    Q originalFixed inputs

end

end Boltzmann.Molecule.RetainedTerminalLeafExecution
