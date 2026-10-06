module

public import Boltzmann.Molecule.Definition818ActualTerminalOrderedExecution
public import Boltzmann.Molecule.Definition818FiniteIndependentUpdateIntegral

/-!
# Every actual leaf update is the printed ordered component integral

Definition 8.16 / (8.7), the leaf case of the page 74 induction. A leaf's
component laws depend on the retained original fixed tuple and NOT on
other components' integrated coordinates. That fact follows from the
literal fixedRestriction reader. The finite update execution therefore
equals the existing ordered component integral for EVERY initial tuple.

No component is removed and no test is factored. This is an exact local
ordinary-kernel statement; it does not assume independent laws across a
cut or assert a singular Delta limit. Ordinary-profile formalization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalLeafExecution

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalBoundaryCausality ActualTerminalLocalLaws
open ActualTerminalPrefixKernel ActualTerminalExecutionOrder ActualTerminalOrderedExecution
open FiniteDependentUpdateIntegral FiniteIndependentUpdateIntegral FiniteOrderedJointIntegral
open ActualComponentProfileDensity FixedProfileFluxKernel
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed) (d : ℕ)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (epsilon : ℝ)
  (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
  (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)

private def leafCoordinateKernel (component : data.incidence.MoleculeComponent) :
    Kernel (Definition73FixedPhaseConfiguration d data.incidence)
      (Definition73RealAssociatedVariables d
        (terminalData (.leaf data wellFormed) component).incidence) :=
  (terminalLocalKernel (.leaf data wellFormed) d presentations epsilon profiles
    finiteProfiles component).comap
    (fun fixed => fixedRestriction data wellFormed d fixed component)
    (measurable_fixedRestriction data wellFormed d component)

private theorem terminalConfigurationKernel_leaf_eq
    (component : data.incidence.MoleculeComponent) :
    terminalConfigurationKernel (.leaf data wellFormed) d presentations epsilon profiles
        finiteProfiles component =
      (leafCoordinateKernel data wellFormed d presentations epsilon profiles
        finiteProfiles component).comap
        (Prod.fst : Definition73FixedPhaseConfiguration d data.incidence ×
          ((part : TerminalComponent (.leaf data wellFormed)) →
            Definition73RealAssociatedVariables d
              (terminalData (.leaf data wellFormed) part).incidence) →
          Definition73FixedPhaseConfiguration d data.incidence) measurable_fst := by
  apply Kernel.ext
  intro state
  rw [terminalConfigurationKernel_apply]
  rfl

/-- At a literal leaf, updating every component once is exactly its
existing joint ordered integral, independent of any initial coordinates. -/
theorem terminalOrderedIntegral_leaf
    (Q : (Definition73FixedPhaseConfiguration d data.incidence ×
      ((part : TerminalComponent (.leaf data wellFormed)) →
        Definition73RealAssociatedVariables d
          (terminalData (.leaf data wellFormed) part).incidence)) → ℝ≥0∞)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : (part : TerminalComponent (.leaf data wellFormed)) →
      Definition73RealAssociatedVariables d
        (terminalData (.leaf data wellFormed) part).incidence) :
    terminalOrderedIntegral (.leaf data wellFormed) d presentations epsilon profiles
        finiteProfiles Q (originalFixed, inputs) =
      orderedLIntegral (terminalEquivFin (.leaf data wellFormed))
        (fun component =>
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (componentRestrictionData data wellFormed {component}).incidence epsilon) •
              fixedProfileFluxKernel
                (componentPresentations data wellFormed presentations component) epsilon
                (componentProfiles data wellFormed profiles component)
                (fixedRestriction data wellFormed d originalFixed component))
        (fun values => Q (originalFixed, values)) := by
  have localEquality :
      terminalConfigurationKernel (.leaf data wellFormed) d presentations epsilon profiles
        finiteProfiles =
      fun component => (leafCoordinateKernel data wellFormed d presentations epsilon profiles
        finiteProfiles component).comap
        (Prod.fst : Definition73FixedPhaseConfiguration d data.incidence ×
          ((part : TerminalComponent (.leaf data wellFormed)) →
            Definition73RealAssociatedVariables d
              (terminalData (.leaf data wellFormed) part).incidence) →
          Definition73FixedPhaseConfiguration d data.incidence) measurable_fst := by
    funext component
    exact terminalConfigurationKernel_leaf_eq data wellFormed d presentations epsilon profiles
      finiteProfiles component
  unfold terminalOrderedIntegral terminalExecutionOrder
  rw [localEquality]
  apply (orderedUpdateIntegral_comap_fst_eq_orderedLIntegral
    (terminalEquivFin (.leaf data wellFormed))
    (leafCoordinateKernel data wellFormed d presentations epsilon profiles finiteProfiles)
    Q originalFixed inputs).trans
  have fibers : (fun component => leafCoordinateKernel data wellFormed d presentations
      epsilon profiles finiteProfiles component originalFixed) =
      fun component =>
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (componentRestrictionData data wellFormed {component}).incidence epsilon) •
            fixedProfileFluxKernel
              (componentPresentations data wellFormed presentations component) epsilon
              (componentProfiles data wellFormed profiles component)
              (fixedRestriction data wellFormed d originalFixed component) := by
    funext component
    exact terminalLocalKernel_apply (.leaf data wellFormed) d presentations epsilon profiles
      finiteProfiles component (fixedRestriction data wellFormed d originalFixed component)
  exact congrArg (fun laws => orderedLIntegral
    (terminalEquivFin (.leaf data wellFormed)) laws
    (fun values => Q (originalFixed, values))) fibers

end

end Boltzmann.Molecule.ActualTerminalLeafExecution
