module

public import Boltzmann.Molecule.RetainedBottomTerminalLocalLaws
public import Boltzmann.Molecule.ActualTerminalEpsilonProduct
public import Boltzmann.Molecule.Definition814ActualCutKernelScaling
public import Boltzmann.Molecule.Definition818FiniteDependentUpdateIntegral

/-!
# Actual terminal epsilon factors inside the same dependent update word

Each actual retained-bottom configuration kernel is multiplied by its own
terminalData epsilon factor using the existing generic scaledKernel. This
is literal measure scaling, not a probability normalization or replacement
by an ordinary profile kernel. The current boundary and complete input
tuple remain exactly those of the independently defined retained law.

Finite scalar homogeneity of the existing orderedUpdateIntegral puts the
product of the actual factors outside the SAME word and whole Q. The
existing complete-terminal product then identifies it with the original
factor, including every isolated empty-edge terminal and the empty word.
No source law, independence, finite mass or measurable-test premise is used.
This is normalization algebra, not angular extraction or general source
coverage, and does not claim (9.66), Proposition 8.18 or Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NormalizedTerminalUpdateIntegral

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalExecutionOrder ActualTerminalEpsilonProduct
open RetainedBottomTerminalLocalLaws ActualCutKernelScaling
open FiniteDependentUpdateIntegral
open scoped ENNReal

noncomputable section

/-- Finite real scalar products commute with the literal nested integral,
even for arbitrary nonmeasurable tests and infinite actual local masses. -/
private theorem orderedUpdateIntegral_ofReal_scalars
    {B ι : Type*} [MeasurableSpace B] [DecidableEq ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (original normalized : (i : ι) → Kernel (B × ((j : ι) → X j)) (X i))
    (factor : ι → ℝ) (nonnegative : ∀ i, 0 ≤ factor i)
    (laws : ∀ i input, normalized i input = ENNReal.ofReal (factor i) • original i input)
    (order : List ι) (Q : (B × ((j : ι) → X j)) → ℝ≥0∞)
    (input : B × ((j : ι) → X j)) :
    orderedUpdateIntegral normalized order Q input =
      ENNReal.ofReal ((order.map factor).prod) *
        orderedUpdateIntegral original order Q input := by
  induction order generalizing input with
  | nil =>
      simp only [orderedUpdateIntegral, List.map_nil, List.prod_nil,
        ENNReal.ofReal_one, one_mul]
  | cons terminal rest ih =>
      change (∫⁻ value, orderedUpdateIntegral normalized rest Q
          (coordinateUpdate terminal input value) ∂normalized terminal input) =
        ENNReal.ofReal (factor terminal * (rest.map factor).prod) *
          ∫⁻ value, orderedUpdateIntegral original rest Q
            (coordinateUpdate terminal input value) ∂original terminal input
      rw [laws, lintegral_smul_measure, smul_eq_mul]
      simp_rw [ih]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul (nonnegative terminal), mul_assoc]

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (d : ℕ)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)

/-- The SAME actual current-configuration law with its literal terminal
epsilon coefficient, using existing generic constant kernel scaling. -/
def normalizedRetainedTerminalConfigurationKernel (epsilon : ℝ)
    (terminal : TerminalComponent tree) :
    Kernel (Definition73FixedPhaseConfiguration d data.incidence ×
      ((part : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree part).incidence))
      (Definition73RealAssociatedVariables d (terminalData tree terminal).incidence) := by
  letI := isSFiniteKernel_retainedTerminalConfigurationKernel
    tree d presentations epsilon terminal
  exact scaledKernel
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
      (terminalData tree terminal).incidence epsilon))
    (retainedTerminalConfigurationKernel tree d presentations epsilon terminal)

/-- Exact scalar multiple at EVERY current tuple, without changing the
underlying kernel or imposing a unit-mass condition. -/
theorem normalizedRetainedTerminalConfigurationKernel_apply
    (epsilon : ℝ) (terminal : TerminalComponent tree)
    (input : Definition73FixedPhaseConfiguration d data.incidence ×
      ((part : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree part).incidence)) :
    normalizedRetainedTerminalConfigurationKernel tree d presentations epsilon terminal input =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (terminalData tree terminal).incidence epsilon) •
      retainedTerminalConfigurationKernel tree d presentations epsilon terminal input := by
  letI := isSFiniteKernel_retainedTerminalConfigurationKernel
    tree d presentations epsilon terminal
  exact scaledKernel_apply _ _ input

/-- Existing finite-density kernel scaling supplies s-finiteness. The
coefficient is finite, not the total mass of the actual local measure. -/
theorem isSFiniteKernel_normalizedRetainedTerminalConfigurationKernel
    (epsilon : ℝ) (terminal : TerminalComponent tree) :
    IsSFiniteKernel
      (normalizedRetainedTerminalConfigurationKernel tree d presentations epsilon terminal) := by
  letI := isSFiniteKernel_retainedTerminalConfigurationKernel
    tree d presentations epsilon terminal
  exact isSFiniteKernel_scaledKernel _ _ ENNReal.ofReal_ne_top

/-- Normalizing ALL actual terminals on the existing complete order equals
the original associated epsilon factor times the SAME unnormalized word.
The arbitrary whole test and every current external/input tuple are kept. -/
theorem orderedUpdateIntegral_normalized_terminalExecutionOrder
    {epsilon : ℝ} (positive : 0 < epsilon)
    (Q : (Definition73FixedPhaseConfiguration d data.incidence ×
      ((part : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree part).incidence)) → ℝ≥0∞)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence) :
    orderedUpdateIntegral
        (normalizedRetainedTerminalConfigurationKernel tree d presentations epsilon)
        (terminalExecutionOrder tree) Q (originalFixed, inputs) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        orderedUpdateIntegral
          (retainedTerminalConfigurationKernel tree d presentations epsilon)
          (terminalExecutionOrder tree) Q (originalFixed, inputs) := by
  have normalized := orderedUpdateIntegral_ofReal_scalars
    (retainedTerminalConfigurationKernel tree d presentations epsilon)
    (normalizedRetainedTerminalConfigurationKernel tree d presentations epsilon)
    (fun terminal => definition73AssociatedEpsilonFactor d
      (terminalData tree terminal).incidence epsilon)
    (fun _ => (zpow_pos positive _).le)
    (fun terminal input =>
      normalizedRetainedTerminalConfigurationKernel_apply
        tree d presentations epsilon terminal input)
    (terminalExecutionOrder tree) Q (originalFixed, inputs)
  rw [associatedEpsilonFactor_terminalExecutionOrder_prod tree d positive.ne'] at normalized
  exact normalized

end

end Boltzmann.Molecule.NormalizedTerminalUpdateIntegral
