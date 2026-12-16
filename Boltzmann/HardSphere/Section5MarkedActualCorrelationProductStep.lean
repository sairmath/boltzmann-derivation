module

public import Boltzmann.HardSphere.Section5MarkedActualIntegralProduct
public import Boltzmann.HardSphere.Section5MarkedActualCorrelationStep

/-!
# The actual retained correlation's component-product step

The proved original equation-(5.40) integral expansion and actual equation-(5.60)
product are combined on the original retained root measure. All previous-label
subsets remain present, and the original residual passes through the same signed
operator. This is the input to the nonconstant class reassembly in the original
error recurrence; no pointwise equation-(5.15) certificate is required.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (Hprev : Finset ℕ)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)
private abbrev retained := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev Marks := {H : Finset ℕ // H ∈ (retained split small).1.labels.labelSet.powerset}
variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (previous : Hprev ⊆ (retained split small).1.labels.labelSet)
private abbrev marked := markedActualInputMolecule split small Hprev previous

private abbrev rootIntegrand
    (density : Configuration d (retained split small).1.data.incidence.lineCount → ℝ)
    (root : MoleculeRootConfiguration d (retained split small).1.data) :
    MoleculeNonrootConfiguration d (retained split small).1.data → ℝ :=
  fun nonroot => markedActualNativeRetainedOperator split small roots hd positive tau density
    (assembleMoleculeConfiguration
      (MoleculeDataIso.canonicalNormalizedLineLabeling (retained split small).1.data) (root, nonroot))

private abbrev residualIntegrand
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (root : MoleculeRootConfiguration d
      (definition514CanonicalRetainedMarkedExactFAtRoot (marked split small Hprev previous)).molecule.1.data) :
    MoleculeNonrootConfiguration d
      (definition514CanonicalRetainedMarkedExactFAtRoot (marked split small Hprev previous)).molecule.1.data → ℝ :=
  fun nonroot =>
    markedActualNativeLocalOperator split small Hprev roots hd positive tau none
      (definition514CanonicalMarkedComponentEquation542Input d (marked split small Hprev previous) fA cumulant none)
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          (definition514CanonicalRetainedMarkedExactFAtRoot (marked split small Hprev previous)).molecule.1.data)
        (root, nonroot))

private abbrev singleIntegrand
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (single : Definition514SingleRoot (retained split small) Hprev)
    (root : MoleculeRootConfiguration d
      (definition514CanonicalSingleEmptyMarkedComponent (marked split small Hprev previous) single).molecule.1.data) :
    MoleculeNonrootConfiguration d
      (definition514CanonicalSingleEmptyMarkedComponent (marked split small Hprev previous) single).molecule.1.data → ℝ :=
  fun nonroot =>
    markedActualNativeLocalOperator split small Hprev roots hd positive tau (some single)
      (definition514CanonicalMarkedComponentEquation542Input d (marked split small Hprev previous)
        fA cumulant (some single))
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          (definition514CanonicalSingleEmptyMarkedComponent
            (marked split small Hprev previous) single).molecule.1.data)
        (root, nonroot))

private abbrev markedProduct
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (H : Marks split small)
    (root : MoleculeRootConfiguration d (retained split small).1.data) : ℝ :=
  let marked := markedActualInputMolecule split small H.1 (Finset.mem_powerset.mp H.2)
  let componentRoots := (definition514RootConfigurationMeasurableEquiv (retained split small) H.1 d).symm root
  (associatedIntegralEpsilonFactor d
      (definition514CanonicalRetainedMarkedExactFAtRoot marked).molecule.1.data epsilon *
    ∫ nonroot, residualIntegrand split small H.1 roots hd positive tau (Finset.mem_powerset.mp H.2)
      fA cumulant componentRoots.1 nonroot) *
  ∏ single : Definition514SingleRoot (retained split small) H.1,
    associatedIntegralEpsilonFactor d
        (definition514CanonicalSingleEmptyMarkedComponent marked single).molecule.1.data epsilon *
      ∫ nonroot, singleIntegrand split small H.1 roots hd positive tau (Finset.mem_powerset.mp H.2)
        fA cumulant single (componentRoots.2 single) nonroot

/-- For the actual previous correlation, the complete marked component
products and the propagated original residual give its original retained
root integral. The root conull set is for the displayed fixed input family. -/
theorem ae_actualRetainedCorrelation_epsilonIntegral_componentStep
    (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d)
    (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ H ⊆ (retained split small).1.labels.labelSet, Integrable (cumulant.coherent.value H))
    (residual : Configuration d (retained split small).1.data.incidence.lineCount → ℝ)
    (residualL1 : Integrable residual)
    (expansion : ∀ᵐ initial : Configuration d (retained split small).1.data.incidence.lineCount ∂volume,
      Section4ActualAE.actualSignedCorrelation epsilon
        (Section4ActualAE.actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
        (retained split small).1.data.incidence.lineCount initial =
      (∑ H : Marks split small,
        definition514MarkedEquation542Input d
          (markedActualInputMolecule split small H.1 (Finset.mem_powerset.mp H.2))
          fA (cumulant.coherent.value H.1) initial) + residual initial) :
    let correlation := Section4ActualAE.actualSignedCorrelation epsilon
      (Section4ActualAE.actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
      (retained split small).1.data.incidence.lineCount
    ∀ᵐ root : MoleculeRootConfiguration d (retained split small).1.data ∂volume,
      Integrable (rootIntegrand split small roots hd positive tau correlation root) ∧
      associatedIntegralEpsilonFactor d (retained split small).1.data epsilon *
          (∫ nonroot, rootIntegrand split small roots hd positive tau correlation root nonroot) =
        (∑ H : Marks split small, markedProduct split small roots hd positive tau fA cumulant H root) +
          associatedIntegralEpsilonFactor d (retained split small).1.data epsilon *
            ∫ nonroot, rootIntegrand split small roots hd positive tau residual root nonroot := by
  have step := ae_actualRetainedCorrelation_epsilonIntegral_markedStep
    split small roots hd positive tau caps L f0 finite fA factorL1
    cumulant.coherent.value previousL1 residual residualL1 expansion
  have factors := ae_all_iff.mpr (fun H : Marks split small =>
    ae_markedActualEquation560_epsilonIntegral_factorization split small H.1 roots hd positive tau
      (Finset.mem_powerset.mp H.2) f0 finite fA cumulant
      (definition514MarkedEquation542Input_integrable
        (markedActualInputMolecule split small H.1 (Finset.mem_powerset.mp H.2)) factorL1
        (previousL1 H.1 (Finset.mem_powerset.mp H.2))))
  filter_upwards [step, factors] with root original products
  refine ⟨original.1, original.2.2.2.trans ?_⟩
  apply congrArg (fun value : ℝ => value + _)
  apply Finset.sum_congr rfl
  intro H _
  exact (products H).2

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
