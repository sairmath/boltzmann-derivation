module

public import Boltzmann.HardSphere.Section5MarkedActualNativeProduct
public import Boltzmann.HardSphere.Definition514MarkedInputIntegrable
public import Boltzmann.Molecule.AssociatedIntegralRootNonrootFubini

/-!
# The actual retained correlation step on original root measure

The equation-(5.40) induction expansion is propagated through the same
complete signed retained operator and integrated over the original nonroot
carrier. The marked tensor inputs are integrable by the existing input
theorem; the retained contraction and root/nonroot Fubini theorem provide
every output section used in the finite-sum integral identity.

The original residual is carried through the same operator and integral.
No operator decomposition, output integrability, or integrated recurrence is
assumed. The individual marked integrals remain ready for the actual
equation-(5.60) component product and the subsequent class reassembly.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators

noncomputable section

local instance (priority := 2000) markedCorrelationMeasurableSpacePi
    {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)] :
    MeasurableSpace (∀ i, X i) := MeasurableSpace.pi

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev retained := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev Marks := {H : Finset ℕ // H ∈ (retained split small).1.labels.labelSet.powerset}

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private abbrev rootIntegrand
    (density : Configuration d (retained split small).1.data.incidence.lineCount → ℝ)
    (root : MoleculeRootConfiguration d (retained split small).1.data) :
    MoleculeNonrootConfiguration d (retained split small).1.data → ℝ :=
  fun nonroot =>
    markedActualNativeRetainedOperator split small roots hd positive tau density
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling (retained split small).1.data)
        (root, nonroot))

/-- Integrating the actual previous correlation's equation-(5.40) expansion
gives all original marked inputs and the propagated original residual at
almost every original retained root. All displayed section integrability
is derived from the supplied previous-layer input functions. -/
theorem ae_actualRetainedCorrelation_epsilonIntegral_markedStep
    (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d)
    (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (previous : ∀ H : Finset ℕ, LabelConfiguration d H → ℝ)
    (previousL1 : ∀ H ⊆ (retained split small).1.labels.labelSet, Integrable (previous H))
    (residual : Configuration d (retained split small).1.data.incidence.lineCount → ℝ)
    (residualL1 : Integrable residual)
    (expansion : ∀ᵐ initial : Configuration d (retained split small).1.data.incidence.lineCount ∂volume,
      Section4ActualAE.actualSignedCorrelation epsilon
        (Section4ActualAE.actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
        (retained split small).1.data.incidence.lineCount initial =
      (∑ H : Marks split small,
        definition514MarkedEquation542Input d
          (markedActualInputMolecule split small H.1 (Finset.mem_powerset.mp H.2)) fA (previous H.1) initial) +
        residual initial) :
    let correlation := Section4ActualAE.actualSignedCorrelation epsilon
      (Section4ActualAE.actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
      (retained split small).1.data.incidence.lineCount
    let input := fun H : Marks split small =>
      definition514MarkedEquation542Input d
        (markedActualInputMolecule split small H.1 (Finset.mem_powerset.mp H.2)) fA (previous H.1)
    ∀ᵐ root : MoleculeRootConfiguration d (retained split small).1.data ∂volume,
      Integrable (rootIntegrand split small roots hd positive tau correlation root) ∧
      (∀ H : Marks split small,
        Integrable (rootIntegrand split small roots hd positive tau (input H) root)) ∧
      Integrable (rootIntegrand split small roots hd positive tau residual root) ∧
      associatedIntegralEpsilonFactor d (retained split small).1.data epsilon *
          (∫ nonroot, rootIntegrand split small roots hd positive tau correlation root nonroot) =
        (∑ H : Marks split small,
          associatedIntegralEpsilonFactor d (retained split small).1.data epsilon *
            ∫ nonroot, rootIntegrand split small roots hd positive tau (input H) root nonroot) +
        associatedIntegralEpsilonFactor d (retained split small).1.data epsilon *
          ∫ nonroot, rootIntegrand split small roots hd positive tau residual root nonroot := by
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d (retained split small).1.data)) :=
    Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d (retained split small).1.data)) :=
    Measure.pi.sigmaFinite _
  let correlation := Section4ActualAE.actualSignedCorrelation epsilon
    (Section4ActualAE.actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
    (retained split small).1.data.incidence.lineCount
  let input := fun H : Marks split small =>
    definition514MarkedEquation542Input d
      (markedActualInputMolecule split small H.1 (Finset.mem_powerset.mp H.2)) fA (previous H.1)
  let labels := MoleculeDataIso.canonicalNormalizedLineLabeling (retained split small).1.data
  have inputL1 (H : Marks split small) : Integrable (input H) :=
    definition514MarkedEquation542Input_integrable
      (markedActualInputMolecule split small H.1 (Finset.mem_powerset.mp H.2)) factorL1
      (previousL1 H.1 (Finset.mem_powerset.mp H.2))
  have sumL1 : Integrable (fun initial => (∑ H : Marks split small, input H initial) + residual initial) :=
    (integrable_finsetSum Finset.univ (fun H _ => inputL1 H)).add residualL1
  have correlationL1 : Integrable correlation :=
    sumL1.congr (expansion.mono (fun _ equal => equal.symm))
  have sections
      (density : Configuration d (retained split small).1.data.incidence.lineCount → ℝ)
      (densityL1 : Integrable density) :
      ∀ᵐ root : MoleculeRootConfiguration d (retained split small).1.data ∂volume,
        Integrable (rootIntegrand split small roots hd positive tau density root) :=
    Integrable.ae_integrable_nonroot_of_assemble d (retained split small).1.data labels
      (integrable_markedActualNativeRetainedOperator split small roots hd positive tau f0 finite density densityL1)
  have allMarkedSections := ae_all_iff.mpr (fun H : Marks split small => sections (input H) (inputL1 H))
  have nativeExpansion := ae_actualNativeRetainedCorrelation_markedInput
    split small roots hd positive tau caps L f0 fA previous residual expansion
  have sectionExpansion := Measure.ae_ae_of_ae_prod
    (((measurePreserving_moleculeConfigurationSplitMeasurableEquiv
      d (retained split small).1.data labels).symm).quasiMeasurePreserving.ae nativeExpansion)
  filter_upwards [sections correlation correlationL1, allMarkedSections,
    sections residual residualL1, sectionExpansion] with root actualL1 markedL1 restL1 equal
  refine ⟨actualL1, markedL1, restL1, ?_⟩
  have integralEqual :
      (∫ nonroot, rootIntegrand split small roots hd positive tau correlation root nonroot) =
        (∑ H : Marks split small,
          ∫ nonroot, rootIntegrand split small roots hd positive tau (input H) root nonroot) +
        ∫ nonroot, rootIntegrand split small roots hd positive tau residual root nonroot := by
    calc
      _ = ∫ nonroot,
          (∑ H : Marks split small, rootIntegrand split small roots hd positive tau (input H) root nonroot) +
            rootIntegrand split small roots hd positive tau residual root nonroot := by
        apply integral_congr_ae
        filter_upwards [equal] with nonroot law
        rw [moleculeConfigurationSplitMeasurableEquiv_symm_apply] at law
        exact law
      _ = _ := by
        rw [integral_add (integrable_finsetSum Finset.univ (fun H _ => markedL1 H)) restL1,
          integral_finsetSum Finset.univ (fun H _ => markedL1 H)]
  rw [integralEqual, mul_add, Finset.mul_sum]

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
