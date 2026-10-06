module

public import Boltzmann.HardSphere.Section5RetainedNativeOperatorIso
public import Boltzmann.HardSphere.Section5PaperNativeOperatorIso
public import Boltzmann.HardSphere.Section5ActualMarginalFiniteCoordinates
public import Boltzmann.HardSphere.Section5ActualBodyOperatorComposition
public import Boltzmann.HardSphere.Section4ActualPositiveIteration

/-!
# Complete native operators of original marginals across particle sectors

Reuse actual complete operator covariance and original marginal symmetry.
The existing raw-composition congruence propagates the input identity using
genuine native forward null images. Every full Penrose/chronological factor
is retained, including the original absolute input of the broad error term.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section

private theorem weighted_input_congr {d : ℕ} {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (first second : Configuration d data.incidence.lineCount → ℝ) (same : first =ᵐ[volume] second) :
    ∀ᵐ output ∂volume, ∀ weight : Configuration d data.incidence.lineCount → ℝ,
      phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
        (fun initial => weight initial * first initial) output =
      phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
        (fun initial => weight initial * second initial) output := by
  have compared := ae_phaseFiberSumReal_comp_congr_of_null_images
    (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
    (fun _ null => volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning deleted Identity.equivFin tau) tau.1 null)
    (fun _ => first) (fun _ => second) (same.mono (fun _ law _ => law))
  exact compared.mono (fun _ law weight => law weight 0)

/-- Complete regular native operators of the original previous standard
marginal agree under the actual physical map, across independent containing
sectors and independently chosen retained presentations. -/
theorem ae_retainedNativeActualMarginal_physical
    {d N K ell s : ℕ} {parameters : Definition57Parameters} {firstFits : s ≤ N} {secondFits : s ≤ K}
    {first : Definition510Equation525526PhysicalSplitBoundary N ell s parameters firstFits}
    {second : Definition510Equation525526PhysicalSplitBoundary K ell s parameters secondFits}
    (iso : PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer first).molecule (retainedCanonicalOneLayer second).molecule)
    (firstSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal first) firstFits).AllRootComponentsSmall
      parameters.Lambda first.source.2.1.1)
    (secondSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal second) secondFits).AllRootComponentsSmall
      parameters.Lambda second.source.2.1.1)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d) (k : ℕ) :
    let previous := actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0
    let firstCount := (retainedCanonicalOneLayer first).molecule.data.incidence.lineCount
    let secondCount := (retainedCanonicalOneLayer second).molecule.data.incidence.lineCount
    ∀ᵐ output : Configuration d secondCount ∂volume,
      phaseFiberSumReal (fun initial => geometricTrajectory (retainedCanonicalDeletion first)
        Identity.equivFin hd positive tau initial tau.1)
        (fun initial => retainedNativePenroseWeight hd positive tau first firstSmall initial *
          ∫ tail : Configuration d k, previous (firstCount + k) (appendConfiguration initial tail))
        (iso.dataIso.configurationEquiv d output) =
      phaseFiberSumReal (fun initial => geometricTrajectory (retainedCanonicalDeletion second)
        Identity.equivFin hd positive tau initial tau.1)
        (fun initial => retainedNativePenroseWeight hd positive tau second secondSmall initial *
          ∫ tail : Configuration d k, previous (secondCount + k) (appendConfiguration initial tail)) output := by
  have inputs := ae_actualPreviousMarginal_finiteEquiv hd positive caps parameters.Gamma tau.1 L f0 iso.dataIso.lineFinEquiv k
  have converted := weighted_input_congr (retainedCanonicalDeletion second) hd positive tau _ _ inputs
  filter_upwards [ae_retainedNativeOperator_physical iso firstSmall secondSmall hd positive tau, converted]
    with output operator density
  exact (operator _).trans (density (retainedNativePenroseWeight hd positive tau second secondSmall))

/-- The complete native error operator of the absolute original previous
standard marginal has the same actual physical covariance. -/
theorem ae_paperNativeActualMarginal_physical
    {d N K ell : ℕ} {first second : Definition57OneLayerMolecule ell}
    (firstDeletion : AllODeletedCMolecule first.molecule.data) (secondDeletion : AllODeletedCMolecule second.molecule.data)
    (firstBounds : ∀ line, first.molecule.labels line ∈ Finset.Icc 1 N)
    (secondBounds : ∀ line, second.molecule.labels line ∈ Finset.Icc 1 K)
    (iso : PhysicalLabeledMoleculeIso first.molecule second.molecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    (firstIndex : Definition57ExactPaperOAtomIndexing first) (secondIndex : Definition57ExactPaperOAtomIndexing second)
    (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d) (k : ℕ) :
    let previous := actualTruncatedInitialSector hd positive caps Gamma tau.1 L f0
    let firstCount := first.molecule.data.incidence.lineCount
    let secondCount := second.molecule.data.incidence.lineCount
    ∀ᵐ output : Configuration d secondCount ∂volume,
      phaseFiberSumReal (fun initial => geometricTrajectory firstDeletion Identity.equivFin hd positive tau initial tau.1)
        (fun initial => canonicalNativePaperWeight first firstDeletion firstBounds hd positive Lambda Gamma tau firstIndex initial *
          ∫ tail : Configuration d k, |previous (firstCount + k) (appendConfiguration initial tail)|)
        (iso.dataIso.configurationEquiv d output) =
      phaseFiberSumReal (fun initial => geometricTrajectory secondDeletion Identity.equivFin hd positive tau initial tau.1)
        (fun initial => canonicalNativePaperWeight second secondDeletion secondBounds hd positive Lambda Gamma tau secondIndex initial *
          ∫ tail : Configuration d k, |previous (secondCount + k) (appendConfiguration initial tail)|) output := by
  have nonnegative (count : ℕ) (point : Configuration d count) :
      0 ≤ actualTruncatedInitialSector hd positive caps Gamma tau.1 L f0 count point :=
    actualTruncatedIteration_nonneg hd positive caps Gamma tau.1 L _ (fun _ => ENNReal.toReal_nonneg) point
  dsimp only
  simp_rw [abs_of_nonneg (nonnegative _ _)]
  have inputs := ae_actualPreviousMarginal_finiteEquiv hd positive caps Gamma tau.1 L f0 iso.dataIso.lineFinEquiv k
  have converted := weighted_input_congr secondDeletion hd positive tau _ _ inputs
  filter_upwards [ae_canonicalNativePaperOperator_physical firstDeletion secondDeletion firstBounds secondBounds iso
    hd positive Lambda Gamma tau firstIndex secondIndex, converted] with output operator density
  exact (operator _).trans (density (canonicalNativePaperWeight second secondDeletion secondBounds hd positive Lambda Gamma tau secondIndex))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
