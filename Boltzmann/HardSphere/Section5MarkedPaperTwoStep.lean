module

public import Boltzmann.HardSphere.Section5MarkedPaperStepHistory

/-!
# Two original weighted marked steps with genuine joint integrability

The first marked root set is literally the second marked previous-label
set. The first actual step supplies the joint prior/history L1 used by the
second. Thus the full nested original weighted integral has its genuine
joint nonroot representation, without any section-integrability oracle.
This does not identify an already unweighted geometric source recursion
with the weighted recursion.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal
noncomputable section

/-- Consecutive original marked paper steps have a jointly integrable
history kernel and the exact nested-to-joint integral identity at AE Q
roots. Both original paper weights, inputs, epsilon factors and nonroot
carriers are retained; only original birth and prior L1 are supplied. -/
theorem markedPaperSteps_twoStep
    {d firstN secondN firstLayer secondLayer : ℕ}
    {firstParameters secondParameters : Definition57Parameters} {Q : Finset ℕ}
    (second : Definition514MarkedExactFAtRoot secondParameters secondLayer Q)
    (first : Definition514MarkedExactFAtRoot firstParameters firstLayer second.previousLabels)
    (firstDeleted : AllODeletedCMolecule first.molecule.1.data)
    (secondDeleted : AllODeletedCMolecule second.molecule.1.data)
    (firstBounds : ∀ line, first.molecule.1.labels line ∈ Finset.Icc 1 firstN)
    (secondBounds : ∀ line, second.molecule.1.labels line ∈ Finset.Icc 1 secondN)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (firstCap : 1 ≤ firstParameters.Lambda) (secondCap : 1 ≤ secondParameters.Lambda)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (firstFactor secondFactor : PhasePoint d → ℝ)
    (firstFactorL1 : Integrable firstFactor) (secondFactorL1 : Integrable secondFactor)
    (previous : Definition514MarkedLabelConfiguration d first → ℝ) (previousL1 : Integrable previous) :
    let firstKernel := markedPaperStepKernel first firstDeleted firstBounds hd positive tau firstFactor previous
    let joint := fun output : Definition514RootLabelConfiguration d Q ×
        (MoleculeNonrootConfiguration d second.molecule.1.data × MoleculeNonrootConfiguration d first.molecule.1.data) =>
      markedPaperStepKernel second secondDeleted secondBounds hd positive tau secondFactor
        (fun middle => firstKernel middle output.2.2) output.1 output.2.1
    Integrable joint ((volume : Measure (Definition514RootLabelConfiguration d Q)).prod
      ((volume : Measure (MoleculeNonrootConfiguration d second.molecule.1.data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d first.molecule.1.data)))) ∧
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      (∫ secondNonroot, markedPaperStepKernel second secondDeleted secondBounds hd positive tau secondFactor
        (fun middle => ∫ firstNonroot, firstKernel middle firstNonroot) root secondNonroot) =
        ∫ paired : MoleculeNonrootConfiguration d second.molecule.1.data ×
            MoleculeNonrootConfiguration d first.molecule.1.data,
          joint (root, paired) ∂((volume : Measure (MoleculeNonrootConfiguration d second.molecule.1.data)).prod
            (volume : Measure (MoleculeNonrootConfiguration d first.molecule.1.data))) := by
  letI : MeasureSpace (MoleculeNonrootConfiguration d first.molecule.1.data) := MeasureSpace.pi
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d first.molecule.1.data)) := Measure.pi.sigmaFinite _
  let firstKernel := markedPaperStepKernel first firstDeleted firstBounds hd positive tau firstFactor previous
  let prior : Definition514MarkedLabelConfiguration d second × MoleculeNonrootConfiguration d first.molecule.1.data → ℝ :=
    fun input => firstKernel input.1 input.2
  have priorL1 : Integrable prior
      ((volume : Measure (Definition514MarkedLabelConfiguration d second)).prod
        (volume : Measure (MoleculeNonrootConfiguration d first.molecule.1.data))) := integrable_markedPaperStepKernel first firstDeleted firstBounds hd positive tau
    firstCap f0 finite firstFactor firstFactorL1 previous previousL1
  have joint := integrable_markedPaperStepHistoryKernel second secondDeleted secondBounds hd positive tau secondCap
    f0 finite secondFactor secondFactorL1 prior priorL1
  have interchange := ae_markedPaperStep_historyIntegral second secondDeleted secondBounds hd positive tau secondCap
    f0 finite secondFactor secondFactorL1 prior priorL1
  exact ⟨joint, interchange.mono (fun _ law => law.2)⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
