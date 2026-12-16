module

public import Boltzmann.HardSphere.Section5MarkedPaperStepHistory
public import Boltzmann.Molecule.InitialGainWeight

/-!
# Transporting the existing initial gain through the actual PAPER step

The isolated-vertex weight is inserted at the initial input. These identities
move that same scalar through the genuine native weighted fiber sum and its
original nonroot integral; they do not insert another gain at a later layer.
All physical marked coordinates, weights, epsilon prefactors and flow fibers
are retained. This is used by the corrected initial-forest history, not a new
integral backend or a cumulant-majorant assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open MeasureTheory Boltzmann.Molecule
noncomputable section

private theorem weightedFiber_const_mul {X Y : Type*} (flow : X → Y)
    (weight input : X → ℝ) (coefficient : ℝ) (output : Y) :
    phaseFiberSumReal flow (fun initial => weight initial * (coefficient * input initial)) output =
      coefficient * phaseFiberSumReal flow (fun initial => weight initial * input initial) output := by
  simp only [phaseFiberSumReal, mul_left_comm _ coefficient, tsum_mul_left]

variable {d N ell : ℕ} {parameters : Definition57Parameters} {Q : Finset ℕ}
  (marked : Definition514MarkedExactFAtRoot parameters ell Q)
  (deleted : AllODeletedCMolecule marked.molecule.1.data)
  (bounds : ∀ line, marked.molecule.1.labels line ∈ Finset.Icc 1 N)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private theorem kernel_const_mul (factor : PhasePoint d → ℝ)
    (prior : Definition514MarkedLabelConfiguration d marked → ℝ) (coefficient : ℝ)
    (root : Definition514RootLabelConfiguration d Q)
    (nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data) :
    markedPaperStepKernel marked deleted bounds hd positive tau factor
        (fun previous => coefficient * prior previous) root nonroot =
      coefficient * markedPaperStepKernel marked deleted bounds hd positive tau factor prior root nonroot := by
  have input : definition514MarkedEquation542Input d marked factor
      (fun previous => coefficient * prior previous) =
      fun initial => coefficient * definition514MarkedEquation542Input d marked factor prior initial := by
    funext initial
    exact mul_left_comm _ coefficient _
  unfold markedPaperStepKernel
  rw [input, weightedFiber_const_mul]
  exact mul_left_comm _ coefficient _

/-- An actual decorated source's initial gain passes through one marked
PAPER kernel unchanged. The decoration remains part of the source data. -/
theorem markedPaperStepKernel_initialGain (source : InitialGainMolecule)
    (factor : PhasePoint d → ℝ)
    (prior : Definition514MarkedLabelConfiguration d marked → ℝ)
    (root : Definition514RootLabelConfiguration d Q)
    (nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data) :
    markedPaperStepKernel marked deleted bounds hd positive tau factor
        (fun previous => source.gain.factor d epsilon * prior previous) root nonroot =
      source.gain.factor d epsilon *
        markedPaperStepKernel marked deleted bounds hd positive tau factor prior root nonroot :=
  kernel_const_mul marked deleted bounds hd positive tau factor prior _ root nonroot

/-- The same single gain survives the original root/nonroot integration.
Iterating this identity transports one initial factor, rather than paying it
again at each layer. No output-integrability assumption is introduced. -/
theorem markedPaperStep_initialGain (source : InitialGainMolecule)
    (factor : PhasePoint d → ℝ)
    (prior : Definition514MarkedLabelConfiguration d marked → ℝ)
    (root : Definition514RootLabelConfiguration d Q) :
    (∫ nonroot, markedPaperStepKernel marked deleted bounds hd positive tau factor
        (fun previous => source.gain.factor d epsilon * prior previous) root nonroot) =
      source.gain.factor d epsilon *
        ∫ nonroot, markedPaperStepKernel marked deleted bounds hd positive tau factor prior root nonroot := by
  simp_rw [markedPaperStepKernel_initialGain]
  exact integral_const_mul _ _

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
