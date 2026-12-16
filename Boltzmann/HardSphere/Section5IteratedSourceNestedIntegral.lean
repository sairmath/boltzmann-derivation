module

public import Boltzmann.HardSphere.Section5GeometricNestedIntegral

/-!
# The two-step Fubini consumer in the original (5.87) recursion

This specializes the proved interchange to consecutive ORIGINAL pieces
and the actual preceding iterated source weight. The original forest,
boundaries, birth times, source root sets, both epsilon factors and both
geometric support indicators remain in the joint kernel. It does not use
later chapters or the pending reverse-support convention.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5GeometricNestedIntegral
open Classical Boltzmann.Molecule MeasureTheory
open Section5GeometricCSourceWeight Section5GeometricMixedSourceWeight
open scoped NNReal BigOperators
noncomputable section

/-- At EVERY pair of consecutive original source layers, the actual
recursive weight is the displayed joint nonroot integral on its L1 domain.
AE inner-section integrability is an explicit domain condition, not an
assumed conclusion. No whole-source indicator or source summand is dropped. -/
theorem ae_iteratedSourceWeight_twoStep
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
    (boundary : forest.Edge → InitialLinkBoundaryConvention)
    (n : ℕ) (bounded : n + 2 ≤ ell.1) :
    let first : PositiveCumulantLayerIndex ell.1 := ⟨n + 1, Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le n), (Nat.le_succ (n + 1)).trans bounded⟩⟩
    let second : PositiveCumulantLayerIndex ell.1 := ⟨n + 2, Finset.mem_Icc.mpr ⟨(Nat.succ_le_succ (Nat.zero_le n)).trans (Nat.le_succ (n + 1)), bounded⟩⟩
    let prior := Section5GeometricMixedSourceWeight.iteratedSourceWeight sequence deleted hd positive tau fA forest boundary false n ((Nat.le_succ n).trans ((Nat.le_succ (n + 1)).trans bounded))
    let firstFactor : PhasePoint d → ℝ := fA (((first.1 - 1 : ℕ) : ℝ≥0) * tau.1)
    let secondFactor : PhasePoint d → ℝ := fA (((second.1 - 1 : ℕ) : ℝ≥0) * tau.1)
    let firstKernel : LabelConfiguration d (sequence.roots (equation587CurrentRootIndex first)) →
        MoleculeNonrootConfiguration d (sequence.pieces first).1.data → ℝ := sourceStepKernel (sequence.pieces first).1 (deleted first)
      (sequence.roots (equation587PreviousRootIndex first))
      (sequence.roots (equation587CurrentRootIndex first))
      (sequence.previousRoot_subset_labelSet first) (sequence.piece_rootLabelSet_eq first)
      hd positive tau firstFactor prior;
    (∀ᵐ initial : Configuration d (sequence.pieces second).1.data.incidence.lineCount ∂volume,
      Integrable (fun firstNonroot : MoleculeNonrootConfiguration d (sequence.pieces first).1.data => sourceInput (sequence.pieces second).1
        (sequence.roots (equation587PreviousRootIndex second))
        (sequence.previousRoot_subset_labelSet second) secondFactor
        (fun middleRoot => firstKernel middleRoot firstNonroot) initial) volume) →
    ∀ᵐ root : LabelConfiguration d (sequence.roots (equation587CurrentRootIndex second)) ∂volume,
      let joint := fun paired : MoleculeNonrootConfiguration d (sequence.pieces second).1.data ×
          MoleculeNonrootConfiguration d (sequence.pieces first).1.data =>
        sourceStepKernel (sequence.pieces second).1 (deleted second)
          (sequence.roots (equation587PreviousRootIndex second))
          (sequence.roots (equation587CurrentRootIndex second))
          (sequence.previousRoot_subset_labelSet second) (sequence.piece_rootLabelSet_eq second)
          hd positive tau secondFactor (fun middleRoot => firstKernel middleRoot paired.2) root paired.1
      Integrable joint (volume.prod volume) →
      Section5GeometricMixedSourceWeight.iteratedSourceWeight sequence deleted hd positive tau fA forest boundary false (n + 2) bounded root =
        ∫ paired, joint paired ∂volume.prod volume := by
  dsimp only
  intro sections
  let first : PositiveCumulantLayerIndex ell.1 := ⟨n + 1, Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le n), (Nat.le_succ (n + 1)).trans bounded⟩⟩
  let second : PositiveCumulantLayerIndex ell.1 := ⟨n + 2, Finset.mem_Icc.mpr ⟨(Nat.succ_le_succ (Nat.zero_le n)).trans (Nat.le_succ (n + 1)), bounded⟩⟩
  have result := ae_sourceStep_twoStep (sequence.pieces first).1 (sequence.pieces second).1
    (deleted first) (deleted second)
    (sequence.roots (equation587PreviousRootIndex first))
    (sequence.roots (equation587CurrentRootIndex first))
    (sequence.roots (equation587CurrentRootIndex second))
    (sequence.previousRoot_subset_labelSet first) (sequence.previousRoot_subset_labelSet second)
    (sequence.piece_rootLabelSet_eq first) (sequence.piece_rootLabelSet_eq second)
    hd positive tau (fA (((first.1 - 1 : ℕ) : ℝ≥0) * tau.1))
    (fA (((second.1 - 1 : ℕ) : ℝ≥0) * tau.1))
    (Section5GeometricMixedSourceWeight.iteratedSourceWeight sequence deleted hd positive tau fA forest boundary false n ((Nat.le_succ n).trans ((Nat.le_succ (n + 1)).trans bounded))) sections
  exact result

end
end Boltzmann.HardSphere.Section5GeometricNestedIntegral
