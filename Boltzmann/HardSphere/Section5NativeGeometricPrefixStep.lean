module

public import Boltzmann.HardSphere.Section5GeometricOperatorReadback

/-!
# The actual native algebra for one history-prefix step

Apply a proved coordinate/input identity to the original geometric unsigned
operator. Its complete raw fiber and reduction-support indicator are kept.
The exceptional history consumer supplies this input identity from its
actual insert coordinates and preceding finite induction. No history or
whole-Q estimate is an assumption of this algebraic step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5NativeGeometricPrefixStep
open Classical Boltzmann.Molecule
open Definition322323GeometricDynamicsIntegral
open Section15StructuralEngine.Section5GeometricOperatorReadback
noncomputable section

variable {data : MoleculeData} (deleted : AllODeletedCMolecule data)
  (labels : NormalizedLineLabeling data.incidence)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private theorem native_scale (left right : ℝ)
    (density : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) :
    geometricUnsignedOperator deleted labels hd positive tau
        (fun initial => left * density initial * right) output =
      left * geometricUnsignedOperator deleted labels hd positive tau density output * right := by
  unfold geometricUnsignedOperator
  rw [← tsum_mul_left, ← tsum_mul_right]
  apply tsum_congr
  intro initial
  by_cases member : initial.1 ∈ geometricReductionSupport deleted labels hd positive tau
  · simp only [Set.indicator_of_mem member]
  · simp only [Set.indicator_of_notMem member, mul_zero, zero_mul]

/-- A real coordinate readback passes through the same complete native
operator, retaining the current and preceding epsilon scales and the
unchanged complementary factor. -/
theorem geometricUnsignedOperator_insert_step {N : ℕ}
    (embedding : Fin data.incidence.lineCount ↪ Fin N)
    (output : Configuration d N)
    (previous : Configuration d N → ℝ)
    (density : Configuration d data.incidence.lineCount → ℝ)
    (previousScale currentScale remaining : ℝ)
    (inputRead : ∀ localInput,
      previousScale * previous (insertConfiguration embedding localInput output) =
        density localInput * remaining) :
    (currentScale * previousScale) * geometricUnsignedOperator deleted labels hd positive tau
        (fun localInput => previous (insertConfiguration embedding localInput output))
        (fun particle => output (embedding particle)) =
      currentScale * geometricUnsignedOperator deleted labels hd positive tau density
        (fun particle => output (embedding particle)) * remaining := by
  let native := geometricUnsignedOperator deleted labels hd positive tau
  let project : Configuration d data.incidence.lineCount := fun particle => output (embedding particle)
  have scalePrevious : previousScale * native
        (fun localInput => previous (insertConfiguration embedding localInput output)) project =
      native (fun localInput => previousScale *
        previous (insertConfiguration embedding localInput output)) project := by
    have read := native_scale deleted labels hd positive tau previousScale 1
      (fun localInput => previous (insertConfiguration embedding localInput output)) project
    simpa only [mul_one] using read.symm
  have scaleRemaining : native (fun localInput => density localInput * remaining) project =
      native density project * remaining := by
    simpa only [one_mul] using native_scale deleted labels hd positive tau 1 remaining density project
  change (currentScale * previousScale) * native _ project = currentScale * native density project * remaining
  rw [mul_assoc, scalePrevious]
  simp_rw [inputRead]
  rw [scaleRemaining, mul_assoc]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5NativeGeometricPrefixStep
