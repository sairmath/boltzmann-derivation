module

public import Boltzmann.Molecule.Section14BackwardPairAngular
public import Boltzmann.Molecule.Definition73FixedTopSlotSurface

/-!
# Section 14: either original top slot can be the anchored branch

The original free top need not occupy a preferred presentation slot.
Actual C reverse and O regular branch covariance move the anchor to
slot zero while swapping the recovered ordered output back. The original
presentation, signed time, kernel and arbitrary joint test are retained.
The resulting angular formula applies to both actual slot orientations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory CollisionJointReversal FixedTopSlotSurface
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

/-- Either original anchored slot is reduced to the same actual ordered
pair kernel, with the recovered output swapped back explicitly. -/
theorem section14_lintegral_backward_pair_atSlot {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (slot : Fin 2) (anchor : PhasePoint d)
    {T : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞}
    (hT : Measurable T) :
    let backward : Kernel (PhasePoint d × PhasePoint d) (ℝ × (PhasePoint d × PhasePoint d)) :=
      match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)
    (∫⁻ second : PhasePoint d, ∫⁻ output, T (second, output)
      ∂backward (topAtSlot slot anchor second)) =
      ∫⁻ second : PhasePoint d, ∫⁻ output,
        T (second, if slot = 0 then output else definition73LocalTimePhaseBranchSwap d output)
        ∂backward (anchor, second) := by
  dsimp only
  apply lintegral_congr
  intro second
  have htest : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) => T (second, output)) :=
    hT.comp measurable_prodMk_left
  fin_cases slot
  · rfl
  · cases kind with
    | C =>
        change (∫⁻ output, T (second, output)
          ∂reverseContactKernel d epsilon (Prod.swap (anchor, second))) =
          ∫⁻ output, T (second, definition73LocalTimePhaseBranchSwap d output)
            ∂reverseContactKernel d epsilon (anchor, second)
        rw [reverseContactKernel_branchSwap epsilon (anchor, second)]
        exact lintegral_map htest (definition73LocalTimePhaseBranchSwap d).measurable
    | O =>
        change (∫⁻ output, T (second, output)
          ∂definition73RegularContactKernel d .O (epsilon, Prod.swap (anchor, second))) =
          ∫⁻ output, T (second, definition73LocalTimePhaseBranchSwap d output)
            ∂definition73RegularContactKernel d .O (epsilon, (anchor, second))
        rw [definition73RegularContactKernel_branchSwap .O epsilon (anchor, second)]
        exact lintegral_map htest (definition73LocalTimePhaseBranchSwap d).measurable

/-- The actual mixed C/O angular step at either original anchored slot.
The branch orientation is literal, including original ordered outputs. -/
theorem section14_lintegral_backward_pair_atSlot_angular
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (kind : AtomKind) (slot : Fin 2) (topAnchor : PhasePoint d)
    {T : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞}
    (hT : Measurable T) :
    let phaseFlip := fun phase : PhasePoint d =>
      match kind with | .C => (phase.1, -phase.2) | .O => phase
    let outputFlip := fun output : ℝ × (PhasePoint d × PhasePoint d) =>
      match kind with | .C => reverseOutput output | .O => output
    let anchor := phaseFlip topAnchor
    let backward : Kernel (PhasePoint d × PhasePoint d) (ℝ × (PhasePoint d × PhasePoint d)) :=
      match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)
    (∫⁻ second : PhasePoint d, ∫⁻ output, T (second, output)
      ∂backward (topAtSlot slot topAnchor second)) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          let second :=
            (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
          let output := outputFlip (time, definition73SerialOutput kind epsilon (time, (anchor, second)))
          ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
            T (phaseFlip second, if slot = 0 then output else definition73LocalTimePhaseBranchSwap d output)
          ∂volume ∂HardSphere.collisionSphereMeasure d := by
  dsimp only
  let oriented := fun pair : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
    T (pair.1, if slot = 0 then pair.2 else definition73LocalTimePhaseBranchSwap d pair.2)
  have measurableOriented : Measurable oriented := by
    unfold oriented
    split_ifs
    · exact hT
    · exact hT.comp (measurable_fst.prodMk
        ((definition73LocalTimePhaseBranchSwap d).measurable.comp measurable_snd))
  exact (section14_lintegral_backward_pair_atSlot kind epsilon slot topAnchor hT).trans
    (section14_lintegral_backward_pair_angular hd he kind topAnchor measurableOriented)

end

end Boltzmann.Molecule
