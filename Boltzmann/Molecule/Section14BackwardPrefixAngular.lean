module

public import Boltzmann.Molecule.Section14BackwardPairAngular
public import Boltzmann.Molecule.Definition73FixedTopLiveLineSurface
public import Boltzmann.Molecule.Definition73BackwardPrefixJoint
public import Boltzmann.Molecule.Definition93ActualReverseLivePairIntegral

/-!
# Section 14: an actual mixed-kind backward-prefix angular step

Apply the C/O pair formula inside the EXISTING backward prefix recursion.
The original first owner is anchored; only the second live phase is
integrated. The complete prior history is drawn from the actual previous
kernel at the recovered original two-line update. All ordered output,
signed clock and spectator coordinates survive in the same joint test.
This is valid at every index, not just a singleton or terminal C atom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory CollisionJointReversal
open BackwardPrefixJoint BackwardPrefixSuccessor FixedTopLiveLineSurface
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The actual backward successor has its native C/O angular formula,
retaining the SAME complete prefix history and current full live state.
S-finiteness and recursion come from the existing constructed source. -/
theorem section14_lintegral_backwardPrefix_angular
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (topFirst : PhasePoint d)
    (spectators : Spectators d
      (actualBottomOwnerPair schedule presentations index).2
      (actualBottomOwnerPair schedule presentations index).1)
    {Q : Definition73LinePhaseConfiguration d M ×
      Definition73GrowingHistoryPrefix d M (index.val + 1) → ℝ≥0∞}
    (hQ : Measurable Q) :
    let owners := actualBottomOwnerPair schedule presentations index
    let distinct := actualBottomOwnerPair_distinct schedule path presentations index
    let top := topState owners.2 owners.1 distinct.symm topFirst spectators
    let kind := M.atomKind (schedule.atomAt index)
    let phaseFlip := fun phase : PhasePoint d =>
      match kind with | .C => (phase.1, -phase.2) | .O => phase
    let outputFlip := fun output : ℝ × (PhasePoint d × PhasePoint d) =>
      match kind with | .C => reverseOutput output | .O => output
    let anchor := phaseFlip topFirst
    (∫⁻ second : PhasePoint d, ∫⁻ history, Q (top second, history)
      ∂backwardPrefixKernel schedule path presentations epsilon (index.val + 1)
        (Nat.succ_le_of_lt index.isLt) (top second)) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          let second :=
            (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
          let originalSecond := phaseFlip second
          let output := outputFlip (time, definition73SerialOutput kind epsilon (time, (anchor, second)))
          ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
            ∫⁻ past, Q (top originalSecond, definition73GrowingHistoryAppend index.val
              (past, (actualTopOutputPair schedule presentations index (top originalSecond), output.1)))
              ∂backwardPrefixKernel schedule path presentations epsilon index.val (Nat.le_of_lt index.isLt)
                (Function.update (Function.update (top originalSecond) owners.1 output.2.1)
                  owners.2 output.2.2)
          ∂volume ∂HardSphere.collisionSphereMeasure d := by
  dsimp only
  let owners := actualBottomOwnerPair schedule presentations index
  let distinct := actualBottomOwnerPair_distinct schedule path presentations index
  let top := topState owners.2 owners.1 distinct.symm topFirst spectators
  let previous := backwardPrefixKernel (d := d) schedule path presentations epsilon index.val
    (Nat.le_of_lt index.isLt)
  letI : IsSFiniteKernel previous := isSFiniteKernel_backwardPrefixKernel
    schedule path presentations epsilon index.val (Nat.le_of_lt index.isLt)
  let Phi : LiveJoint d M × Definition73GrowingHistoryPrefix d M index.val → ℝ≥0∞ := fun point =>
    Q (point.1.2.2, definition73GrowingHistoryAppend index.val
      (point.2, (actualTopOutputPair schedule presentations index point.1.2.2, point.1.1)))
  have hPhi : Measurable Phi := by
    have htop : Measurable
        (fun point : LiveJoint d M × Definition73GrowingHistoryPrefix d M index.val => point.1.2.2) := by
      fun_prop
    have htime : Measurable
        (fun point : LiveJoint d M × Definition73GrowingHistoryPrefix d M index.val => point.1.1) := by
      fun_prop
    exact hQ.comp (htop.prodMk
      ((measurable_definition73GrowingHistoryAppend index.val).comp
        (measurable_snd.prodMk
          (((measurable_actualTopOutputPair schedule presentations index).comp htop).prodMk htime))))
  let historyKernel : Kernel (LiveJoint d M) (Definition73GrowingHistoryPrefix d M index.val) :=
    previous.comap (fun joint => joint.2.1) (measurable_fst.comp measurable_snd)
  let H : LiveJoint d M → ℝ≥0∞ := fun joint => ∫⁻ past, Phi (joint, past) ∂historyKernel joint
  have hH : Measurable H := hPhi.lintegral_kernel_prod_right' (κ := historyKernel)
  let pairJoint := fun pair : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
    (pair.2.1, (Function.update (Function.update (top pair.1) owners.1 pair.2.2.1)
      owners.2 pair.2.2.2, top pair.1))
  have htop : Measurable top := measurable_topState owners.2 owners.1 distinct.symm topFirst spectators
  have hpairJoint : Measurable pairJoint := by dsimp only [pairJoint]; fun_prop
  let T := H ∘ pairJoint
  have hT : Measurable T := hH.comp hpairJoint
  let kind := M.atomKind (schedule.atomAt index)
  let backward : Kernel (PhasePoint d × PhasePoint d) (ℝ × (PhasePoint d × PhasePoint d)) :=
    match kind with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  have readPair (second : PhasePoint d) :
      actualTopOutputPair schedule presentations index (top second) = (topFirst, second) := by
    exact Prod.ext
      (topState_second owners.2 owners.1 distinct.symm topFirst spectators second)
      (topState_first owners.2 owners.1 distinct.symm topFirst spectators second)
  have source (second : PhasePoint d) :
      (∫⁻ history, Q (top second, history)
        ∂backwardPrefixKernel schedule path presentations epsilon (index.val + 1)
          (Nat.succ_le_of_lt index.isLt) (top second)) =
        ∫⁻ output, T (second, output) ∂backward (topFirst, second) := by
    rw [backwardPrefixKernel_succ]
    rw [lintegral_backwardPrefixSuccessor schedule path presentations index epsilon previous (top second) hQ]
    have testMeasurable : Measurable (fun step : ℝ × Definition73LinePhaseConfiguration d M =>
        H (step.1, (step.2, top second))) :=
      hH.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    have pairFormula := ActualReverseLivePairIntegral.lintegral_actualReverseLiveKernel_pair
      schedule path presentations index epsilon (top second) testMeasurable
    rw [readPair] at pairFormula
    exact pairFormula
  calc
    _ = ∫⁻ second : PhasePoint d, ∫⁻ output, T (second, output) ∂backward (topFirst, second) :=
      lintegral_congr source
    _ = _ := section14_lintegral_backward_pair_angular hd he kind topFirst hT

end

end Boltzmann.Molecule
