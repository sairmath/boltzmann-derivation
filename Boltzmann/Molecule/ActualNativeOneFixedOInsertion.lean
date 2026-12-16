module

public import Boltzmann.Molecule.ActualTerminalOAngularReadback
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomAngular
public import Boltzmann.Molecule.ActualOneFixedTopAngular

/-!
# A native one-fixed O kernel consumes the actual original past and suffix

The test inserted in the native kernel is not an assumed local source law.
It is the literal original backward-prefix and full forward-suffix integral,
with every spectator and the SAME joint Q. Its measurability is proved here.
Reading the native ordered output/time after either bottom or top decoding
is proved pointwise, then the existing normalized native angular theorem
is applied to this actual test. O never reverses its clock or velocities.

`slot = 1` exchanges both phase branches in the original rest test, retaining
the time. Thus an adapted first-slot native presentation need not silently
be identified with the original first-slot presentation. The actual terminal
shape and chosen side are supplied by C2018's proved finite presentation
theorem; the source-side outer slot1 change is a separate exact symmetry.

The native normalization E_N is explicit. When inserted in C2015/C2016,
their original E_M and epsilon^(d-1) multiply BOTH sides of these identities.
No normalization of the genuine past/suffix mass, source equality premise,
ambient AE restriction, rough-indicator limit, or all-terminal composition
is introduced. Ignored prototype: ROOT alone compiles and promotes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNativeOneFixedOInsertion

open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixJoint BackwardPrefixSuccessor GrowingHistorySuffixFactorization
open FixedTopLiveLineSurface TerminalFixedTopRawSurface
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Exact comparison of an adapted first-fixed native presentation with
the original two slots: exchange the pair together, never the clock. -/
def orientOutput (slot : Fin 2) (output : Definition73LocalPhaseTimeOutput d) :
    Definition73LocalPhaseTimeOutput d :=
  if slot = 0 then output else ((output.1.2, output.1.1), output.2)

theorem measurable_orientOutput (slot : Fin 2) :
    Measurable (orientOutput (d := d) slot) := by
  unfold orientOutput
  by_cases first : slot = 0
  · simp only [ite_eq_left first]
    exact measurable_id
  · simp only [ite_eq_right first]
    fun_prop

variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)

local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "Past" => Definition73GrowingHistoryPrefix d M (Fin.val index)
local notation "Next" => Definition73GrowingHistoryPrefix d M (Fin.val index + 1)
local notation "owners" => actualBottomOwnerPair schedule presentations index
local notation "distinct" => actualBottomOwnerPair_distinct schedule hpath presentations index
local notation "Rest" => Spectators d (Prod.snd owners) (Prod.fst owners)
local notation "Top" => topState (Prod.snd owners) (Prod.fst owners) (Ne.symm distinct)

/-- The original scheduled past and complete supplied suffix remain coupled
to the SAME Q. No probability, independence or scalar marginal is used. -/
def actualOJointRest (epsilon : ℝ) (remaining : ℕ)
    (bound : (Fin.val index + 1) + remaining ≤ M.atomCount)
    (spectators : Rest) (slot : Fin 2)
    (Q : Lines × (Next × Definition73GrowingHistoryPrefix d M
      ((Fin.val index + 1) + remaining)) → ℝ≥0∞)
    (output : Definition73LocalPhaseTimeOutput d) : ℝ≥0∞ :=
  let ordered := orientOutput slot output
  let live := Top ordered.1.1 spectators ordered.1.2
  ∫⁻ past : Past,
    let history := definition73GrowingHistoryAppend (Fin.val index) (past, ordered)
    ∫⁻ future, Q (live, (history, future))
      ∂growingHistorySuffixKernel schedule hpath presentations epsilon
        (Fin.val index + 1) remaining bound history
    ∂backwardPrefixKernel schedule hpath presentations epsilon (Fin.val index)
      (Nat.le_of_lt (Fin.isLt index)) live

/-- Measurability of the actual rest is derived from the original kernels;
it is not an additional native-kernel application hypothesis. -/
theorem measurable_actualOJointRest (epsilon : ℝ) (remaining : ℕ)
    (bound : (Fin.val index + 1) + remaining ≤ M.atomCount)
    (spectators : Rest) (slot : Fin 2)
    {Q : Lines × (Next × Definition73GrowingHistoryPrefix d M
      ((Fin.val index + 1) + remaining)) → ℝ≥0∞}
    (hQ : Measurable Q) :
    Measurable (actualOJointRest schedule hpath presentations index epsilon
      remaining bound spectators slot Q) := by
  let suffix := growingHistorySuffixKernel (d := d) schedule hpath presentations epsilon
    (Fin.val index + 1) remaining bound
  letI : IsSFiniteKernel suffix := isSFiniteKernel_growingHistorySuffixKernel
    schedule hpath presentations epsilon (Fin.val index + 1) remaining bound
  let F : Lines × Next → ℝ≥0∞ := fun point =>
    ∫⁻ future, Q (point.1, (point.2, future)) ∂suffix point.2
  have hF : Measurable F := by
    have hbody : Measurable (fun point : (Lines × Next) ×
        Definition73GrowingHistoryPrefix d M ((Fin.val index + 1) + remaining) =>
        Q (point.1.1, (point.1.2, point.2))) := by
      apply hQ.comp
      fun_prop
    simpa only [F, Kernel.comap_apply] using
      hbody.lintegral_kernel_prod_right' (κ := suffix.comap Prod.snd measurable_snd)
  let live : Definition73LocalPhaseTimeOutput d → Lines := fun output =>
    Top (orientOutput slot output).1.1 spectators (orientOutput slot output).1.2
  have hlive : Measurable live := by
    let chart := definition73TwoLinePhaseMeasurableEquiv (d := d)
      (Prod.snd owners) (Prod.fst owners) (Ne.symm distinct)
    change Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      chart.symm (((orientOutput slot output).1.2,
        (orientOutput slot output).1.1), spectators))
    apply chart.symm.measurable.comp
    exact (((measurable_snd.comp measurable_fst).comp
        (measurable_orientOutput slot)).prodMk
      ((measurable_fst.comp measurable_fst).comp
        (measurable_orientOutput slot))).prodMk measurable_const
  let previous := backwardPrefixKernel (d := d) schedule hpath presentations epsilon
    (Fin.val index) (Nat.le_of_lt (Fin.isLt index))
  letI : IsSFiniteKernel previous := isSFiniteKernel_backwardPrefixKernel
    schedule hpath presentations epsilon (Fin.val index) (Nat.le_of_lt (Fin.isLt index))
  have hbody : Measurable (fun point : Definition73LocalPhaseTimeOutput d × Past =>
      F (live point.1, definition73GrowingHistoryAppend (Fin.val index)
        (point.2, orientOutput slot point.1))) :=
    hF.comp ((hlive.comp measurable_fst).prodMk
      ((measurable_definition73GrowingHistoryAppend (Fin.val index)).comp
        (measurable_snd.prodMk ((measurable_orientOutput slot).comp measurable_fst))))
  unfold actualOJointRest
  simpa only [F, suffix, previous, live, Kernel.comap_apply] using
    hbody.lintegral_kernel_prod_right' (κ := previous.comap live hlive)

private theorem output_after_update {N : RawIncidence} {atom : N.Atom}
    (p : N.Definition73AtomBranchPresentation atom) (path : N.LinePathWellFormed)
    (state : Definition73AllEdgeRealAssociatedVariables d N)
    (output : Definition73LocalPhaseTimeOutput d) :
    p.kernelOutputCoordinates (p.updateAllEdgePhaseTimeState state output) = output :=
  Prod.ext (p.updateAllEdgePhaseTimeState_outgoingPhasePair path state output)
    (p.updateAllEdgePhaseTimeState_time_self state output)

private theorem output_after_singleton_chart {N : RawIncidence}
    (nativeSchedule : N.Definition73AtomLinearization) (nativePath : N.LinePathWellFormed)
    (nativePresentations : N.Definition73AtomBranchPresentationFamily)
    (one : N.atomCount = 1)
    (bottom : Definition73BottomEndPhaseConfiguration d N)
    (output : Definition73LocalPhaseTimeOutput d) :
    let nativeIndex : Fin N.atomCount := ⟨0, by omega⟩
    (nativePresentations (nativeSchedule.atomAt nativeIndex)).kernelOutputCoordinates
      (terminalRawChart nativeSchedule nativePath nativePresentations nativeIndex one.symm
        (definition73GrowingHistoryAppend 0 ((bottom, Fin.elim0), output))) = output := by
  let nativeIndex : Fin N.atomCount := ⟨0, by omega⟩
  let history := definition73GrowingHistoryAppend (d := d) (M := N) 0
    ((bottom, Fin.elim0), output)
  have coordinates := terminalRawChart_coordinates nativeSchedule nativePath
    nativePresentations nativeIndex one.symm history
  have coordinate := congrFun (congrArg Prod.snd coordinates)
    (nativeSchedule.atomAt nativeIndex)
  change (nativePresentations (nativeSchedule.atomAt nativeIndex)).kernelOutputCoordinates
      (terminalRawChart nativeSchedule nativePath nativePresentations nativeIndex one.symm
        history) = history.2 (Fin.cast one (nativeSchedule.indexOf
          (nativeSchedule.atomAt nativeIndex))) at coordinate
  rw [nativeSchedule.indexOf_atomAt] at coordinate
  have last : Fin.cast one nativeIndex = Fin.last 0 := Subsingleton.elim _ _
  simpa only [history, last, definition73GrowingHistoryAppend, Fin.snoc_last] using coordinate

/-- Actual original past/suffix insertion in the native BOTTOM-fixed O
kernel. The slot parameter applies the exact whole-pair comparison with the
original atom; the native radius normalization is left visible. -/
theorem lintegral_actualRest_nativeBottom_O
    {N : RawIncidence} (nativeSchedule : N.Definition73AtomLinearization)
    (nativePath : N.LinePathWellFormed)
    (nativePresentations : N.Definition73AtomBranchPresentationFamily)
    (one : N.atomCount = 1)
    (bottom_shape : ∀ edge : N.Edge, N.IsBottomEnd edge ↔
      edge = (nativePresentations (nativeSchedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (nativePresentations (nativeSchedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : N.Edge, edge ∈ N.fixedEndEdges ↔
      edge = (nativePresentations (nativeSchedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    (kind : N.atomKind (nativeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (fixed : RetainedFixedBottomDisintegration.FixedBottomPhase d N)
    (remaining : ℕ) (bound : (Fin.val index + 1) + remaining ≤ M.atomCount)
    (spectators : Rest) (slot : Fin 2)
    {Q : Lines × (Next × Definition73GrowingHistoryPrefix d M
      ((Fin.val index + 1) + remaining)) → ℝ≥0∞} (hQ : Measurable Q) :
    let atom := nativeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let first : RetainedFixedBottomDisintegration.FixedBottomEdge N :=
      ⟨⟨(nativePresentations atom).bottomEdgeAtSlot 0,
        (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
    let anchor := fixed first
    let R := actualOJointRest schedule hpath presentations index epsilon
      remaining bound spectators slot Q
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d N epsilon) *
      (∫⁻ state, R ((nativePresentations atom).kernelOutputCoordinates state)
        ∂(RetainedFixedBottomDisintegration.retainedFixedBottomKernel
          nativeSchedule nativePresentations epsilon fixed)) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        let partner : PhasePoint d :=
          (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
        ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
          R ((anchor, partner), time)
        ∂volume ∂HardSphere.collisionSphereMeasure d := by
  let atom := nativeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let p := nativePresentations atom
  let R := actualOJointRest schedule hpath presentations index epsilon
    remaining bound spectators slot Q
  have hR : Measurable R := measurable_actualOJointRest
    schedule hpath presentations index epsilon remaining bound spectators slot hQ
  have identity := ActualOneFixedBottomAngular.lintegral_retainedFixedBottomKernel_normalized_angular
    hd nativeSchedule nativePath nativePresentations one bottom_shape fixed_shape he fixed
    (hR.comp p.measurable_kernelOutputCoordinates)
  have readback (state : Definition73AllEdgeRealAssociatedVariables d N)
      (output : Definition73LocalPhaseTimeOutput d) :
      p.kernelOutputCoordinates (p.updateAllEdgePhaseTimeState state output) = output :=
    output_after_update p nativePath state output
  simpa only [Function.comp_apply, R, p, atom, kind, definition73SerialOutput,
    readback] using identity

/-- The same actual original rest is inserted in the native TOP-fixed O
kernel. The complete inverse-history decoder reads the appended output and
the SAME signed time, so there is no C-style reversal hidden in this case. -/
theorem lintegral_actualRest_nativeTop_O
    {N : RawIncidence} (nativeSchedule : N.Definition73AtomLinearization)
    (nativePath : N.LinePathWellFormed)
    (nativePresentations : N.Definition73AtomBranchPresentationFamily)
    (one : N.atomCount = 1)
    (top_shape : ∀ edge : N.Edge, N.IsTopEnd edge ↔
      edge = (nativePresentations (nativeSchedule.atomAt
        (⟨0, by omega⟩ : Fin N.atomCount))).topEdgeAtSlot 0 ∨
      edge = (nativePresentations (nativeSchedule.atomAt
        (⟨0, by omega⟩ : Fin N.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : N.Edge, edge ∈ N.fixedEndEdges ↔
      edge = (nativePresentations (nativeSchedule.atomAt
        (⟨0, by omega⟩ : Fin N.atomCount))).topEdgeAtSlot 0)
    (kind : N.atomKind (nativeSchedule.atomAt (⟨0, by omega⟩ : Fin N.atomCount)) = .O)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (fixed : RetainedFixedTopDisintegration.FixedTopPhase d N)
    (remaining : ℕ) (bound : (Fin.val index + 1) + remaining ≤ M.atomCount)
    (spectators : Rest) (slot : Fin 2)
    {Q : Lines × (Next × Definition73GrowingHistoryPrefix d M
      ((Fin.val index + 1) + remaining)) → ℝ≥0∞} (hQ : Measurable Q) :
    let nativeIndex : Fin N.atomCount := ⟨0, by omega⟩
    let p := nativePresentations (nativeSchedule.atomAt nativeIndex)
    let first : RetainedFixedTopDisintegration.FixedTopEdge N :=
      ⟨⟨p.topEdgeAtSlot 0, (top_shape _).mpr (Or.inl rfl)⟩,
        (fixed_shape _).mpr rfl⟩
    let anchor := fixed first
    let R := actualOJointRest schedule hpath presentations index epsilon
      remaining bound spectators slot Q
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d N epsilon) *
      (∫⁻ state, R (p.kernelOutputCoordinates state)
        ∂(RetainedFixedTopDisintegration.retainedFixedTopKernel
          nativeSchedule nativePath nativePresentations epsilon fixed)) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        let partner : PhasePoint d :=
          (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
        ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
          R ((anchor, partner), time)
        ∂volume ∂HardSphere.collisionSphereMeasure d := by
  let nativeIndex : Fin N.atomCount := ⟨0, by omega⟩
  let p := nativePresentations (nativeSchedule.atomAt nativeIndex)
  let R := actualOJointRest schedule hpath presentations index epsilon
    remaining bound spectators slot Q
  have hR : Measurable R := measurable_actualOJointRest
    schedule hpath presentations index epsilon remaining bound spectators slot hQ
  have identity := ActualOneFixedTopAngular.lintegral_retainedFixedTopKernel_normalized_angular
    hd nativeSchedule nativePath nativePresentations one top_shape fixed_shape he fixed
    (hR.comp p.measurable_kernelOutputCoordinates)
  simp only [kind, definition73SerialOutput] at identity
  have readback (lines : Definition73LinePhaseConfiguration d N)
      (output : Definition73LocalPhaseTimeOutput d) :
      p.kernelOutputCoordinates
        (terminalRawChart nativeSchedule nativePath nativePresentations nativeIndex one.symm
          (definition73GrowingHistoryAppend 0
            (BackwardPrefixBase.backwardZeroHistory nativePath lines, output))) = output := by
    exact output_after_singleton_chart nativeSchedule nativePath nativePresentations one
      (BackwardPrefixBase.backwardZeroHistory nativePath lines).1 output
  simpa only [Function.comp_apply, R, p, nativeIndex, readback] using identity

end

end Boltzmann.Molecule.ActualNativeOneFixedOInsertion
