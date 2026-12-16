module

public import Boltzmann.Molecule.ActualFinitePrefixIntegral

/-!
# Joint measurability of the actual attached native polar prefix

The input varies every simultaneous residual, every angular tuple on the
literal attached prefix, and the full spectator tuple. The output retains
the complete rebuilt tuple AND the complete accumulated weight. Every
copied-anchor residual offset remains variable. The companion clock result
varies both the same attached angular family and all original signed clocks.

These are concrete measurable maps for the successor retained-source
integral, not source matching or independence assumptions. An actual finite
retained carrier enters by the existing measurable `updateFinset` map before
these maps; no outside angular completion or default normal is required.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativePrefixMeasurability

open Classical MeasureTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalPartnerSourceChart
open ActualTerminalClassStarSource ActualNonownerNativeCopyFactor
open ActualOrderedNativeElimination ActualJointZeroAnchor ActualOrderedComplementZero
open ActualNativePolarPrefix ActualFinitePrefixIntegral
open scoped ENNReal InnerProductSpace

noncomputable section

attribute [local instance] Classical.propDecidable

private theorem measurable_residualOffset
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (outgoing : ↥active → RootCoordinate tree)
    (d : ℕ) (coordinate : RootCoordinate tree) :
    Measurable (residualOffset tree active outgoing d coordinate) := by
  change Measurable (fun residual : ↥active → PhasePoint d =>
    residualOffset tree active outgoing d coordinate residual)
  by_cases selected : coordinate ∈ Set.range outgoing
  · simpa only [residualOffset, dite_eq_left selected] using
      (measurable_pi_apply (Classical.choose selected) :
        Measurable (fun residual : ↥active → PhasePoint d =>
          residual (Classical.choose selected)))
  · simpa only [residualOffset, dite_eq_right selected] using
      (measurable_const : Measurable (fun _ : ↥active → PhasePoint d => (0 : PhasePoint d)))

private theorem measurable_nativePolarStep_attached
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (d : ℕ) (epsilon : ℝ) (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (hr : ∀ a, Measurable (radial a)) (i : ↥active) :
    Measurable (fun point : ((↥active → PhasePoint d) × Angular d) ×
        ({r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d) =>
      nativePolarStep tree active incoming outgoing different ownIncoming ownOutgoing atom copy
        d epsilon radial point.1.1
        (fun _ => point.1.2.1) (fun _ => point.1.2.2.1)
        (fun _ => point.1.2.2.2.1) (fun _ => point.1.2.2.2.2) point.2 i) := by
  let S := {r : RootCoordinate tree // r ∉ Set.range outgoing}
  let U := ((↥active → PhasePoint d) × Angular d) × (S → PhasePoint d)
  let selected : S := ⟨incoming i,
    incoming_not_selected tree active incoming outgoing different ownIncoming ownOutgoing i⟩
  let anchorTag := spectatorRetraction tree active incoming outgoing different
    ownIncoming ownOutgoing (Sum.inr (copy i).1.val)
  let anchor : U → PhasePoint d := fun point =>
    residualOffset tree active outgoing d (Sum.inr (copy i).1.val) point.1.1 +
      point.2 anchorTag
  let phase : U → PhasePoint d := fun point =>
    ((anchor point).1 + point.1.2.2.1 • ((anchor point).2 - point.1.2.1) -
      point.1.2.2.2.1.val • (point.1.2.2.2.2 : Velocity d), point.1.2.1)
  let originalAtom := terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩
  let weight : U → ℝ≥0∞ := fun point =>
    ENNReal.ofReal (point.1.2.2.2.1.val ^ (d - 1)) *
      (radial originalAtom (point.1.2.2.2.1.val - epsilon) *
        (ENNReal.ofReal (point.1.2.2.2.1.val / epsilon) *
          ENNReal.ofReal (-min
            (⟪(anchor point).2 - point.1.2.1, (point.1.2.2.2.2 : Velocity d)⟫_ℝ) 0)))
  have hResidual : Measurable (fun point : U => point.1.1) := measurable_fst.fst
  have hAngular : Measurable (fun point : U => point.1.2) := measurable_fst.snd
  have hSpectators : Measurable (fun point : U => point.2) := measurable_snd
  have hOffset : Measurable (fun point : U =>
      residualOffset tree active outgoing d (Sum.inr (copy i).1.val) point.1.1) :=
    (measurable_residualOffset tree active outgoing d (Sum.inr (copy i).1.val)).comp hResidual
  have hAnchor : Measurable anchor :=
    hOffset.add ((measurable_pi_apply anchorTag).comp hSpectators)
  have hVelocity : Measurable (fun point : U => (point.1.2.1 : Velocity d)) := hAngular.fst
  have hTime : Measurable (fun point : U => (point.1.2.2.1 : ℝ)) := hAngular.snd.fst
  have hRadius : Measurable (fun point : U => (point.1.2.2.2.1.val : ℝ)) :=
    measurable_subtype_coe.comp hAngular.snd.snd.fst
  have hNormal : Measurable (fun point : U => (point.1.2.2.2.2 : Velocity d)) :=
    measurable_subtype_coe.comp hAngular.snd.snd.snd
  have hRelative : Measurable (fun point : U =>
      ((anchor point).2 - point.1.2.1 : Velocity d)) := hAnchor.snd.sub hVelocity
  have hDisplacement : Measurable (fun point : U =>
      (point.1.2.2.1 • ((anchor point).2 - point.1.2.1) : Position d)) :=
    hTime.smul hRelative
  have hRadialDisplacement : Measurable (fun point : U =>
      (point.1.2.2.2.1.val • (point.1.2.2.2.2 : Velocity d) : Position d)) :=
    hRadius.smul hNormal
  have hPosition : Measurable (fun point : U =>
      ((anchor point).1 + point.1.2.2.1 • ((anchor point).2 - point.1.2.1) -
        point.1.2.2.2.1.val • (point.1.2.2.2.2 : Velocity d) : Position d)) :=
    (hAnchor.fst.add hDisplacement).sub hRadialDisplacement
  have hPhase : Measurable phase := hPosition.prodMk hVelocity
  have hJacobian : Measurable (fun point : U =>
      ENNReal.ofReal (point.1.2.2.2.1.val ^ (d - 1))) :=
    ENNReal.measurable_ofReal.comp (hRadius.pow_const (d - 1))
  have hRadial : Measurable (fun point : U =>
      radial originalAtom (point.1.2.2.2.1.val - epsilon)) :=
    (hr originalAtom).comp (hRadius.sub measurable_const)
  have hRatio : Measurable (fun point : U =>
      ENNReal.ofReal (point.1.2.2.2.1.val / epsilon)) :=
    ENNReal.measurable_ofReal.comp (hRadius.div_const epsilon)
  have hInner : Measurable (fun point : U =>
      (⟪(anchor point).2 - point.1.2.1, (point.1.2.2.2.2 : Velocity d)⟫_ℝ : ℝ)) :=
    hRelative.inner hNormal
  have hNegativeFlux : Measurable (fun point : U =>
      ENNReal.ofReal (-min
        (⟪(anchor point).2 - point.1.2.1, (point.1.2.2.2.2 : Velocity d)⟫_ℝ) 0)) :=
    ENNReal.measurable_ofReal.comp (hInner.min measurable_const).neg
  have hWeight : Measurable weight := hJacobian.mul (hRadial.mul (hRatio.mul hNegativeFlux))
  have hUpdate : Measurable (fun point : U =>
      Function.update point.2 selected (phase point)) :=
    measurable_update'.comp (hSpectators.prodMk hPhase)
  change Measurable (fun point : U => (Function.update point.2 selected (phase point), weight point))
  exact hUpdate.prodMk hWeight

/-- The actual attached-prefix reconstruction is jointly measurable in
ALL residuals, only the actual prefix's angular parameters, and the entire
retained-input spectator tuple. The complete accumulated weight is included.
There is no outside angular family and no nonempty/positive-dimension premise. -/
theorem measurable_prefixReconstruction
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (d : ℕ) (epsilon : ℝ) (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (hr : ∀ a, Measurable (radial a)) (m : ℕ) :
    Measurable (fun point :
        ((↥active → PhasePoint d) × (PrefixIndex tree active m → Angular d)) ×
          ({r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d) =>
      prefixReconstruction tree active incoming outgoing different ownIncoming ownOutgoing
        atom copy d epsilon radial point.1.1 m point.1.2 point.2) := by
  let P := PrefixIndex tree active m
  let S := {r : RootCoordinate tree // r ∉ Set.range outgoing}
  let U := ((↥active → PhasePoint d) × (P → Angular d)) × (S → PhasePoint d)
  let R := (S → PhasePoint d) × ℝ≥0∞
  let advance := fun (point : U) (current : R) (i : P) =>
    let step := nativePolarStep tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy d epsilon radial point.1.1
      (fun _ => (point.1.2 i).1) (fun _ => (point.1.2 i).2.1)
      (fun _ => (point.1.2 i).2.2.1) (fun _ => (point.1.2 i).2.2.2) current.1 i.val
    (step.1, current.2 * step.2)
  have hAdvance (current : U → R) (hCurrent : Measurable current) (i : P) :
      Measurable (fun point : U => advance point (current point) i) := by
    have hResidual : Measurable (fun point : U => point.1.1) := measurable_fst.fst
    have hAngular : Measurable (fun point : U => point.1.2 i) :=
      (measurable_pi_apply i).comp measurable_fst.snd
    have hInput : Measurable (fun point : U =>
        ((point.1.1, point.1.2 i), (current point).1)) :=
      (hResidual.prodMk hAngular).prodMk hCurrent.fst
    have hStep :=
      (measurable_nativePolarStep_attached tree active incoming outgoing different
        ownIncoming ownOutgoing atom copy d epsilon radial hr i.val).comp hInput
    exact hStep.fst.prodMk (hCurrent.snd.mul hStep.snd)
  have foldMeasurable : ∀ order : List P, ∀ current : U → R, Measurable current →
      Measurable (fun point : U => order.foldl (advance point) (current point)) := by
    intro order
    induction order with
    | nil => intro current hCurrent; exact hCurrent
    | cons i tail ih =>
        intro current hCurrent
        change Measurable (fun point : U =>
          tail.foldl (advance point) (advance point (current point) i))
        exact ih (fun point : U => advance point (current point) i)
          (hAdvance current hCurrent i)
  exact foldMeasurable ((selectedExecutionOrder tree active).take m).attach
    (fun point : U => (point.2, 1)) (measurable_snd.prodMk measurable_const)

/-- Original signed clocks and the actual prefix angular parameters vary
jointly. Each literal original atom is updated at its own selected time;
unselected clocks remain full source inputs. -/
theorem measurable_prefixClocks
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (d : ℕ) (m : ℕ) :
    Measurable (fun point : (PrefixIndex tree active m → Angular d) ×
        (data.incidence.Atom → ℝ) =>
      prefixClocks tree active atom d m point.1 point.2) := by
  let P := PrefixIndex tree active m
  let T := data.incidence.Atom → ℝ
  let U := (P → Angular d) × T
  let advance := fun (point : U) (current : T) (i : P) =>
    Function.update current (terminalAtomSigmaEquiv tree ⟨i.val.val, atom i.val⟩)
      (point.1 i).2.1
  have hAdvance (current : U → T) (hCurrent : Measurable current) (i : P) :
      Measurable (fun point : U => advance point (current point) i) := by
    have hAngular : Measurable (fun point : U => point.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    exact measurable_update'.comp (hCurrent.prodMk hAngular.snd.fst)
  have foldMeasurable : ∀ order : List P, ∀ current : U → T, Measurable current →
      Measurable (fun point : U => order.foldl (advance point) (current point)) := by
    intro order
    induction order with
    | nil => intro current hCurrent; exact hCurrent
    | cons i tail ih =>
        intro current hCurrent
        change Measurable (fun point : U =>
          tail.foldl (advance point) (advance point (current point) i))
        exact ih (fun point : U => advance point (current point) i)
          (hAdvance current hCurrent i)
  exact foldMeasurable ((selectedExecutionOrder tree active).take m).attach
    (fun point : U => point.2) measurable_snd

end

end Boltzmann.Molecule.NativePrefixMeasurability
