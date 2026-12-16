module

public import Boltzmann.Molecule.ActualFinitePrefixRadialReadback
public import Boltzmann.Molecule.NativePrefixMeasurability
public import Boltzmann.Molecule.RetainedMarginalNativePolar

/-!
# The actual next native polar coordinate on the retained prefix source

This consumer fixes the full simultaneous residual tuple, the actual
attached earlier angular parameters and all complementary original clocks.
It extracts exactly the next retained spectator coordinate and its signed
time from the actual finite-prefix integrand. The same original reader, Q,
vector extraction union and finite radial/flux remainder are retained.

The copied anchor, its update invariance, next-coordinate membership and
the complete measurable test are derived from the actual prefix producers.
The sole local native incoming-pair witness is the output already retained
by the SAME C2054/C2073 choice, not a source-measure matching assumption.
The RHS keeps the explicit positive radius, Jacobian, epsilon ratio, sphere
and reconstructed full original state. It precedes the separate attached
take-(m+1) assembly, outer clock marginal and finite induction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualPrefixPolarCoordinate

open Classical MeasureTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalPartnerSourceChart
open ActualTerminalClassStarSource ActualNonownerNativeCopyFactor ActualTerminalLocalLaws
open ActualCutTreeRegularContact ActualTreeConsumedMasks ActualOrderedNativeElimination
open ActualJointZeroAnchor ActualOrderedComplementZero ActualFinitePrefixIntegral
open ActualFinitePrefixRadialReadback ActualPrefixFreshness NativePrefixMeasurability
open FiniteOriginalRadialRemainder RetainedMarginalNativePolar
open scoped ENNReal InnerProductSpace BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

private theorem measurable_next_test
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (common : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence) (epsilon : ℝ)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (hv : ∀ a b, Measurable (vectors a b)) (hr : ∀ a, Measurable (radial a))
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) (residual : ↥active → PhasePoint d) (m : ℕ)
    (hasNext : m < (selectedExecutionOrder tree active).length)
    (theta : PrefixIndex tree active m → Angular d) (times : data.incidence.Atom → ℝ) :
    let S := {r : RootCoordinate tree // r ∉ Set.range outgoing}
    let order := selectedExecutionOrder tree active
    let next := order[m]'hasNext
    let originalAtom := fun i : ↥active => terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩
    let extracted := (order.take m).toFinset.image originalAtom
    let extractionMask := treeConsumedMask tree common ∪ Finset.univ.image
      (fun i : ↥active => (originalAtom i, true))
    let rebuild := prefixReconstruction tree active incoming outgoing different ownIncoming
      ownOutgoing atom copy d epsilon radial residual m theta
    let chart := simultaneousResidualChart tree active incoming outgoing different
      ownIncoming ownOutgoing d
    let clocks := fun time : ℝ => prefixClocks tree active atom d m theta
      (Function.update times (originalAtom next) time)
    let original := fun (sp : S → PhasePoint d) (time : ℝ) =>
      (allEdgeReader tree d fixed (rootBlockReader tree d
        (chart.symm (residual, (rebuild sp).1))), clocks time)
    let vectorProduct := ∏ i : ↥active, vectors (originalAtom i) true (residual i)
    Measurable (fun point : (S → PhasePoint d) × ℝ =>
      (rebuild point.1).2 * (vectorProduct *
        remainingAfterFiniteRadialFlux common epsilon extractionMask vectors radial
          (insert (originalAtom next) extracted) Q (original point.1 point.2))) := by
  intro S order next originalAtom extracted extractionMask rebuild chart clocks original vectorProduct
  have hRebuildInput : Measurable (fun sp : S → PhasePoint d => ((residual, theta), sp)) :=
    measurable_const.prodMk measurable_id
  have hRebuild : Measurable rebuild :=
    Measurable.comp
      (g := fun point : ((↥active → PhasePoint d) ×
          (PrefixIndex tree active m → Angular d)) × (S → PhasePoint d) =>
        prefixReconstruction tree active incoming outgoing different ownIncoming ownOutgoing
          atom copy d epsilon radial point.1.1 m point.1.2 point.2)
      (f := fun sp : S → PhasePoint d => ((residual, theta), sp))
      (measurable_prefixReconstruction tree active incoming outgoing different ownIncoming
        ownOutgoing atom copy d epsilon radial hr m) hRebuildInput
  have hClockInput : Measurable (fun time : ℝ =>
      (theta, Function.update times (originalAtom next) time)) :=
    measurable_const.prodMk (measurable_update times)
  have hClock : Measurable clocks :=
    (measurable_prefixClocks tree active atom d m).comp hClockInput
  have hInput : Measurable (fun point : (S → PhasePoint d) × ℝ =>
      ((chart.symm (residual, (rebuild point.1).1), clocks point.2) :
        RootBlocks tree d × (data.incidence.Atom → ℝ))) :=
    (chart.symm.measurable.comp
      (measurable_const.prodMk (hRebuild.fst.comp measurable_fst))).prodMk
      (hClock.comp measurable_snd)
  have hReader : Measurable (fun point : RootBlocks tree d × (data.incidence.Atom → ℝ) =>
      (allEdgeReader tree d fixed (rootBlockReader tree d point.1), point.2)) :=
    (((measurable_allEdgeReader tree d fixed).comp
      (measurable_rootBlockReader tree d)).comp measurable_fst).prodMk measurable_snd
  have hOriginal : Measurable (fun point : (S → PhasePoint d) × ℝ =>
      original point.1 point.2) :=
    Measurable.comp
      (g := fun point : RootBlocks tree d × (data.incidence.Atom → ℝ) =>
        (allEdgeReader tree d fixed (rootBlockReader tree d point.1), point.2))
      (f := fun point : (S → PhasePoint d) × ℝ =>
        (chart.symm (residual, (rebuild point.1).1), clocks point.2)) hReader hInput
  have hRemaining := measurable_remainingAfterFiniteRadialFlux common epsilon extractionMask
    vectors radial hv hr (insert (originalAtom next) extracted) Q hQ
  have hComposed := Measurable.comp
    (g := remainingAfterFiniteRadialFlux common epsilon extractionMask vectors radial
      (insert (originalAtom next) extracted) Q)
    (f := fun point : (S → PhasePoint d) × ℝ => original point.1 point.2)
    hRemaining hOriginal
  exact (hRebuild.snd.comp measurable_fst).mul
    (measurable_const.mul hComposed)

/-- One actual next polar extraction from the retained spectator marginal.
The prior weight is the COMPLETE earlier native weight and stays evaluated
on the same earlier reconstruction. All residuals, original fixed values,
original clocks, unselected factors and the SAME joint Q remain present.
No measurable-anchor/test, factorization or source-law premise is added. -/
theorem lmarginal_actualPrefix_next_polar
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (common : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (hd : 0 < d)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (epsilon : ℝ) (he : 0 < epsilon)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (hv : ∀ a b, Measurable (vectors a b)) (hr : ∀ a, Measurable (radial a))
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q)
    (residual : ↥active → PhasePoint d) (m : ℕ)
    (hasNext : m < (selectedExecutionOrder tree active).length)
    (theta : PrefixIndex tree active m → Angular d)
    (nativeIncoming : ∀ (times : data.incidence.Atom → ℝ) (roots : RootBlocks tree d),
      let next := (selectedExecutionOrder tree active)[m]'hasNext
      let native := terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d roots), times) next.val
      (terminalPresentations tree common next.val (atom next)).incomingPhasePair native.1 =
        (roots.2 (copy next).1.val, Sum.elim roots.1 roots.2 (incoming next)))
    (times : data.incidence.Atom → ℝ) :
    let S := {r : RootCoordinate tree // r ∉ Set.range outgoing}
    let order := selectedExecutionOrder tree active
    let next := order[m]'hasNext
    let selected := fun i : ↥active => (⟨incoming i,
      incoming_not_selected tree active incoming outgoing different ownIncoming ownOutgoing i⟩ : S)
    let retained := (Finset.univ : Finset S) \ (order.take m).toFinset.image selected
    let originalAtom := fun i : ↥active => terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩
    let extracted := (order.take m).toFinset.image originalAtom
    let extractionMask := treeConsumedMask tree common ∪ Finset.univ.image
      (fun i : ↥active => (originalAtom i, true))
    let rebuild := prefixReconstruction tree active incoming outgoing different ownIncoming
      ownOutgoing atom copy d epsilon radial residual m theta
    let anchorTag := spectatorRetraction tree active incoming outgoing different
      ownIncoming ownOutgoing (Sum.inr (copy next).1.val)
    let anchor := fun sp : S → PhasePoint d =>
      residualOffset tree active outgoing d (Sum.inr (copy next).1.val) residual +
        (rebuild sp).1 anchorTag
    let chart := simultaneousResidualChart tree active incoming outgoing different
      ownIncoming ownOutgoing d
    let clocks := fun time : ℝ => prefixClocks tree active atom d m theta
      (Function.update times (originalAtom next) time)
    let original := fun (sp : S → PhasePoint d) (time : ℝ) =>
      (allEdgeReader tree d fixed (rootBlockReader tree d
        (chart.symm (residual, (rebuild sp).1))), clocks time)
    let vectorProduct := ∏ i : ↥active, vectors (originalAtom i) true (residual i)
    lmarginal (fun _ : S => (volume : Measure (PhasePoint d))) retained
      (fun sp => ∫⁻ time : ℝ,
        (rebuild sp).2 * (vectorProduct *
          remainingAfterFiniteRadialFlux common epsilon extractionMask vectors radial
            extracted Q (original sp time))) (fun _ => 0) =
    lmarginal (fun _ : S => (volume : Measure (PhasePoint d))) (retained.erase (selected next))
      (fun sp => ∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ radius : Ioi (0 : ℝ),
        ENNReal.ofReal (radius.val ^ (d - 1)) *
          ∫⁻ normal : HardSphere.CollisionNormal d,
            radial (originalAtom next) (radius.val - epsilon) *
              (ENNReal.ofReal (radius.val / epsilon) * ENNReal.ofReal
                (-min (⟪(anchor sp).2 - velocity, (normal : Velocity d)⟫_ℝ) 0)) *
              ((rebuild sp).2 * (vectorProduct *
                remainingAfterFiniteRadialFlux common epsilon extractionMask vectors radial
                  (insert (originalAtom next) extracted) Q
                  (original (Function.update sp (selected next)
                    ((anchor sp).1 + time • ((anchor sp).2 - velocity) -
                      radius.val • (normal : Velocity d), velocity)) time)))
            ∂HardSphere.collisionSphereMeasure d
        ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ))) (fun _ => 0) := by
  intro S order next selected retained originalAtom extracted extractionMask rebuild anchorTag
    anchor chart clocks original vectorProduct
  let μ := fun _ : S => (volume : Measure (PhasePoint d))
  let test : (S → PhasePoint d) × ℝ → ℝ≥0∞ := fun point =>
    (rebuild point.1).2 * (vectorProduct *
      remainingAfterFiniteRadialFlux common epsilon extractionMask vectors radial
        (insert (originalAtom next) extracted) Q (original point.1 point.2))
  have hRebuildInput : Measurable (fun sp : S → PhasePoint d => ((residual, theta), sp)) :=
    measurable_const.prodMk measurable_id
  have hRebuild : Measurable rebuild :=
    Measurable.comp
      (g := fun point : ((↥active → PhasePoint d) ×
          (PrefixIndex tree active m → Angular d)) × (S → PhasePoint d) =>
        prefixReconstruction tree active incoming outgoing different ownIncoming ownOutgoing
          atom copy d epsilon radial point.1.1 m point.1.2 point.2)
      (f := fun sp : S → PhasePoint d => ((residual, theta), sp))
      (measurable_prefixReconstruction tree active incoming outgoing different ownIncoming
        ownOutgoing atom copy d epsilon radial hr m) hRebuildInput
  have hAnchor : Measurable anchor :=
    measurable_const.add ((measurable_pi_apply anchorTag).comp hRebuild.fst)
  have hTest : Measurable test :=
    measurable_next_test tree active incoming outgoing different ownIncoming ownOutgoing atom copy
      common d fixed epsilon vectors radial hv hr Q hQ residual m hasNext theta times
  have anchorUpdate (sp : S → PhasePoint d) (phase : PhasePoint d) :
      anchor (Function.update sp (selected next) phase) = anchor sp :=
    (actualPrefix_next_source_readback tree active incoming outgoing different ownIncoming
      ownOutgoing atom copy d epsilon radial residual m hasNext theta sp times).2.2.1 phase
  have selectedMember : selected next ∈ retained :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      (actualPrefix_next_coordinate_atom_fresh tree active incoming outgoing different
        ownIncoming ownOutgoing atom m hasNext).1⟩
  have factor (sp : S → PhasePoint d) (time : ℝ) :
      remainingAfterFiniteRadialFlux common epsilon extractionMask vectors radial extracted Q
          (original sp time) =
        radial (originalAtom next)
            (‖(anchor sp).1 - (sp (selected next)).1 +
              time • ((anchor sp).2 - (sp (selected next)).2)‖ - epsilon) *
          definition73IncomingFlux epsilon (time, (anchor sp, sp (selected next))) *
          remainingAfterFiniteRadialFlux common epsilon extractionMask vectors radial
            (insert (originalAtom next) extracted) Q (original sp time) :=
    actualPrefix_next_finite_radial_factor tree active incoming outgoing different
      ownIncoming ownOutgoing atom copy common d fixed epsilon extractionMask vectors radial Q
      residual m hasNext theta nativeIncoming sp times time
  calc
    _ = lmarginal μ retained
        (fun sp => ∫⁻ time : ℝ,
          radial (originalAtom next)
              (‖(anchor sp).1 - (sp (selected next)).1 +
                time • ((anchor sp).2 - (sp (selected next)).2)‖ - epsilon) *
            definition73IncomingFlux epsilon (time, (anchor sp, sp (selected next))) *
            test (sp, time)) (fun _ => 0) := by
      apply congrArg (fun f : (S → PhasePoint d) → ℝ≥0∞ =>
        lmarginal μ retained f (fun _ => 0))
      funext sp
      apply lintegral_congr
      intro time
      dsimp only [test]
      rw [factor sp time]
      ac_rfl
    _ = lmarginal μ (retained.erase (selected next))
        (fun sp => ∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ radius : Ioi (0 : ℝ),
          ENNReal.ofReal (radius.val ^ (d - 1)) *
            ∫⁻ normal : HardSphere.CollisionNormal d,
              radial (originalAtom next) (radius.val - epsilon) *
                (ENNReal.ofReal (radius.val / epsilon) * ENNReal.ofReal
                  (-min (⟪(anchor sp).2 - velocity, (normal : Velocity d)⟫_ℝ) 0)) *
                test (Function.update sp (selected next)
                  ((anchor sp).1 + time • ((anchor sp).2 - velocity) -
                    radius.val • (normal : Velocity d), velocity), time)
              ∂HardSphere.collisionSphereMeasure d
          ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ))) (fun _ => 0) :=
      lmarginal_profile_polar retained (selected next) selectedMember hd he anchor hAnchor
        anchorUpdate (radial (originalAtom next)) (hr (originalAtom next)) test hTest (fun _ => 0)
    _ = _ := by
      apply congrArg (fun f : (S → PhasePoint d) → ℝ≥0∞ =>
        lmarginal μ (retained.erase (selected next)) f (fun _ => 0))
      funext sp
      apply lintegral_congr
      intro velocity
      apply lintegral_congr
      intro time
      apply lintegral_congr
      intro radius
      apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (radius.val ^ (d - 1)) * value)
      apply lintegral_congr
      intro normal
      let phase : PhasePoint d :=
        ((anchor sp).1 + time • ((anchor sp).2 - velocity) -
          radius.val • (normal : Velocity d), velocity)
      have commute := (actualPrefix_next_source_readback tree active incoming outgoing different
        ownIncoming ownOutgoing atom copy d epsilon radial residual m hasNext theta sp times).2.1 phase
      have weight := congrArg (fun value : (S → PhasePoint d) × ℝ≥0∞ => value.2) commute
      change (rebuild (Function.update sp (selected next) phase)).2 = (rebuild sp).2 at weight
      dsimp only [test]
      rw [weight]

end

end Boltzmann.Molecule.ActualPrefixPolarCoordinate
