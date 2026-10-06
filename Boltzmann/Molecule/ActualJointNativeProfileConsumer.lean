module

public import Boltzmann.Molecule.ActualSimultaneousNativeZero
public import Boltzmann.Molecule.ActualJointZeroAnchor
public import Boltzmann.Molecule.ActualSpectatorProfilePairing

/-!
# Native radial pairing on the SAME complete actual joint residual source

The actual common-family constructor supplies every presentation and the
precise unconsumed carrier before any analytical parameter. Its SAME root
tags supply the native incoming pair at EVERY residual tuple, not merely
on a vector-zero slice. A copied anchor that is an earlier outgoing root
has that earlier residual as a fixed offset of its incoming spectator.
Owner order proves that this anchor spectator is not the current partner.

The direct spectator-Pi polar formula now applies to the native literal
scalar residual and printed incoming flux. The SAME original ROOT/clock
test receives the complete inverse chart. All residuals are still outer
parameters, so its exact positive-scale pairing can be integrated before
the existing ONE whole-tree common limit. The original selected signed
clock is updated once; every other clock and original fixed phase stays.

This is a necessary actual-source application, not a singular-measure
identity or complete P8.18. No source/pair/anchor independence premise is
introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualJointNativeProfileConsumer

open Classical MeasureTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualCutTreeRegularContact ActualTerminalClassStarSource
open ActualTerminalPartnerSourceChart ActualTerminalAtomPartition
open ActualTreeConsumedMasks ActualNonownerNativeCopyFactor
open ActualOrderedNativeElimination ActualSimultaneousNativeZero
open ActualJointZeroAnchor ActualSpectatorProfilePairing
open ActualTerminalCoordinateChart
open ActualTerminalLocalLaws ActualGroupedRootPrefix
open MaskedVectorRemainder
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal InnerProductSpace BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))

local notation "I" => {terminal : TerminalComponent tree // terminal ∈ parts}

/-- Genuine actual native pairing for every complementary residual value.
All geometric witnesses and the mask carrier are produced internally;
the only analytical inputs are positivity and measurability. -/
theorem exists_actual_joint_native_profile_pairing
    (original : data.incidence.Definition73AtomBranchPresentationFamily)
    (shape : ∀ i : I,
      (terminalData tree i.val).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : (i : I) → NonOwnerBondAt tree i.val) :
    ∃ (atom : (i : I) → (terminalData tree i.val).incidence.Atom)
      (common : data.incidence.Definition73AtomBranchPresentationFamily)
      (active : Finset (TerminalComponent tree)) (inside : active ⊆ parts)
      (incoming outgoing : ↥active → RootCoordinate tree)
      (different : ∀ i : ↥active, incoming i ≠ outgoing i)
      (ownIncoming : ∀ i : ↥active, rootCoordinateOwner tree (incoming i) = i.val)
      (ownOutgoing : ∀ i : ↥active, rootCoordinateOwner tree (outgoing i) = i.val),
      (∀ i : I, (terminalData tree i.val).incidence.atomKind (atom i) = .O) ∧
      (∀ i : I, i.val ∈ active ↔
        (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true) ∉ treeConsumedMask tree common) ∧
      (∀ originalAtom : data.incidence.Atom,
        ((terminalAtomSigmaEquiv tree).symm originalAtom).1 ∉ parts →
          common originalAtom = original originalAtom) ∧
      (∀ (i : ↥active) (d : ℕ)
        (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (times : data.incidence.Atom → ℝ) (roots : RootBlocks tree d),
        let keep : I := ⟨i.val, inside i.property⟩
        let native := terminalState tree d fixed
          (starReader tree d (rootBlockReader tree d roots), times) i.val
        (terminalPresentations tree common i.val (atom keep)).incomingPhasePair native.1 =
          (roots.2 (copy keep).1.val, Sum.elim roots.1 roots.2 (incoming i))) ∧
      (∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (epsilon : ℝ)
        (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
        (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
        (_hv : ∀ a b, Measurable (vectors a b)) (_hr : ∀ a, Measurable (radial a))
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
        (_hQ : Measurable Q),
        let originalAtom := fun i : ↥active =>
          terminalAtomSigmaEquiv tree ⟨i.val, atom ⟨i.val, inside i.property⟩⟩
        let mask := treeConsumedMask tree common
        let extractionMask := mask ∪ Finset.univ.image
          (fun i : ↥active => (originalAtom i, true))
        (∫⁻ roots,
          (∫⁻ times : data.incidence.Atom → ℝ,
            maskedRemainderDensity common epsilon mask vectors radial Q
              (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
            ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ)))
          ∂rootBlockMeasure tree d) =
          ∫⁻ residual : ↥active → PhasePoint d,
            (∫⁻ spectators,
              (∫⁻ times : data.incidence.Atom → ℝ,
                (let roots := (simultaneousResidualChart tree active incoming outgoing
                    different ownIncoming ownOutgoing d).symm (residual, spectators)
                 (∏ i : ↥active, vectors (originalAtom i) true (residual i)) *
                  maskedRemainderDensity common epsilon extractionMask vectors radial Q
                    (allEdgeReader tree d fixed (rootBlockReader tree d roots), times))
                ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ)))
              ∂Measure.pi (fun _ : {other : RootCoordinate tree // other ∉ Set.range outgoing} =>
                (volume : Measure (PhasePoint d))))
            ∂Measure.pi (fun _ : ↥active => (volume : Measure (PhasePoint d)))) ∧
      ∀ (i : ↥active) (d : ℕ) (_hd : 0 < d)
        (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (times : data.incidence.Atom → ℝ) (epsilon : ℝ) (_he : 0 < epsilon)
        (residual : ↥active → PhasePoint d)
        (profile : ℝ → ℝ≥0∞) (_hprofile : Measurable profile)
        (Q : RootBlocks tree d × (data.incidence.Atom → ℝ) → ℝ≥0∞) (_hQ : Measurable Q),
      let keep : I := ⟨i.val, inside i.property⟩
      let selected : {r : RootCoordinate tree // r ∉ Set.range outgoing} :=
        ⟨incoming i, incoming_not_selected tree active incoming outgoing different
          ownIncoming ownOutgoing i⟩
      let anchor := spectatorRetraction tree active incoming outgoing different
        ownIncoming ownOutgoing (Sum.inr (copy keep).1.val)
      let unequal := copied_anchor_ne_incoming tree active incoming outgoing different
        ownIncoming ownOutgoing i.val (copy keep) i (le_refl _)
      let offset := residualOffset tree active outgoing d (Sum.inr (copy keep).1.val) residual
      let chart := simultaneousResidualChart tree active incoming outgoing different
        ownIncoming ownOutgoing d
      let originalAtom := terminalAtomSigmaEquiv tree ⟨i.val, atom keep⟩
      let state := fun spectators time => terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d (chart.symm (residual, spectators))),
          Function.update times originalAtom time) i.val
      (∫⁻ spectators, (∫⁻ time : ℝ,
        profile (definition73AllEdgeLiteralPrintedResidual
          (terminalPresentations tree common i.val) epsilon (state spectators time) (atom keep)).2 *
          definition73IncomingFlux epsilon ((state spectators time).2 (atom keep),
            (terminalPresentations tree common i.val (atom keep)).incomingPhasePair
              (state spectators time).1) *
          Q (chart.symm (residual, spectators), Function.update times originalAtom time))
        ∂Measure.pi (fun _ : {r : RootCoordinate tree // r ∉ Set.range outgoing} =>
          (volume : Measure (PhasePoint d)))) =
        ∫⁻ rest : {r : {r : RootCoordinate tree // r ∉ Set.range outgoing} // r ≠ selected} →
            PhasePoint d,
          (∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ radius : Ioi (0 : ℝ),
            ENNReal.ofReal (radius.val ^ (d - 1)) *
              ∫⁻ omega : HardSphere.CollisionNormal d,
                let anchorPhase := offset + rest ⟨anchor, unequal⟩
                profile (radius.val - epsilon) *
                  (ENNReal.ofReal (radius.val / epsilon) *
                    ENNReal.ofReal (-min
                      (⟪anchorPhase.2 - velocity, (omega : Velocity d)⟫_ℝ) 0)) *
                  Q (chart.symm (residual,
                    Function.update
                      (fun r => if h : r = selected then 0 else rest ⟨r, h⟩) selected
                      ((anchorPhase.1 + time • (anchorPhase.2 - velocity) -
                          radius.val • (omega : Velocity d)), velocity)),
                    Function.update times originalAtom time)
                ∂HardSphere.collisionSphereMeasure d
            ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)))
          ∂Measure.pi (fun _ :
            {r : {r : RootCoordinate tree // r ∉ Set.range outgoing} // r ≠ selected} =>
              (volume : Measure (PhasePoint d))) := by
  obtain ⟨atom, p, side, common, active, consumed, inside,
      incoming, outgoing, different, ownIncoming, ownOutgoing,
      geometry, _consumedSubset, _disjoint, _cover, activeIff, _consumedIff,
      outside, _rows, nativeIncoming, profileLaw, _nativeZero, _nativeFold⟩ :=
    exists_actual_simultaneous_native_zero tree parts original shape copy
  refine ⟨atom, common, active, inside, incoming, outgoing, different,
    ownIncoming, ownOutgoing, (fun i => (geometry i).1), activeIff, outside, ?_, profileLaw, ?_⟩
  · intro i d fixed times roots
    dsimp only
    rw [incomingPhasePair_eq_of_direct (geometry ⟨i.val, inside i.property⟩).2.1]
    exact nativeIncoming i d fixed times roots
  intro i d hd fixed times epsilon he residual profile hprofile Q hQ
  dsimp only
  let keep : I := ⟨i.val, inside i.property⟩
  let S := {r : RootCoordinate tree // r ∉ Set.range outgoing}
  let selected : S := ⟨incoming i,
    incoming_not_selected tree active incoming outgoing different ownIncoming ownOutgoing i⟩
  let anchor : S := spectatorRetraction tree active incoming outgoing different
    ownIncoming ownOutgoing (Sum.inr (copy keep).1.val)
  have unequal : anchor ≠ selected := copied_anchor_ne_incoming tree active incoming outgoing
    different ownIncoming ownOutgoing i.val (copy keep) i (le_refl _)
  let offset : PhasePoint d := residualOffset tree active outgoing d
    (Sum.inr (copy keep).1.val) residual
  let chart := simultaneousResidualChart tree active incoming outgoing different
    ownIncoming ownOutgoing d
  let originalAtom := terminalAtomSigmaEquiv tree ⟨i.val, atom keep⟩
  let state := fun (spectators : S → PhasePoint d) (time : ℝ) =>
    terminalState tree d fixed
      (starReader tree d (rootBlockReader tree d (chart.symm (residual, spectators))),
        Function.update times originalAtom time) i.val
  let jointTest : (S → PhasePoint d) × ℝ → ℝ≥0∞ := fun point =>
    Q (chart.symm (residual, point.1), Function.update times originalAtom point.2)
  have hJointTest : Measurable jointTest := hQ.comp
    ((chart.symm.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
      (measurable_update'.comp (measurable_const.prodMk measurable_snd)))
  have pairRead (spectators : S → PhasePoint d) (time : ℝ) :
      (terminalPresentations tree common i.val (atom keep)).incomingPhasePair
          (state spectators time).1 =
        (offset + spectators anchor, spectators selected) := by
    rw [incomingPhasePair_eq_of_direct (geometry keep).2.1,
      nativeIncoming i d fixed (Function.update times originalAtom time)
        (chart.symm (residual, spectators))]
    apply Prod.ext
    · exact copied_anchor_residual_readback tree active incoming outgoing different
        ownIncoming ownOutgoing i.val (copy keep) d residual spectators
    · exact (simultaneousResidualChart_inverse_readback tree active incoming outgoing
        different ownIncoming ownOutgoing d residual spectators).2 selected
  have clockRead (spectators : S → PhasePoint d) (time : ℝ) :
      (state spectators time).2 (atom keep) = time := by
    change (terminalMeasurableEquiv tree d
      (starReader tree d (rootBlockReader tree d (chart.symm (residual, spectators))),
        Function.update times originalAtom time) i.val).2 (atom keep) = time
    rw [clock_readback]
    exact Function.update_self originalAtom time times
  calc
    _ = ∫⁻ spectators : S → PhasePoint d, (∫⁻ time : ℝ,
        profile (‖(offset + spectators anchor).1 - (spectators selected).1 +
          time • ((offset + spectators anchor).2 - (spectators selected).2)‖ - epsilon) *
          definition73IncomingFlux epsilon
            (time, (offset + spectators anchor, spectators selected)) *
          jointTest (spectators, time))
        ∂Measure.pi (fun _ : S => (volume : Measure (PhasePoint d))) := by
      apply lintegral_congr
      intro spectators
      apply lintegral_congr
      intro time
      change profile (definition73AllEdgeLiteralPrintedResidual
          (terminalPresentations tree common i.val) epsilon (state spectators time)
          (atom keep)).2 *
        definition73IncomingFlux epsilon ((state spectators time).2 (atom keep),
          (terminalPresentations tree common i.val (atom keep)).incomingPhasePair
            (state spectators time).1) * jointTest (spectators, time) = _
      simp only [definition73AllEdgeLiteralPrintedResidual, pairRead, clockRead]
    _ = _ := lintegral_spectator_profile_polar tree active outgoing selected anchor unequal
      offset hd he profile hprofile hJointTest

end

end Boltzmann.Molecule.ActualJointNativeProfileConsumer
