module

public import Boltzmann.Molecule.ActualJointNativeProfileConsumer
public import Boltzmann.Molecule.ActualOriginalNativeRadialFlux

/-!
# One actual native O angularization in the complete joint profile source

Choose C2054's actual common family and joint residual chart ONCE. Keep all
selected residual coordinates and their original vector-profile product.
For one selected terminal, split exactly its original atom clock out of
the original finite Pi. The exact arbitrary-mask original-to-native factor
identity supplies the radial profile and printed flux to C2054's pairing.
Its measurable rest is the literal C2055 finite-erase remainder on the
SAME complete original all-edge state, not a new remaining-source premise.

Every other clock, residual, fixed parameter, atom factor and component
remains present, including atom-empty components. The anchor retains its
possible earlier residual offset. No residual is set to zero, no signed
time is integrated twice, and the original radius/epsilon and sphere
factors remain explicit. This is a positive-profile equality before the
common limit, not a native singular-kernel or full P8.18 conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualJointWholeProfileConsumer

open Classical MeasureTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualCutTreeRegularContact ActualTerminalClassStarSource
open ActualTerminalPartnerSourceChart ActualTerminalAtomPartition
open ActualTerminalLocalLaws ActualTreeConsumedMasks ActualNonownerNativeCopyFactor
open ActualOrderedNativeElimination ActualJointNativeProfileConsumer
open ActualJointZeroAnchor ActualOriginalNativeRadialFlux OriginalMaskedRadialFactor
open MaskedVectorRemainder
open scoped ENNReal InnerProductSpace BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

private def selectedClockChart (M : RawIncidence) (selected : M.Atom) :
    (M.Atom → ℝ) ≃ᵐ ℝ × ({atom : M.Atom // atom ≠ selected} → ℝ) := by
  letI : Unique {atom : M.Atom // atom = selected} :=
    { default := ⟨selected, rfl⟩
      uniq := fun atom => Subtype.ext atom.property }
  exact (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : M.Atom => ℝ)
    (fun atom => atom = selected)).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.piUnique (fun _ : {atom : M.Atom // atom = selected} => ℝ))
        (MeasurableEquiv.refl ({atom : M.Atom // atom ≠ selected} → ℝ)))

private theorem selectedClockChart_apply (M : RawIncidence) (selected : M.Atom)
    (times : M.Atom → ℝ) :
    selectedClockChart M selected times = (times selected, fun atom => times atom.val) := rfl

private theorem selectedClockChart_inverse (M : RawIncidence) (selected : M.Atom)
    (time : ℝ) (others : {atom : M.Atom // atom ≠ selected} → ℝ) :
    (selectedClockChart M selected).symm (time, others) =
      Function.update (fun atom => if h : atom = selected then 0 else others ⟨atom, h⟩)
        selected time := by
  apply (selectedClockChart M selected).injective
  rw [MeasurableEquiv.apply_symm_apply, selectedClockChart_apply]
  apply Prod.ext
  · simp only [Function.update_self]
  · funext atom
    simp only [Function.update_of_ne atom.property, dite_eq_right atom.property]

private theorem measurePreserving_selectedClockChart (M : RawIncidence) (selected : M.Atom) :
    MeasurePreserving (selectedClockChart M selected)
      (Measure.pi fun _ : M.Atom => (volume : Measure ℝ))
      ((volume : Measure ℝ).prod
        (Measure.pi fun _ : {atom : M.Atom // atom ≠ selected} => (volume : Measure ℝ))) := by
  letI : Fintype {atom : M.Atom // atom = selected} :=
    Subtype.fintype (fun atom => atom = selected)
  letI : Fintype {atom : M.Atom // atom ≠ selected} :=
    Subtype.fintype (fun atom => atom ≠ selected)
  letI : Unique {atom : M.Atom // atom = selected} :=
    { default := ⟨selected, rfl⟩
      uniq := fun atom => Subtype.ext atom.property }
  letI : SigmaFinite (Measure.pi fun _ : {atom : M.Atom // atom = selected} =>
      (volume : Measure ℝ)) := Measure.pi.sigmaFinite _
  letI : SigmaFinite (Measure.pi fun _ : {atom : M.Atom // atom ≠ selected} =>
      (volume : Measure ℝ)) := Measure.pi.sigmaFinite _
  exact ((measurePreserving_piUnique
    (fun _ : {atom : M.Atom // atom = selected} => (volume : Measure ℝ))).prod
      (MeasurePreserving.id (Measure.pi fun _ : {atom : M.Atom // atom ≠ selected} =>
        (volume : Measure ℝ)))).comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : M.Atom => (volume : Measure ℝ))
      (fun atom => atom = selected))

private theorem lintegral_spectator_clocks_split
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (parts : Finset (TerminalComponent tree))
    (outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (d : ℕ) (selected : data.incidence.Atom)
    {F : ({root : RootCoordinate tree // root ∉ Set.range outgoing} → PhasePoint d) ×
      (data.incidence.Atom → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ spectators, (∫⁻ times, F (spectators, times)
      ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ)))
      ∂Measure.pi (fun _ : {root : RootCoordinate tree // root ∉ Set.range outgoing} =>
        (volume : Measure (PhasePoint d)))) =
      ∫⁻ others : {atom : data.incidence.Atom // atom ≠ selected} → ℝ,
        (∫⁻ spectators, (∫⁻ time : ℝ,
          F (spectators, Function.update
            (fun atom => if h : atom = selected then 0 else others ⟨atom, h⟩) selected time))
          ∂Measure.pi (fun _ : {root : RootCoordinate tree // root ∉ Set.range outgoing} =>
            (volume : Measure (PhasePoint d))))
        ∂Measure.pi (fun _ : {atom : data.incidence.Atom // atom ≠ selected} =>
          (volume : Measure ℝ)) := by
  let S := {root : RootCoordinate tree // root ∉ Set.range outgoing}
  let spectatorMeasure := Measure.pi fun _ : S => (volume : Measure (PhasePoint d))
  let chart := selectedClockChart data.incidence selected
  let clockRest := Measure.pi fun _ : {atom : data.incidence.Atom // atom ≠ selected} =>
    (volume : Measure ℝ)
  letI : SigmaFinite clockRest := Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite spectatorMeasure := Measure.pi.sigmaFinite _
  have inverse := MeasurePreserving.symm chart
    (measurePreserving_selectedClockChart data.incidence selected)
  have htotal : Measurable (fun point :
      ((S → PhasePoint d) × ({atom : data.incidence.Atom // atom ≠ selected} → ℝ)) × ℝ =>
      F (point.1.1, chart.symm (point.2, point.1.2))) :=
    hF.comp (measurable_fst.fst.prodMk
      (chart.symm.measurable.comp (measurable_snd.prodMk measurable_fst.snd)))
  calc
    _ = ∫⁻ spectators, (∫⁻ others, (∫⁻ time : ℝ,
          F (spectators, chart.symm (time, others)))
        ∂clockRest) ∂spectatorMeasure := by
      apply lintegral_congr
      intro spectators
      have hrow : Measurable (fun times : data.incidence.Atom → ℝ => F (spectators, times)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      calc
        _ = ∫⁻ pair, F (spectators, chart.symm pair)
            ∂((volume : Measure ℝ).prod clockRest) := (inverse.lintegral_comp hrow).symm
        _ = _ := lintegral_prod_symm _ (hrow.comp chart.symm.measurable).aemeasurable
    _ = ∫⁻ others, (∫⁻ spectators, (∫⁻ time : ℝ,
        F (spectators, chart.symm (time, others))) ∂spectatorMeasure) ∂clockRest :=
      lintegral_lintegral_swap htotal.lintegral_prod_right'.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro others
      apply lintegral_congr
      intro spectators
      apply lintegral_congr
      intro time
      rw [selectedClockChart_inverse]

private theorem weighted_original_native_factor
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (common : data.incidence.Definition73AtomBranchPresentationFamily)
    (roots : RootBlocks tree d)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (times : data.incidence.Atom → ℝ) (epsilon : ℝ)
    (mask : Finset (data.incidence.Atom × Bool))
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom)
    (weight : ℝ≥0∞) :
    let originalAtom := terminalAtomSigmaEquiv tree ⟨terminal, atom⟩
    let original := (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
    let native := terminalState tree d fixed
      (starReader tree d (rootBlockReader tree d roots), times) terminal
    weight * maskedRemainderDensity common epsilon mask vectors radial Q original =
      radial originalAtom
          (definition73AllEdgeLiteralPrintedResidual
            (terminalPresentations tree common terminal) epsilon native atom).2 *
        definition73IncomingFlux epsilon (native.2 atom,
          (terminalPresentations tree common terminal atom).incomingPhasePair native.1) *
        (weight * remainingAfterRadialFlux common epsilon mask vectors radial
          originalAtom Q original) := by
  intro originalAtom original native
  have factor : maskedRemainderDensity common epsilon mask vectors radial Q original =
      radial originalAtom
          (definition73AllEdgeLiteralPrintedResidual
            (terminalPresentations tree common terminal) epsilon native atom).2 *
        definition73IncomingFlux epsilon (native.2 atom,
          (terminalPresentations tree common terminal atom).incomingPhasePair native.1) *
        remainingAfterRadialFlux common epsilon mask vectors radial originalAtom Q original :=
    maskedRemainderDensity_eq_native_radial_flux_mul_remaining tree d common roots fixed
      times epsilon mask vectors radial Q terminal atom
  exact (congrArg (fun value : ℝ≥0∞ => weight * value) factor).trans (by ac_rfl)

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))

local notation "I" => {terminal : TerminalComponent tree // terminal ∈ parts}

/-- The complete original ROOT/all-clock masked profile source, with one
actual selected native O radial/flux factor angularized. The SAME complete
residual tuple and vector-profile product remain integrated, and every
remaining original factor is the explicit finite-erase remainder. -/
theorem exists_actual_joint_whole_profile_pairing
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
      ∀ (i : ↥active) (d : ℕ) (_hd : 0 < d)
        (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (epsilon : ℝ) (_he : 0 < epsilon)
        (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
        (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
        (_hv : ∀ a b, Measurable (vectors a b)) (_hr : ∀ a, Measurable (radial a))
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
        (_hQ : Measurable Q),
      let keep : ↥active → I := fun j => ⟨j.val, inside j.property⟩
      let originalAtom := fun j : ↥active => terminalAtomSigmaEquiv tree ⟨j.val, atom (keep j)⟩
      let extractionMask := treeConsumedMask tree common ∪ Finset.univ.image
        (fun j : ↥active => (originalAtom j, true))
      let selected : {r : RootCoordinate tree // r ∉ Set.range outgoing} :=
        ⟨incoming i, incoming_not_selected tree active incoming outgoing different
          ownIncoming ownOutgoing i⟩
      let anchor := spectatorRetraction tree active incoming outgoing different
        ownIncoming ownOutgoing (Sum.inr (copy (keep i)).1.val)
      let unequal := copied_anchor_ne_incoming tree active incoming outgoing different
        ownIncoming ownOutgoing i.val (copy (keep i)) i (le_refl _)
      let chart := simultaneousResidualChart tree active incoming outgoing different
        ownIncoming ownOutgoing d
      (∫⁻ roots, (∫⁻ times : data.incidence.Atom → ℝ,
        maskedRemainderDensity common epsilon (treeConsumedMask tree common) vectors radial Q
          (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
        ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ)))
        ∂rootBlockMeasure tree d) =
        ∫⁻ residual : ↥active → PhasePoint d,
          (∫⁻ otherTimes : {a : data.incidence.Atom // a ≠ originalAtom i} → ℝ,
            (∫⁻ rest : {r : {r : RootCoordinate tree // r ∉ Set.range outgoing} // r ≠ selected} →
                PhasePoint d,
              (∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ radius : Ioi (0 : ℝ),
                ENNReal.ofReal (radius.val ^ (d - 1)) *
                  ∫⁻ omega : HardSphere.CollisionNormal d,
                    let offset := residualOffset tree active outgoing d
                      (Sum.inr (copy (keep i)).1.val) residual
                    let anchorPhase := offset + rest ⟨anchor, unequal⟩
                    let spectators := Function.update
                      (fun r => if h : r = selected then 0 else rest ⟨r, h⟩) selected
                      (anchorPhase.1 + time • (anchorPhase.2 - velocity) -
                        radius.val • (omega : Velocity d), velocity)
                    let times := Function.update
                      (fun a => if h : a = originalAtom i then 0 else otherTimes ⟨a, h⟩)
                      (originalAtom i) time
                    radial (originalAtom i) (radius.val - epsilon) *
                      (ENNReal.ofReal (radius.val / epsilon) *
                        ENNReal.ofReal (-min
                          (⟪anchorPhase.2 - velocity, (omega : Velocity d)⟫_ℝ) 0)) *
                      ((∏ j : ↥active, vectors (originalAtom j) true (residual j)) *
                        remainingAfterRadialFlux common epsilon extractionMask vectors radial
                          (originalAtom i) Q
                          (allEdgeReader tree d fixed
                            (rootBlockReader tree d (chart.symm (residual, spectators))), times))
                    ∂HardSphere.collisionSphereMeasure d
                ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)))
              ∂Measure.pi (fun _ :
                {r : {r : RootCoordinate tree // r ∉ Set.range outgoing} // r ≠ selected} =>
                  (volume : Measure (PhasePoint d))))
            ∂Measure.pi (fun _ : {a : data.incidence.Atom // a ≠ originalAtom i} =>
              (volume : Measure ℝ)))
          ∂Measure.pi (fun _ : ↥active => (volume : Measure (PhasePoint d))) := by
  obtain ⟨atom, common, active, inside, incoming, outgoing, different, ownIncoming,
    ownOutgoing, kind, activeIff, outside, nativeIncoming, sourceLaw, nativePairing⟩ :=
    exists_actual_joint_native_profile_pairing tree parts original shape copy
  refine ⟨atom, common, active, inside, incoming, outgoing, different, ownIncoming,
    ownOutgoing, kind, activeIff, outside, nativeIncoming, ?_⟩
  intro i d hd fixed epsilon he vectors radial hv hr Q hQ keep originalAtom extractionMask
    selected anchor unequal chart
  let S := {r : RootCoordinate tree // r ∉ Set.range outgoing}
  have originalMeasurable : Measurable
      (fun point : RootBlocks tree d × (data.incidence.Atom → ℝ) =>
        (allEdgeReader tree d fixed (rootBlockReader tree d point.1), point.2)) :=
    ((((measurable_allEdgeReader tree d fixed).comp
      (measurable_rootBlockReader tree d)).comp measurable_fst).prodMk measurable_snd)
  have hRemaining := measurable_remainingAfterRadialFlux common epsilon extractionMask
    vectors radial hv hr (originalAtom i) Q hQ
  have hDensity := measurable_maskedRemainderDensity common epsilon extractionMask
    vectors radial hv hr Q hQ
  refine (sourceLaw d fixed epsilon vectors radial hv hr Q hQ).trans ?_
  apply lintegral_congr
  intro residual
  let weight := ∏ j : ↥active, vectors (originalAtom j) true (residual j)
  let F : (S → PhasePoint d) × (data.incidence.Atom → ℝ) → ℝ≥0∞ := fun point =>
    weight * maskedRemainderDensity common epsilon extractionMask vectors radial Q
      (allEdgeReader tree d fixed (rootBlockReader tree d (chart.symm (residual, point.1))), point.2)
  have hResidualPair : Measurable
      (fun point : (S → PhasePoint d) × (data.incidence.Atom → ℝ) =>
        ((residual, point.1) : (↥active → PhasePoint d) × (S → PhasePoint d))) :=
    (measurable_const : Measurable
      (fun _ : (S → PhasePoint d) × (data.incidence.Atom → ℝ) => residual)).prodMk
      (measurable_fst : Measurable
        (fun point : (S → PhasePoint d) × (data.incidence.Atom → ℝ) => point.1))
  have hInput : Measurable
      (fun point : (S → PhasePoint d) × (data.incidence.Atom → ℝ) =>
        ((chart.symm (residual, point.1), point.2) :
          RootBlocks tree d × (data.incidence.Atom → ℝ))) :=
    (chart.symm.measurable.comp hResidualPair).prodMk
      (measurable_snd : Measurable
        (fun point : (S → PhasePoint d) × (data.incidence.Atom → ℝ) => point.2))
  have hOriginal := originalMeasurable.comp hInput
  have hF : Measurable F :=
    (measurable_const : Measurable
      (fun _ : (S → PhasePoint d) × (data.incidence.Atom → ℝ) => weight)).mul
      (hDensity.comp hOriginal)
  change (∫⁻ spectators : S → PhasePoint d, (∫⁻ times : data.incidence.Atom → ℝ,
      F (spectators, times)
      ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ)))
      ∂Measure.pi (fun _ : S => (volume : Measure (PhasePoint d)))) = _
  refine (lintegral_spectator_clocks_split
    tree active outgoing d (originalAtom i) hF).trans ?_
  apply lintegral_congr
  intro otherTimes
  let baseTimes : data.incidence.Atom → ℝ := fun a =>
    if h : a = originalAtom i then 0 else otherTimes ⟨a, h⟩
  let restQ : RootBlocks tree d × (data.incidence.Atom → ℝ) → ℝ≥0∞ := fun point =>
    weight * remainingAfterRadialFlux common epsilon extractionMask vectors radial
      (originalAtom i) Q (allEdgeReader tree d fixed (rootBlockReader tree d point.1), point.2)
  have hRestQ : Measurable restQ := measurable_const.mul (hRemaining.comp originalMeasurable)
  have pairing := nativePairing i d hd fixed baseTimes epsilon he residual
    (radial (originalAtom i)) (hr (originalAtom i)) restQ hRestQ
  calc
    _ = ∫⁻ spectators : S → PhasePoint d, (∫⁻ time : ℝ,
        let roots := chart.symm (residual, spectators)
        let times := Function.update baseTimes (originalAtom i) time
        let native := terminalState tree d fixed
          (starReader tree d (rootBlockReader tree d roots), times) i.val
        radial (originalAtom i)
            (definition73AllEdgeLiteralPrintedResidual
              (terminalPresentations tree common i.val) epsilon native (atom (keep i))).2 *
          definition73IncomingFlux epsilon (native.2 (atom (keep i)),
            (terminalPresentations tree common i.val (atom (keep i))).incomingPhasePair native.1) *
          restQ (roots, times))
        ∂Measure.pi (fun _ : S => (volume : Measure (PhasePoint d))) := by
      apply lintegral_congr
      intro spectators
      apply lintegral_congr
      intro time
      exact weighted_original_native_factor tree d common
        (chart.symm (residual, spectators)) fixed
        (Function.update baseTimes (originalAtom i) time) epsilon extractionMask vectors radial Q
        i.val (atom (keep i)) weight
    _ = _ := pairing

end

end Boltzmann.Molecule.ActualJointWholeProfileConsumer
