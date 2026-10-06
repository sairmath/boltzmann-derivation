module

public import Boltzmann.Estimates.ActualFortyFourTwoTopStrongCloseGain
public import Boltzmann.Estimates.ActualSerialTwoTopStrongCloseGain
public import Boltzmann.Estimates.ActualFortyFourOrdinaryMixedStrongCloseGain
public import Boltzmann.Estimates.ActualFortyFourAllBottomStrongCloseGain
public import Boltzmann.Estimates.ActualFortyFourIncomingMixedStrongCloseGain
public import Boltzmann.Estimates.ActualFortyFourIncomingOStrongCloseGain
public import Boltzmann.Estimates.ActualFortyFourOSerialIncomingStrongCloseGain
public import Boltzmann.Molecule.Cutting.Good

/-!
# All selected-end orientations of a weak-good `{44}`, without regularity

Locked arXiv:2408.07818v3, Definition 9.4(3d) (printed p. 83), Definition
8.11 (printed p. 71) and Proposition 9.3(3) (printed pp. 78--79/83).

Definition 9.4(3d) asks that the `{44}` molecule becomes a `{33A}` molecule
after turning its two selected free ends into fixed ends. It does not ask
that the resulting molecule be regular (Definition 8.2): at an O-atom the new
fixed end may be serial with the bond. This dispatcher proves the strong-close
gain for every orientation allowed by the `{33A}` condition, regular or not.

The selected original ends occupy slot 0 at `F` and slot 1 at `G`, on either
original side; the original bond is `F.bottom(parentSlot) = G.top(childSlot)`.
The `{33A}` condition enters only through its LOCAL reading
`LocalThirtyThreeA`: cutting `F` as free leaves `G` a `{2}` molecule, or
cutting `G` leaves `F` one. Since the bond port of the survivor (and, at an
O-survivor, its serial bottom partner) becomes fixed, this says

* cutting `F`: a C-atom `G` has its selected end on top, and an O-atom `G`
  does not have its selected end serial with the bond;
* cutting `G`: a C-atom `F` has its selected end on the bottom, and an O-atom
  `F` does not have its selected end serial with the bond.

(`localThirtyThreeA_of_isThirtyThreeAAfterFixing` derives it from the raw
Definition 9.4 reading `IsThirtyThreeAAfterFixing`.) Every orientation is then
covered by an existing estimate, except the two irregular ones, which have
their own: two-top with `F` an O-atom serial with the bond
(`ActualFortyFourOSerialStrongCloseGain`), and first end on top, second on
the bottom with `F` an O-atom serial with the bond and `G` an O-atom
(`ActualFortyFourOSerialIncomingStrongCloseGain`).

All boxes have their OWN original edge centers; reversing the order of the
selected pair uses its other endpoint's box. Simultaneously swapping both
serial branches changes only auxiliary presentations; joint choice
independence restores the SAME signed Q, source, clocks and normalization.
Raw source L1 and the full coefficient are derived. No regularity, far/time-gap
case, source law, supplied source L1 or physical Delta identification is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RegularityFreeFortyFourStrongCloseDispatch

open Classical MeasureTheory
open StrongClosePhasePairVolume
open scoped ENNReal

noncomputable section

private def swapPresentation {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    M.Definition73AtomBranchPresentation atom where
  bottomFirst := presentation.bottomSecond
  bottomSecond := presentation.bottomFirst
  topFirst := presentation.topSecond
  topSecond := presentation.topFirst
  bottomFirst_mem := presentation.bottomSecond_mem
  bottomSecond_mem := presentation.bottomFirst_mem
  topFirst_mem := presentation.topSecond_mem
  topSecond_mem := presentation.topFirst_mem
  bottomFirst_ne_second := Ne.symm presentation.bottomFirst_ne_second
  topFirst_ne_second := Ne.symm presentation.topFirst_ne_second
  first_serial := presentation.second_serial
  second_serial := presentation.first_serial
  bottom_exhaustive port member := (presentation.bottom_exhaustive port member).symm
  top_exhaustive port member := (presentation.top_exhaustive port member).symm

/-- **The local `{33A}` reading** of Definition 9.4(3d) for the selected
slots: cutting `F` leaves `G` a `{2}` molecule (first disjunct) or cutting
`G` leaves `F` one (second disjunct). -/
def LocalThirtyThreeA (kindF kindG : AtomKind) (firstSide secondSide : Side)
    (parentSlot childSlot : Fin 2) : Prop :=
  ((kindG = .C → secondSide = .top) ∧ (kindG = .O → ¬ (secondSide = .bottom ∧ childSlot = 1))) ∨
    ((kindF = .C → firstSide = .bottom) ∧ (kindF = .O → ¬ (firstSide = .top ∧ parentSlot = 0)))

/-- **Every orientation allowed by the local `{33A}` reading satisfies the
SAME strong-close joint bound, without regularity.** Both original endpoint
centers remain independent. -/
theorem integrable_and_abs_original_jointIntegral_le_upsilon
    {d : ℕ} (hd : 2 ≤ d) (data : MoleculeData) (wellFormed : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (seven : data.incidence.edgeCount = 7)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (firstSide secondSide : Side) (parentSlot childSlot : Fin 2)
    (bond : data.incidence.Edge) (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot parentSlot = bond)
    (secondBond : (presentations G).topEdgeAtSlot childSlot = bond)
    (firstFree : data.incidence.edgeForm
      (if firstSide = .bottom then (presentations F).bottomEdgeAtSlot 0
        else (presentations F).topEdgeAtSlot 0) = .nonemptyEnd .free)
    (secondFree : data.incidence.edgeForm
      (if secondSide = .bottom then (presentations G).bottomEdgeAtSlot 1
        else (presentations G).topEdgeAtSlot 1) = .nonemptyEnd .free)
    (local33A : LocalThirtyThreeA (data.incidence.atomKind F) (data.incidence.atomKind G)
      firstSide secondSide parentSlot childSlot)
    (schedule : data.incidence.Definition73AtomLinearization)
    {epsilon L : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1) (hL : 0 < L)
    (tau : PositiveLayerWidth) (centers : data.incidence.Edge → Position d)
    (Cstar upsilon B : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / (4 * (d : ℝ)))
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ L ^ Cstar ∧
        ‖(state.1 edge).2‖ ≤ L ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (close : ∀ state, Q state ≠ 0 →
      let first := if firstSide = .bottom then (presentations F).bottomEdgeAtSlot 0
        else (presentations F).topEdgeAtSlot 0
      let second := if secondSide = .bottom then (presentations G).bottomEdgeAtSlot 1
        else (presentations G).topEdgeAtSlot 1
      ‖(state.1 second).1 - (state.1 first).1‖ ≤ epsilon ^ (1 - upsilon) ∧
      ‖(state.1 second).2 - (state.1 first).2‖ ≤ epsilon ^ (1 - upsilon)) :
    let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    Integrable Q source ∧
      |factor * ∫ state, Q state ∂source| ≤
        (2 * B * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (Estimates.euclideanBallVolumeConstant d).toReal ^ 5) *
        L ^ ((3 * (d : ℝ) + 1) * Cstar) * epsilon ^ upsilon := by
  let firstEnd := if firstSide = .bottom then (presentations F).bottomEdgeAtSlot 0
    else (presentations F).topEdgeAtSlot 0
  let secondEnd := if secondSide = .bottom then (presentations G).bottomEdgeAtSlot 1
    else (presentations G).topEdgeAtSlot 1
  have parentOneOfBottom (side : firstSide = .bottom) : parentSlot = 1 := by
    subst firstSide
    fin_cases parentSlot
    · have form : data.incidence.edgeForm ((presentations F).bottomEdgeAtSlot 0) = .bond := by
        exact (congrArg data.incidence.edgeForm firstBond).trans bondForm
      exact False.elim (EdgeForm.noConfusion (firstFree.symm.trans form))
    · rfl
  have childZeroOfTop (side : secondSide = .top) : childSlot = 0 := by
    subst secondSide
    fin_cases childSlot
    · rfl
    · have form : data.incidence.edgeForm ((presentations G).topEdgeAtSlot 1) = .bond := by
        exact (congrArg data.incidence.edgeForm secondBond).trans bondForm
      exact False.elim (EdgeForm.noConfusion (secondFree.symm.trans form))
  have speedSupport : ∀ state, Q state ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
    intro state nonzero
    exact ⟨fun edge => ((support state nonzero).1 edge).2, (support state nonzero).2⟩
  have topSupport : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2‖ ≤ L ^ Cstar ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 1)).2‖ ≤ L ^ Cstar := by
    intro state nonzero
    exact ⟨(support state nonzero).2,
      ((support state nonzero).1 _).2, ((support state nonzero).1 _).2⟩
  have pairForward : ∀ state, Q state ≠ 0 →
      (state.1 firstEnd, state.1 secondEnd) ∈
        pairRegion d (centers firstEnd) (L ^ Cstar) (epsilon ^ (1 - upsilon)) := by
    intro state nonzero
    exact ⟨((support state nonzero).1 firstEnd).1,
      ((support state nonzero).1 firstEnd).2, close state nonzero⟩
  have pairBackward : ∀ state, Q state ≠ 0 →
      (state.1 secondEnd, state.1 firstEnd) ∈
        pairRegion d (centers secondEnd) (L ^ Cstar) (epsilon ^ (1 - upsilon)) := by
    intro state nonzero
    refine ⟨((support state nonzero).1 secondEnd).1,
      ((support state nonzero).1 secondEnd).2, ?_, ?_⟩
    · rw [norm_sub_rev (state.1 firstEnd).1 (state.1 secondEnd).1]
      exact (close state nonzero).1
    · rw [norm_sub_rev (state.1 firstEnd).2 (state.1 secondEnd).2]
      exact (close state nonzero).2
  cases firstSide with
  | bottom =>
      have parentOne := parentOneOfBottom rfl
      subst parentSlot
      cases secondSide with
      | top =>
          have childZero := childZeroOfTop rfl
          subst childSlot
          exact ActualFortyFourOrdinaryMixedStrongCloseGain.integrable_and_abs_original_jointIntegral_le_upsilon
            hd data wellFormed shape F G different exhaustive seven presentations bond bondForm
            uniqueBond firstBond secondBond schedule he heOne hL tau (centers firstEnd)
            Cstar upsilon B hupsilon Q hQ bound speedSupport pairForward
      | bottom =>
          let swapped : data.incidence.Definition73AtomBranchPresentationFamily :=
            fun atom => swapPresentation (presentations atom)
          have outgoingFirst : (swapped G).topEdgeAtSlot (1 - childSlot) = bond := by
            fin_cases childSlot <;> exact secondBond
          have outgoingSecond : (swapped F).bottomEdgeAtSlot 0 = bond := firstBond
          have outgoing :=
            ActualFortyFourAllBottomStrongCloseGain.integrable_and_abs_original_jointIntegral_le_upsilon
              hd data wellFormed shape G F different.symm (fun atom => (exhaustive atom).symm)
              seven swapped (1 - childSlot) bond bondForm uniqueBond outgoingFirst outgoingSecond
              schedule he heOne hL tau (centers secondEnd) Cstar upsilon B hupsilon Q hQ bound
              speedSupport pairBackward
          have sameSource :
              schedule.definition73ScheduledRegularJointMeasure (d := d) swapped epsilon =
                schedule.definition73ScheduledRegularJointMeasure presentations epsilon :=
            schedule.definition73ScheduledRegularJointMeasure_eq_of_choices schedule
              wellFormed.linePathWellFormed swapped presentations epsilon
          dsimp only at outgoing ⊢
          rw [sameSource] at outgoing
          exact outgoing
  | top =>
      cases secondSide with
      | top =>
          have childZero := childZeroOfTop rfl
          subst childSlot
          fin_cases parentSlot
          · cases kind : data.incidence.atomKind F with
            | C =>
                exact ActualFortyFourSerialStrongCloseGain.integrable_and_abs_original_jointIntegral_le_upsilon
                  hd data wellFormed shape F G different exhaustive seven presentations bond
                  bondForm uniqueBond firstBond secondBond schedule kind he heOne hL tau
                  (centers firstEnd) Cstar upsilon B hupsilon Q hQ bound topSupport pairForward
            | O =>
                exact ActualFortyFourOSerialStrongCloseGain.integrable_and_abs_original_jointIntegral_le_upsilon
                  hd data wellFormed shape F G different exhaustive seven presentations bond
                  bondForm uniqueBond firstBond secondBond schedule kind he heOne hL tau
                  (centers firstEnd) Cstar upsilon B hupsilon Q hQ bound topSupport pairForward
          · exact ActualFortyFourTwoTopStrongCloseGain.integrable_and_abs_original_jointIntegral_le_upsilon
              hd data wellFormed shape F G different exhaustive seven presentations bond bondForm
              uniqueBond firstBond secondBond schedule he heOne hL tau (centers firstEnd)
              Cstar upsilon B hupsilon Q hQ bound topSupport pairForward
      | bottom =>
          have incomingO (kind : data.incidence.atomKind F = .O) (parentOne : parentSlot = 1) :
              let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
              let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
              Integrable Q source ∧
                |factor * ∫ state, Q state ∂source| ≤
                  (2 * B * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
                    (Estimates.euclideanBallVolumeConstant d).toReal ^ 5) *
                  L ^ ((3 * (d : ℝ) + 1) * Cstar) * epsilon ^ upsilon := by
            subst parentSlot
            exact ActualFortyFourIncomingOStrongCloseGain.integrable_and_abs_original_jointIntegral_le_upsilon
              hd data wellFormed shape F G different exhaustive seven presentations childSlot
              bond bondForm uniqueBond firstBond secondBond schedule kind he heOne hL tau
              (centers secondEnd) Cstar upsilon B hupsilon Q hQ bound speedSupport
              (fun state nonzero => ((support state nonzero).1 secondEnd).1) close
          rcases local33A with ⟨cutF_C, cutF_O⟩ | ⟨cutG_C, cutG_O⟩
          · -- cutting `F` leaves `G` a `{2}`: `G` is an O-atom and `childSlot = 0`
            have secondO : data.incidence.atomKind G = .O := by
              cases kind : data.incidence.atomKind G with
              | C => exact Side.noConfusion (cutF_C kind)
              | O => rfl
            have childZero : childSlot = 0 := by
              fin_cases childSlot
              · rfl
              · exact False.elim (cutF_O secondO ⟨rfl, rfl⟩)
            subst childSlot
            cases kind : data.incidence.atomKind F with
            | C =>
                exact ActualFortyFourIncomingMixedStrongCloseGain.integrable_and_abs_original_jointIntegral_le_upsilon
                  hd data wellFormed shape F G different exhaustive seven presentations parentSlot
                  bond bondForm uniqueBond firstBond secondBond schedule kind secondO
                  he heOne hL tau (centers firstEnd) Cstar upsilon B hupsilon Q hQ bound
                  topSupport pairForward
            | O =>
                fin_cases parentSlot
                · exact ActualFortyFourOSerialIncomingStrongCloseGain.integrable_and_abs_original_jointIntegral_le_upsilon
                    hd data wellFormed shape F G different exhaustive seven presentations bond
                    bondForm uniqueBond firstBond secondBond schedule kind secondO he heOne hL
                    tau (centers firstEnd) Cstar upsilon B hupsilon Q hQ bound topSupport
                    pairForward
                · exact incomingO kind rfl
          · -- cutting `G` leaves `F` a `{2}`: `F` is an O-atom and `parentSlot = 1`
            have firstO : data.incidence.atomKind F = .O := by
              cases kind : data.incidence.atomKind F with
              | C => exact Side.noConfusion (cutG_C kind)
              | O => rfl
            have parentOne : parentSlot = 1 := by
              fin_cases parentSlot
              · exact False.elim (cutG_O firstO ⟨rfl, rfl⟩)
              · rfl
            exact incomingO firstO parentOne


/-! ## The local `{33A}` reading of the raw Definition 9.4 condition -/

section LocalReading

variable {M : RawIncidence}

private theorem slot_ports_serial {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) (slot : Fin 2) :
    M.SerialPortsAt (presentation.bottomPortAtSlot slot) (presentation.topPortAtSlot slot) := by
  have bottomInfo := (M.mem_bottomPortsAt _ _).mp (presentation.bottomPortAtSlot_mem slot)
  have topInfo := (M.mem_topPortsAt _ _).mp (presentation.topPortAtSlot_mem slot)
  refine ⟨bottomInfo.1.trans topInfo.1.symm, ?_, ?_⟩
  · rw [bottomInfo.2, topInfo.2]
    exact fun equal => Side.noConfusion equal
  · fin_cases slot
    · exact presentation.first_serial.2.2
    · exact presentation.second_serial.2.2

/-- A port of the survivor on the segment of the removed atom is broken in the
state without the removed atom; at a C-atom, or on the bottom of an O-atom, it
then carries a fixed end of the cut-off survivor. -/
private theorem piecePortForm_fixed_of_removed (removed survivor : M.Atom)
    (p : M.Port) (atSurvivor : M.portAtom p = survivor)
    (removedOnSegment : removed ∈ M.segmentAtoms (M.portEdge p))
    (fixedSide : M.atomKind survivor = .C ∨
      (M.atomKind survivor = .O ∧ M.portSide p = .bottom)) :
    p ∈ M.fixedPiecePortsAt (Finset.univ.erase removed) {survivor} survivor := by
  have broken : ¬ M.SegmentIntact (Finset.univ.erase removed) (M.portEdge p) := by
    intro intact
    exact (Finset.mem_erase.mp (intact removedOnSegment)).1 rfl
  refine (M.mem_fixedPiecePortsAt _ _ _ _).mpr ⟨atSurvivor, ?_⟩
  rw [M.piecePortForm_of_broken broken]
  rcases fixedSide with kind | ⟨kind, side⟩
  · exact M.portForm_of_broken_cAtom broken (by rw [atSurvivor]; exact kind)
  · exact M.portForm_of_broken_oAtom_bottom broken (by rw [atSurvivor]; exact kind) side

/-- **The raw Definition 9.4 reading gives the local `{33A}` reading.** For
the anchored selected ports of a pair joined by `bond`, the condition that
cutting one atom leaves the other a `{2}` molecule after fixing its selected
end (`IsThirtyThreeAAfterFixing`, either orientation) gives
`LocalThirtyThreeA`. Only the bond port of the survivor and, at an
O-survivor, its serial bottom partner are read; no regularity is used. -/
theorem localThirtyThreeA_of_isThirtyThreeAAfterFixing
    (F G : M.Atom) (presentations : M.Definition73AtomBranchPresentationFamily)
    (firstSide secondSide : Side) (parentSlot childSlot : Fin 2) (bond : M.Edge)
    (firstBond : (presentations F).bottomEdgeAtSlot parentSlot = bond)
    (secondBond : (presentations G).topEdgeAtSlot childSlot = bond)
    (first last : M.Port)
    (firstAnchor : (if firstSide = .bottom then (presentations F).bottomPortAtSlot 0
        else (presentations F).topPortAtSlot 0) = first)
    (lastAnchor : (if secondSide = .bottom then (presentations G).bottomPortAtSlot 1
        else (presentations G).topPortAtSlot 1) = last)
    (after : M.IsThirtyThreeAAfterFixing Finset.univ F G last ∨
      M.IsThirtyThreeAAfterFixing Finset.univ G F first) :
    LocalThirtyThreeA (M.atomKind F) (M.atomKind G) firstSide secondSide parentSlot childSlot := by
  let bondF := (presentations F).bottomPortAtSlot parentSlot
  let bondG := (presentations G).topPortAtSlot childSlot
  have bondFInfo := (M.mem_bottomPortsAt _ _).mp ((presentations F).bottomPortAtSlot_mem parentSlot)
  have bondGInfo := (M.mem_topPortsAt _ _).mp ((presentations G).topPortAtSlot_mem childSlot)
  have bondFEdge : M.portEdge bondF = bond := firstBond
  have bondGEdge : M.portEdge bondG = bond := secondBond
  have FOnBond : F ∈ M.segmentAtoms bond := by
    have member := M.portAtom_mem_segmentAtoms bondF
    rw [bondFInfo.1, bondFEdge] at member
    exact member
  have GOnBond : G ∈ M.segmentAtoms bond := by
    have member := M.portAtom_mem_segmentAtoms bondG
    rw [bondGInfo.1, bondGEdge] at member
    exact member
  rcases after with ⟨_degree, lastNotFixed, cCase, oCase⟩ | ⟨_degree, firstNotFixed, cCase, oCase⟩
  · left
    refine ⟨fun kind => ?_, fun kind ⟨side, slot⟩ => ?_⟩
    · have bondFixed := piecePortForm_fixed_of_removed F G bondG bondGInfo.1
        (by rw [bondGEdge]; exact FOnBond) (Or.inl kind)
      rcases cCase kind with allTop | allBottom
      · cases secondSide with
        | top => rfl
        | bottom =>
            have lastSide := allTop last (Finset.mem_insert_self _ _)
            rw [← lastAnchor] at lastSide
            have bottomSide := ((M.mem_bottomPortsAt _ _).mp
              ((presentations G).bottomPortAtSlot_mem 1)).2
            exact False.elim (Side.noConfusion (bottomSide.symm.trans lastSide))
      · have bondSide := allBottom bondG (Finset.mem_insert_of_mem bondFixed)
        exact False.elim (Side.noConfusion (bondGInfo.2.symm.trans bondSide))
    · subst secondSide
      subst childSlot
      have lastEq : (presentations G).bottomPortAtSlot 1 = last := lastAnchor
      have serial := slot_ports_serial (presentations G) 1
      have sameSegment := M.sameMaximalOvSegment_of_serialPortsAt
        (by rw [((M.mem_bottomPortsAt _ _).mp ((presentations G).bottomPortAtSlot_mem 1)).1]
            exact kind) serial
      have FOnLast : F ∈ M.segmentAtoms (M.portEdge last) := by
        rw [← lastEq, M.segmentAtoms_congr sameSegment]
        change F ∈ M.segmentAtoms (M.portEdge bondG)
        rw [bondGEdge]
        exact FOnBond
      have lastInfo := (M.mem_bottomPortsAt _ _).mp ((presentations G).bottomPortAtSlot_mem 1)
      rw [lastEq] at lastInfo
      have fixed := piecePortForm_fixed_of_removed F G last lastInfo.1 FOnLast
        (Or.inr ⟨kind, lastInfo.2⟩)
      exact lastNotFixed ((M.mem_fixedPiecePortsAt _ _ _ _).mp fixed).2
  · right
    refine ⟨fun kind => ?_, fun kind ⟨side, slot⟩ => ?_⟩
    · have bondFixed := piecePortForm_fixed_of_removed G F bondF bondFInfo.1
        (by rw [bondFEdge]; exact GOnBond) (Or.inl kind)
      rcases cCase kind with allTop | allBottom
      · have bondSide := allTop bondF (Finset.mem_insert_of_mem bondFixed)
        exact False.elim (Side.noConfusion (bondFInfo.2.symm.trans bondSide))
      · cases firstSide with
        | bottom => rfl
        | top =>
            have firstSideEq := allBottom first (Finset.mem_insert_self _ _)
            rw [← firstAnchor] at firstSideEq
            have topSide := ((M.mem_topPortsAt _ _).mp
              ((presentations F).topPortAtSlot_mem 0)).2
            exact False.elim (Side.noConfusion (topSide.symm.trans firstSideEq))
    · subst firstSide
      subst parentSlot
      have firstEq : (presentations F).topPortAtSlot 0 = first := firstAnchor
      have bondFixed := piecePortForm_fixed_of_removed G F bondF bondFInfo.1
        (by rw [bondFEdge]; exact GOnBond) (Or.inr ⟨kind, bondFInfo.2⟩)
      have serial := slot_ports_serial (presentations F) 0
      have firstInfo := (M.mem_topPortsAt _ _).mp ((presentations F).topPortAtSlot_mem 0)
      have different : first ≠ bondF := by
        intro same
        rw [← firstEq] at same
        have sides := congrArg M.portSide same
        rw [firstInfo.2, bondFInfo.2] at sides
        exact Side.noConfusion sides
      apply oCase kind first (Finset.mem_insert_self _ _) bondF
        (Finset.mem_insert_of_mem bondFixed) different
      rw [← firstEq]
      obtain ⟨atoms, sides, lines⟩ := serial
      exact ⟨atoms.symm, fun equal => sides equal.symm, lines.symm⟩

end LocalReading

end

end Boltzmann.Molecule.RegularityFreeFortyFourStrongCloseDispatch
