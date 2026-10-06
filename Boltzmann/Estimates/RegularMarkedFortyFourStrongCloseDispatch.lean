module

public import Boltzmann.Estimates.ActualFortyFourTwoTopStrongCloseGain
public import Boltzmann.Estimates.ActualSerialTwoTopStrongCloseGain
public import Boltzmann.Estimates.ActualFortyFourOrdinaryMixedStrongCloseGain
public import Boltzmann.Estimates.ActualFortyFourAllBottomStrongCloseGain
public import Boltzmann.Estimates.ActualFortyFourIncomingMixedStrongCloseGain
public import Boltzmann.Molecule.Definition93OriginalRegularOBondSlots
public import Boltzmann.Molecule.Definition93OriginalThirtyThreeAOrientation
public import Boltzmann.Estimates.ActualFortyFourIncomingOStrongCloseGain

/-!
# All four fixed-side orientations with the paper's marked regularity

Locked arXiv:2408.07818v3, Definition 8.2, printed68, Definition8.11,
printed71, and Proposition9.3(3), printed78--79/83. Definition8.2 assumes
regularity for the molecules studied thereafter. Here regularity of the
EXACT selected-end-marked molecule is retained explicitly alongside its
whole-{33A} predicate. It is not inferred from that bare predicate.

The selected original ends occupy slot0 at F and slot1 at G, on either
original side. The original bond is F.bottom(parentSlot)=G.top(childSlot).
Free-end forms eliminate impossible same-side bond slots. On O atoms,
marked regularity eliminates a serial fixed-end/bond pair. For opposed
fixed sides, marked {33A} and regularity force at least one O atom.
These facts select the existing two-top, serial-C two-top, ordinary-mixed,
all-bottom, incoming-C/O or incoming-O estimate without a new bound.

All boxes have their OWN original edge centers. Reversing the order of
the selected pair uses its other endpoint's box, not a false symmetry of
the one-sided pairRegion. Simultaneously swapping both serial branches
changes only auxiliary presentations; actual joint choice independence
restores the SAME signed Q, original source, clocks and normalization.

Raw source L1 and the full coefficient are derived. No far/time-gap case,
source law, supplied source L1, marked-source estimate, ambient essential
restriction, physical Delta identification or bare-predicate dispatch is
asserted. The actual seven-edge and original unique-bond hypotheses stay
explicit; isolated empty components are not silently discarded.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RegularMarkedFortyFourStrongCloseDispatch

open Classical MeasureTheory
open FixedEndMarkMoleculeData FixedEndMarkRegularSource StrongClosePhasePairVolume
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

/-- All original fixed-side choices satisfy the SAME strong-close joint
bound when the selected marking is both regular and whole {33A}, as in
the paper context. Both original endpoint centers remain independent. -/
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
    (markedRegular : (data.incidence.withFixedEndMarks
      {(if firstSide = .bottom then (presentations F).bottomEdgeAtSlot 0
          else (presentations F).topEdgeAtSlot 0),
        (if secondSide = .bottom then (presentations G).bottomEdgeAtSlot 1
          else (presentations G).topEdgeAtSlot 1)}).IsRegular)
    (markedShape : (data.incidence.withFixedEndMarks
      {(if firstSide = .bottom then (presentations F).bottomEdgeAtSlot 0
          else (presentations F).topEdgeAtSlot 0),
        (if secondSide = .bottom then (presentations G).bottomEdgeAtSlot 1
          else (presentations G).topEdgeAtSlot 1)}).PieceIsThirtyThreeA Finset.univ Finset.univ)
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
  let marks : Finset data.incidence.Edge := {firstEnd, secondEnd}
  have free : ∀ edge ∈ marks, data.incidence.edgeForm edge = .nonemptyEnd .free := by
    intro edge member
    simp only [marks, Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl
    · exact firstFree
    · exact secondFree
  let marked := markedData data marks free
  have markedWF := markedData_wellFormed data marks free wellFormed
  let markedPresentations : marked.incidence.Definition73AtomBranchPresentationFamily :=
    fun atom => markedPresentation marks (presentations atom)
  have firstMarked : marked.incidence.edgeForm firstEnd = .nonemptyEnd .fixed := by
    change (if firstEnd ∈ marks then EdgeForm.nonemptyEnd .fixed
      else data.incidence.edgeForm firstEnd) = _
    rw [ite_eq_left (by simp only [marks, Finset.mem_insert_self])]
  have secondMarked : marked.incidence.edgeForm secondEnd = .nonemptyEnd .fixed := by
    change (if secondEnd ∈ marks then EdgeForm.nonemptyEnd .fixed
      else data.incidence.edgeForm secondEnd) = _
    rw [ite_eq_left (by simp only [marks, Finset.mem_insert, Finset.mem_singleton, or_true])]
  have markedBond : marked.incidence.edgeForm bond = .bond := by
    have outside : bond ∉ marks := by
      intro member
      exact EdgeForm.noConfusion ((free bond member).symm.trans bondForm)
    change (if bond ∈ marks then EdgeForm.nonemptyEnd .fixed
      else data.incidence.edgeForm bond) = .bond
    rw [ite_eq_right outside]
    exact bondForm
  have firstMarkedBond : marked.incidence.edgeForm
      ((markedPresentations F).bottomEdgeAtSlot parentSlot) = .bond := by
    change marked.incidence.edgeForm ((presentations F).bottomEdgeAtSlot parentSlot) = .bond
    rw [firstBond]
    exact markedBond
  have secondMarkedBond : marked.incidence.edgeForm
      ((markedPresentations G).topEdgeAtSlot childSlot) = .bond := by
    change marked.incidence.edgeForm ((presentations G).topEdgeAtSlot childSlot) = .bond
    rw [secondBond]
    exact markedBond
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
  have parentOneOfO (side : firstSide = .top)
      (kind : data.incidence.atomKind F = .O) : parentSlot = 1 := by
    subst firstSide
    exact OriginalRegularOBondSlots.bottom_bond_slot_eq_one_of_top_zero_fixed
      marked.incidence markedWF.linePathWellFormed markedWF.parentAcyclic markedRegular
      F kind (markedPresentations F) firstMarked parentSlot firstMarkedBond
  have childZeroOfO (side : secondSide = .bottom)
      (kind : data.incidence.atomKind G = .O) : childSlot = 0 := by
    subst secondSide
    let exchanged := swapPresentation (markedPresentations G)
    have fixed : marked.incidence.edgeForm (exchanged.bottomEdgeAtSlot 0) =
        .nonemptyEnd .fixed := secondMarked
    have bonded : marked.incidence.edgeForm (exchanged.topEdgeAtSlot (1 - childSlot)) = .bond := by
      fin_cases childSlot <;> exact secondMarkedBond
    have nonserial := OriginalRegularOBondSlots.top_bond_slot_eq_one_of_bottom_zero_fixed
      marked.incidence markedWF.linePathWellFormed markedWF.parentAcyclic markedRegular
      G kind exchanged fixed (1 - childSlot) bonded
    fin_cases childSlot
    · rfl
    · norm_num at nonserial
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
          · have kind : data.incidence.atomKind F = .C := by
              cases kind : data.incidence.atomKind F with
              | C => rfl
              | O =>
                  have impossible := parentOneOfO rfl kind
                  norm_num at impossible
            exact ActualFortyFourSerialStrongCloseGain.integrable_and_abs_original_jointIntegral_le_upsilon
              hd data wellFormed shape F G different exhaustive seven presentations bond bondForm
              uniqueBond firstBond secondBond schedule kind he heOne hL tau (centers firstEnd)
              Cstar upsilon B hupsilon Q hQ bound topSupport pairForward
          · exact ActualFortyFourTwoTopStrongCloseGain.integrable_and_abs_original_jointIntegral_le_upsilon
              hd data wellFormed shape F G different exhaustive seven presentations bond bondForm
              uniqueBond firstBond secondBond schedule he heOne hL tau (centers firstEnd)
              Cstar upsilon B hupsilon Q hQ bound topSupport pairForward
      | bottom =>
          have firstMember := (marked.incidence.mem_topPortsAt F _).mp
            (markedPresentations F).topFirst_mem
          have secondMember := (marked.incidence.mem_bottomPortsAt G _).mp
            (markedPresentations G).bottomSecond_mem
          have firstIncidence : marked.incidence.EdgeAtAtomOnSide F .bottom bond := by
            rw [← firstBond]
            exact (markedPresentations F).bottomEdgeAtSlot_incidence parentSlot
          have secondIncidence : marked.incidence.EdgeAtAtomOnSide G .top bond := by
            rw [← secondBond]
            exact (markedPresentations G).topEdgeAtSlot_incidence childSlot
          have oneO := OriginalThirtyThreeAOrientation.one_atom_is_O_of_opposed_fixed_ports
            marked.incidence markedWF.linePathWellFormed markedRegular markedShape F G different
            (markedPresentations F).topFirst (markedPresentations G).bottomSecond
            firstMember.1 secondMember.1 firstMarked secondMarked firstMember.2 secondMember.2
            bond firstIncidence secondIncidence
          cases kind : data.incidence.atomKind F with
          | O =>
              have parentOne := parentOneOfO rfl kind
              subst parentSlot
              exact ActualFortyFourIncomingOStrongCloseGain.integrable_and_abs_original_jointIntegral_le_upsilon
                hd data wellFormed shape F G different exhaustive seven presentations childSlot
                bond bondForm uniqueBond firstBond secondBond schedule kind he heOne hL tau
                (centers secondEnd) Cstar upsilon B hupsilon Q hQ bound speedSupport
                (fun state nonzero => ((support state nonzero).1 secondEnd).1) close
          | C =>
              have secondO : data.incidence.atomKind G = .O := by
                rcases oneO with firstO | secondO
                · exact False.elim (AtomKind.noConfusion (kind.symm.trans firstO))
                · exact secondO
              have childZero := childZeroOfO rfl secondO
              subst childSlot
              exact ActualFortyFourIncomingMixedStrongCloseGain.integrable_and_abs_original_jointIntegral_le_upsilon
                hd data wellFormed shape F G different exhaustive seven presentations parentSlot
                bond bondForm uniqueBond firstBond secondBond schedule kind secondO
                he heOne hL tau (centers firstEnd) Cstar upsilon B hupsilon Q hQ bound
                topSupport pairForward

end

end Boltzmann.Molecule.RegularMarkedFortyFourStrongCloseDispatch
