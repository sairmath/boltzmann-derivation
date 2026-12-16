module

public import Boltzmann.Molecule.ActualOneFixedNativeContinuation
public import Boltzmann.Molecule.Definition73RegularContactSupport

/-!
# Actual native O outputs lie in the recovered local-root image

C804 gives a measurable LEFT inverse of the native vector reader. For an
actual whole-{3} O output with its retained copied anchor, prove the needed
RIGHT inverse as well: every genuine local root is the complementary phase.
The singleton/end carrier is derived for the SAME supplied presentation;
there is no fresh presentation choice or source/alignment certificate.

The second theorem applies this to the existing genuine raw atom-state
kernel, whose own support supplies the O equations. The original complete
continuation is then evaluated with the exact one-phase recovered input and
the same native clock inserted at the exact original atom. No radial-time
measure is substituted for ordinary clock volume, and no profile limit or
whole cut-factor identity is claimed. This is the missing actual contact
output readback used by the retained one-fixed source formula.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNativeOContactFactor

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalRootGrouping ActualTerminalStarBlocks
open ActualTerminalClassStarSource ActualTerminalNativeVectorLaw
open ActualTerminalNativeRootRecovery ActualTerminalNativeContinuationReadback
open ActualTerminalNativeOContinuation ActualNonownerNativeCopyFactor ActualThreeNativePairing
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal

noncomputable section

private theorem only_atom
    {M : RawIncidence} (shape : M.PieceIsThree Finset.univ Finset.univ)
    (atom other : M.Atom) : other = atom := by
  obtain ⟨sole, all, _degree⟩ := shape
  have same (a : M.Atom) : a = sole :=
    Finset.mem_singleton.mp (all ▸ Finset.mem_univ a)
  exact (same other).trans (same atom).symm

/-- The SAME actual whole-three presentation has precisely its two printed bottom ends. -/
theorem terminal_bottom_shape
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ (terminal : TerminalComponent tree)
      (_shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
      (atom : (terminalData tree terminal).incidence.Atom)
      (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom)
      (edge : (terminalData tree terminal).incidence.Edge),
      (terminalData tree terminal).incidence.IsBottomEnd edge ↔
        edge = p.bottomEdgeAtSlot 0 ∨ edge = p.bottomEdgeAtSlot 1 := by
  induction tree with
  | leaf source wellFormed =>
      intro component shape atom p edge
      have cardinal : Fintype.card
          (componentRestrictionData source wellFormed {component}).incidence.Atom = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨atom, only_atom shape atom⟩
      have one :
          (componentRestrictionData source wellFormed {component}).incidence.atomCount = 1 := by
        simpa only [Identity.card] using cardinal
      exact ActualSingleAtomComponentBottomShape.canonical_singleton_bottom_shape
        source wellFormed component one atom p edge
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal
      cases terminal with
      | inl terminal => exact ihFree terminal
      | inr terminal => exact ihFixed terminal

/-- On the actual O output equations and the retained copied-anchor value,
the local native reader has a RIGHT inverse. The same presentation is used
throughout; one-atom and complete bottom carriers follow from the real tree.
These are pointwise equations, not an assumed or inferred measure identity. -/
theorem native_reader_recovery_of_overlap
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (presentations : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (atom : (terminalData tree terminal).incidence.Atom) (side : Side)
    (fixedSlot : (nativeFixed tree terminal copy).val =
      if side = .bottom then (presentations atom).bottomEdgeAtSlot 0
        else (presentations atom).topEdgeAtSlot 0)
    (copySlot : (nativeStar tree terminal copy).val =
      if side = .bottom then (presentations atom).topEdgeAtSlot 0
        else (presentations atom).bottomEdgeAtSlot 0)
    (d : ℕ) (earlier : EarlierClass tree terminal → PhasePoint d)
    (state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence)
    (overlap : (presentations atom).outgoingPhasePair state.1 =
      (presentations atom).incomingPhasePair state.1)
    (fixedValue : state.1 (nativeFixed tree terminal copy).val =
      earlier ⟨copy.1.val, owner_before_of_nonowned_bond tree terminal copy.1 copy.2⟩) :
    let phases : Definition73StarPhaseConfiguration d (terminalData tree terminal).incidence :=
      fun edge => state.1 edge.val
    let partner := ((presentations atom).incomingPhasePair state.1).2
    rootRecover tree terminal d phases = onePhaseInput tree terminal d partner ∧
      terminalPhaseEquiv tree d terminal
        (blockRootReader tree terminal d earlier (rootRecover tree terminal d phases)) = phases := by
  intro phases partner
  let p := presentations atom
  have bottomShape := terminal_bottom_shape tree terminal shape atom p
  have edgeCases (edge : (terminalData tree terminal).incidence.Edge) :
      edge = p.bottomEdgeAtSlot 0 ∨ edge = p.bottomEdgeAtSlot 1 ∨
        edge = p.topEdgeAtSlot 0 ∨ edge = p.topEdgeAtSlot 1 := by
    obtain ⟨entry, rfl⟩ :=
      (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots
        (terminalWellFormed tree terminal).linePathWellFormed presentations).surjective edge
    cases entry with
    | inl initial =>
        rcases (bottomShape initial.val).mp initial.property with zero | one
        · exact Or.inl zero
        · exact Or.inr (Or.inl one)
    | inr output =>
        rcases output with ⟨other, slot⟩
        rw [only_atom shape atom other]
        fin_cases slot
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
  have notFixed (star : Definition73StarEdge (terminalData tree terminal).incidence) :
      star.val ≠ (nativeFixed tree terminal copy).val := by
    intro equal
    have notStar := ((terminalData tree terminal).incidence.not_mem_starEdges_iff_mem_fixedEndEdges
      (nativeFixed tree terminal copy).val).mpr (nativeFixed tree terminal copy).property
    exact notStar (equal ▸ star.property)
  have copied : phases (nativeStar tree terminal copy) =
      earlier ⟨copy.1.val, owner_before_of_nonowned_bond tree terminal copy.1 copy.2⟩ := by
    have first := congrArg Prod.fst overlap
    change state.1 (p.topEdgeAtSlot 0) = state.1 (p.bottomEdgeAtSlot 0) at first
    dsimp only [phases]
    cases hside : side with
    | bottom =>
        simp only [hside, ite_true] at fixedSlot copySlot
        rw [copySlot, first, ← fixedSlot]
        exact fixedValue
    | top =>
        simp only [hside, reduceCtorEq, ite_false] at fixedSlot copySlot
        rw [copySlot, ← first, ← fixedSlot]
        exact fixedValue
  have otherValue (star : Definition73StarEdge (terminalData tree terminal).incidence)
      (different : star ≠ nativeStar tree terminal copy) : phases star = partner := by
    rcases edgeCases star.val with bottomZero | bottomOne | topZero | topOne
    · cases hside : side with
      | bottom =>
          have fixedEq : star.val = (nativeFixed tree terminal copy).val :=
            bottomZero.trans (by simpa only [hside, ite_true] using fixedSlot.symm)
          exact False.elim (notFixed star fixedEq)
      | top =>
          have copyEq : star = nativeStar tree terminal copy := Subtype.ext
            (bottomZero.trans (by simpa only [hside, reduceCtorEq, ite_false] using copySlot.symm))
          exact False.elim (different copyEq)
    · change state.1 star.val = state.1 (p.bottomEdgeAtSlot 1)
      rw [bottomOne]
    · cases hside : side with
      | bottom =>
          have copyEq : star = nativeStar tree terminal copy := Subtype.ext
            (topZero.trans (by simpa only [hside, ite_true] using copySlot.symm))
          exact False.elim (different copyEq)
      | top =>
          have fixedEq : star.val = (nativeFixed tree terminal copy).val :=
            topZero.trans (by simpa only [hside, reduceCtorEq, ite_false] using fixedSlot.symm)
          exact False.elim (notFixed star fixedEq)
    · change state.1 star.val = state.1 (p.bottomEdgeAtSlot 1)
      rw [topOne]
      exact congrArg Prod.snd overlap
  have read : terminalPhaseEquiv tree d terminal
      (blockRootReader tree terminal d earlier (onePhaseInput tree terminal d partner)) = phases := by
    funext star
    by_cases equal : star = nativeStar tree terminal copy
    · subst star
      rw [nativeStar, terminalPhaseEquiv_bond]
      exact (classRootReader_nonowned tree terminal d earlier
        (onePhaseInput tree terminal d partner).2 copy.1 copy.2).trans copied.symm
    · rw [otherValue star equal]
      rcases remaining_star_original_source tree terminal shape copy star equal with
        ⟨untouched, starEq, _label, _read⟩ | ⟨edgeClass, bond, starEq, _label, _read⟩
      · rw [← starEq, terminalPhaseEquiv_untouched]
        rfl
      · rw [← starEq, terminalPhaseEquiv_bond]
        exact classRootReader_owned tree terminal d earlier
          (onePhaseInput tree terminal d partner).2 edgeClass bond
  have recover : rootRecover tree terminal d phases = onePhaseInput tree terminal d partner := by
    rw [← read, rootRecover_terminalReader]
  exact ⟨recover, by rw [recover]; exact read⟩

/-- The genuine actual O atom kernel supplies the overlap equations, so
its outputs admit exact local-root recovery and preserve the complete
original continuation. This uses the existing strict contact kernel with
all its radial/flux mass; it does not identify it with Lebesgue clock volume.
The chosen presentation and fixed/copied slots are the SAME geometric inputs
already delivered to the one-fixed retained source consumer. -/
theorem lintegral_actual_O_output_complete_recovery
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (presentations : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (atom : (terminalData tree terminal).incidence.Atom) (side : Side)
    (fixedSlot : (nativeFixed tree terminal copy).val =
      if side = .bottom then (presentations atom).bottomEdgeAtSlot 0
        else (presentations atom).topEdgeAtSlot 0)
    (copySlot : (nativeStar tree terminal copy).val =
      if side = .bottom then (presentations atom).topEdgeAtSlot 0
        else (presentations atom).bottomEdgeAtSlot 0)
    (d : ℕ) (grouped : GroupedRootBlocks tree d)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (times : Definition73RealAtomTimes data.incidence)
    (epsilon : ℝ) (partner : PhasePoint d)
    (F : Definition73AllEdgeRealAssociatedVariables d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence → ℝ≥0∞) :
    let earlier := earlierRoots tree terminal d grouped
    let anchor := earlier
      ⟨copy.1.val, owner_before_of_nonowned_bond tree terminal copy.1 copy.2⟩
    let p := presentations atom
    let boundary : Definition73BottomEndPhaseConfiguration d (terminalData tree terminal).incidence :=
      fun edge => if edge.val = p.bottomEdgeAtSlot 0 then anchor else partner
    let seed := definition73BottomSeed boundary
    let law := p.definition73RawAtomStateKernel epsilon seed
    let phases := fun state : Definition73AllEdgeRealAssociatedVariables d
        (terminalData tree terminal).incidence => fun edge : Definition73StarEdge
        (terminalData tree terminal).incidence => state.1 edge.val
    let originalState := fun input : RootInput tree terminal d => fun time : ℝ =>
      (allEdgeReader tree d fixed
        (groupedBlockReader tree d (replaceGrouped tree terminal d grouped input)),
       Function.update times (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) time)
    (∀ᵐ state ∂law,
      rootRecover tree terminal d (phases state) = onePhaseInput tree terminal d partner ∧
        terminalPhaseEquiv tree d terminal
          (blockRootReader tree terminal d earlier
            (rootRecover tree terminal d (phases state))) = phases state) ∧
    (∫⁻ state, F (originalState (rootRecover tree terminal d (phases state)) (state.2 atom), state)
      ∂law) =
      ∫⁻ state, F (originalState (onePhaseInput tree terminal d partner) (state.2 atom), state) ∂law := by
  intro earlier anchor p boundary seed law phases originalState
  let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
  let path := (terminalWellFormed tree terminal).linePathWellFormed
  have bottomShape := terminal_bottom_shape tree terminal shape atom p
  obtain ⟨_event, witness, _class, _location, witnessKind, _pair, _native⟩ :=
    nativeFixed_spec tree terminal copy
  have kind : (terminalData tree terminal).incidence.atomKind atom = .O := by
    simpa only [only_atom shape atom witness] using witnessKind
  have seedRead : p.incomingPhasePair seed.1 = (anchor, partner) := by
    apply Prod.ext
    · change (definition73BottomSeed boundary).1 (p.bottomEdgeAtSlot 0) = anchor
      rw [definition73BottomSeed_bottom boundary
        ⟨p.bottomEdgeAtSlot 0, (bottomShape _).mpr (Or.inl rfl)⟩]
      simp only [boundary, ite_true]
    · change (definition73BottomSeed boundary).1 (p.bottomEdgeAtSlot 1) = partner
      rw [definition73BottomSeed_bottom boundary
        ⟨p.bottomEdgeAtSlot 1, (bottomShape _).mpr (Or.inr rfl)⟩]
      have different : p.bottomEdgeAtSlot 1 ≠ p.bottomEdgeAtSlot 0 := by
        intro equal
        exact (by decide : (1 : Fin 2) ≠ 0) (p.bottomEdgeAtSlot_injective path equal)
      simp only [boundary, ite_eq_right different]
  have support := schedule.ae_definition73RawAtomStateKernel_self_support
    path presentations epsilon atom seed
  have recovered : ∀ᵐ state ∂law,
      rootRecover tree terminal d (phases state) = onePhaseInput tree terminal d partner ∧
        terminalPhaseEquiv tree d terminal
          (blockRootReader tree terminal d earlier
            (rootRecover tree terminal d (phases state))) = phases state := by
    filter_upwards [support] with state contact
    have incoming : p.incomingPhasePair state.1 = (anchor, partner) :=
      contact.1.trans seedRead
    have overlap : p.outgoingPhasePair state.1 = p.incomingPhasePair state.1 := by
      simpa only [kind, definition73SerialOutput] using contact.2.2.2
    have value : state.1 (nativeFixed tree terminal copy).val = anchor := by
      cases hside : side with
      | bottom =>
          have slot := fixedSlot
          simp only [hside, ite_true] at slot
          rw [slot]
          exact congrArg Prod.fst incoming
      | top =>
          have slot := fixedSlot
          simp only [hside, reduceCtorEq, ite_false] at slot
          rw [slot]
          exact congrArg Prod.fst (overlap.trans incoming)
    have read := native_reader_recovery_of_overlap tree terminal shape copy presentations atom
      side fixedSlot copySlot d earlier state overlap value
    have partnerRead : ((presentations atom).incomingPhasePair state.1).2 = partner :=
      congrArg Prod.snd incoming
    simpa only [partnerRead] using read
  refine ⟨recovered, ?_⟩
  apply lintegral_congr_ae
  filter_upwards [recovered] with state read
  rw [read.1]

end

end Boltzmann.Molecule.ActualNativeOContactFactor
