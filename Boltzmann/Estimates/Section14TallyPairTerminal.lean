module

public import Boltzmann.Estimates.Section14SelectedPairTerminal
public import Boltzmann.Estimates.Section14FixedPairPullback
public import Boltzmann.Estimates.Prop1217ActualTallyNativeCutTree
public import Boltzmann.Molecule.Section14FixedTerminalState
public import Boltzmann.Molecule.Section14CurrentFreeContact

/-!
# The same recorded original good pair reaches its actual terminal

Induction follows the SAME complete tally through its actual fixed output.
The selected original pair produces its atom-bearing 33A terminal. Exact
fixed-state readers and original contact transport preserve goodness on
the literal terminalState image support at every recursive step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputFactors GeneralCutOutputRegular
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact Section14TerminalWitnessReadback
open OvSegment.GeneralCutOriginalFactors
noncomputable section

private theorem owner_fixed {data : MoleculeData} {wf : data.WellFormed}
    (selection : Finset data.incidence.Atom)
    (free : CutTree (generalCutOutputData data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true))
    (fixed : CutTree (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    (atom : (generalCutOutputData data wf selection false).incidence.Atom) :
    terminalOfOriginalAtom (.cut selection free fixed)
      (generalCutOutputAtomEquiv data wf selection false atom).val =
        Sum.inr (terminalOfOriginalAtom fixed atom) := by
  obtain ⟨⟨terminal, localAtom⟩, rfl⟩ := (terminalAtomSigmaEquiv fixed).surjective atom
  rw [terminalOfOriginalAtom_sigma]
  exact terminalOfOriginalAtom_sigma (.cut selection free fixed) (Sum.inr terminal) localAtom

private theorem pair_of_length (n : ℕ) :
    ∀ (data : MoleculeData) (wf : data.WellFormed) (_regular : data.incidence.IsRegular)
      (T : data.incidence.proposition1217Tally), T.steps.length = n → T.start = Finset.univ →
      (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
      ∀ (V A : Finset data.incidence.Atom) (a : data.incidence.Atom), a ∈ A →
        (V, A) ∈ T.steps → data.incidence.PieceIsThirtyThreeA V A →
        let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
        let terminal := terminalOfOriginalAtom tree a
        (terminalData tree terminal).incidence.PieceIsThirtyThreeA Finset.univ Finset.univ ∧ (terminalData tree terminal).incidence.IsRegular ∧
          (∀ atom : (terminalData tree terminal).incidence.Atom, terminalAtomSigmaEquiv tree ⟨terminal, atom⟩ ∈ A) ∧
          ∀ (d : ℕ) (epsilon : ℝ) (original : data.incidence.Definition73AtomBranchPresentationFamily)
            (support : Set (Definition94Variables d data.incidence)),
            (∀ state ∈ support, ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon) →
            (GoodnessContext.mk epsilon support data.links data.layers).IsGoodThirtyThreeA
              ((CutComponent.remainderOf data.incidence V).piece A) →
            let read := fun state : Definition94Variables d data.incidence =>
              terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
            (GoodnessContext.mk epsilon (read '' support) (terminalData tree terminal).links (terminalData tree terminal).layers).IsGoodThirtyThreeA
              ((CutComponent.remainderOf (terminalData tree terminal).incidence Finset.univ).piece Finset.univ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro data wf regular T length start shapes V A a memberA member shape
    cases steps : T.steps with
    | nil => simp only [steps, List.not_mem_nil] at member
    | cons sa rest =>
      have head : sa.1 = Finset.univ :=
        (T.head sa (by simp only [steps, List.head?_cons, Option.mem_some_iff])).trans start
      have member' : (V, A) ∈ sa :: rest := steps ▸ member
      rcases List.mem_cons.mp member' with equal | inRest
      · subst sa
        have whole : data.incidence.PieceIsThirtyThreeA Finset.univ A := head ▸ shape
        dsimp only
        rw [List.map_cons, q1217ActualNativeCutSpine]
        have selected := section14_selected_pair_terminal data wf regular A whole a memberA
          (q1217ActualNativeCutSpine (generalCutOutputData data wf A false)
            (generalCutOutputData_wellFormed data wf A false)
            ((rest.map Prod.snd).map (fun B => Finset.univ.filter (fun b =>
              (generalCutOutputAtomEquiv data wf A false b).val ∈ B))))
        refine ⟨selected.1, selected.2.1, selected.2.2.1, ?_⟩
        intro d epsilon original support contacts good
        have stateEq : V = Finset.univ := head
        exact selected.2.2.2 d epsilon original support contacts (stateEq ▸ good)
      ·
        have chain : (sa :: rest).IsChain (fun a b => b.1 = a.1 \ a.2) := by rw [← steps]; exact T.chain
        let tail : data.incidence.proposition1217Tally :=
          { start := sa.2ᶜ
            steps := rest
            piece_subset := by
              intro sb member
              exact T.piece_subset sb (by rw [steps]; exact List.mem_cons_of_mem _ member)
            elementary := by
              intro sb member
              exact T.elementary sb (by rw [steps]; exact List.mem_cons_of_mem _ member)
            chain := (List.isChain_cons.mp chain).2
            head := by
              intro sb member
              have next := (List.isChain_cons.mp chain).1 sb member
              simpa only [head, Finset.compl_eq_univ_sdiff] using next
            complete := by
              have complete := T.complete
              rw [steps, start] at complete
              exact complete }
        have tailShapes : ∀ sb ∈ tail.steps,
            data.incidence.PieceIsTwo sb.1 sb.2 ∨ data.incidence.PieceIsThree sb.1 sb.2 ∨
            data.incidence.PieceIsFour sb.1 sb.2 ∨ data.incidence.PieceIsThirtyThreeA sb.1 sb.2 := by
          intro sb member
          exact shapes sb (by rw [steps]; exact List.mem_cons_of_mem _ member)
        have actualTail := q1217_original_tally_actual_fixed data wf regular sa.2ᶜ tail rfl tailShapes
        dsimp only at actualTail
        rw [compl_compl sa.2] at actualTail
        obtain ⟨native, nativeStart, nativeSteps, _, _, _, _, nativeShapes⟩ := actualTail
        let fixed := generalCutOutputData data wf sa.2 false
        let fixedWf := generalCutOutputData_wellFormed data wf sa.2 false
        have fixedRegular := generalCutOutputData_isRegular data wf sa.2 regular false
        have nativeLength : native.steps.length = rest.length := by
          rw [nativeSteps, List.length_map]
        have smaller : rest.length < n := by
          rw [steps, List.length_cons] at length
          omega
        have inside : V ⊆ sa.2ᶜ :=
          proposition1217_state_subset_of_mem tail.chain tail.piece_subset tail.head inRest
        have pieceInside : A ⊆ V := T.piece_subset (V, A) member
        have aIn : a ∈ V := pieceInside memberA
        have aNot : a ∉ sa.2 := Finset.mem_compl.mp (inside aIn)
        let atoms := generalCutOutputAtomEquiv data wf sa.2 false
        let child := atoms.symm ⟨a, by simp [aNot]⟩
        have decoded : (atoms child).val = a := congrArg Subtype.val (atoms.apply_symm_apply _)
        let lift := fun B : Finset data.incidence.Atom =>
          Finset.univ.filter (fun b : fixed.incidence.Atom => (atoms b).val ∈ B)
        have childMember : child ∈ lift A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, decoded.symm ▸ memberA⟩
        have nativeMember : (lift V, lift A) ∈ native.steps := by
          rw [nativeSteps]
          exact List.mem_map.mpr ⟨(V, A), inRest, rfl⟩
        have pulled := section14_fixed_pair_pullback data wf regular sa.2ᶜ V A inside pieceInside shape
        dsimp only at pulled
        rw [compl_compl sa.2] at pulled
        have continuation := ih rest.length smaller fixed fixedWf fixedRegular native
          nativeLength nativeStart nativeShapes (lift V) (lift A) child childMember nativeMember pulled.1
        have nativeCuts : native.steps.map Prod.snd = (rest.map Prod.snd).map lift := by
          rw [nativeSteps, List.map_map, List.map_map]
          rfl
        rw [nativeCuts] at continuation
        let fixedTree := q1217ActualNativeCutSpine fixed fixedWf ((rest.map Prod.snd).map lift)
        let freeTree := CutTree.leaf (generalCutOutputData data wf sa.2 true)
          (generalCutOutputData_wellFormed data wf sa.2 true)
        let tree := CutTree.cut sa.2 freeTree fixedTree
        let terminal := terminalOfOriginalAtom fixedTree child
        have owner : terminalOfOriginalAtom tree a = Sum.inr terminal :=
          (congrArg (terminalOfOriginalAtom tree) decoded.symm).trans
            (owner_fixed sa.2 freeTree fixedTree child)
        dsimp only
        rw [List.map_cons, q1217ActualNativeCutSpine]
        change (terminalData tree (terminalOfOriginalAtom tree a)).incidence.PieceIsThirtyThreeA _ _ ∧ _
        rw [owner]
        refine ⟨continuation.1, continuation.2.1, ?_, ?_⟩
        · intro atom
          change (atoms (terminalAtomSigmaEquiv fixedTree ⟨terminal, atom⟩)).val ∈ A
          exact (Finset.mem_filter.mp (continuation.2.2.1 atom)).2
        · intro d epsilon original support contacts good
          let read := fun state : Definition94Variables d data.incidence => generalCutOutputState data wf sa.2 false
            (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic sa.2 state)
          let childPresentations := generalCutOutputBranchPresentationFamily data wf sa.2 false
            (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic sa.2 original)
          have childContacts : ∀ state ∈ read '' support, ∀ atom,
              state ∈ (childPresentations atom).definition73RegularContactStateSet epsilon := by
            rintro state ⟨old, member, rfl⟩
            exact Section14CurrentFreeContact.fixedReader_regularContact data wf sa.2 d epsilon
              old original childPresentations (contacts old member)
          have childGood := pulled.2 d epsilon original support contacts good
          have terminalGood := continuation.2.2.2 d epsilon childPresentations (read '' support) childContacts childGood
          let childRead := fun state : Definition94Variables d fixed.incidence =>
            terminalState fixedTree d (definition73RestrictFixedPhase d fixed.incidence state.1)
              (definition73RestrictStarPhase d fixed.incidence state.1, state.2) terminal
          let rootRead := fun state : Definition94Variables d data.incidence =>
            terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
              (definition73RestrictStarPhase d data.incidence state.1, state.2) (Sum.inr terminal)
          have readers : childRead ∘ read = rootRead := by
            funext state
            exact (terminal_state_fixed_read data wf sa.2 freeTree fixedTree d state terminal).symm
          have images : childRead '' (read '' support) = rootRead '' support :=
            (Set.image_image childRead read support).trans
              (congrArg (fun f => f '' support) readers)
          change (GoodnessContext.mk epsilon (childRead '' (read '' support))
            (terminalData fixedTree terminal).links (terminalData fixedTree terminal).layers).IsGoodThirtyThreeA _ at terminalGood
          rw [images] at terminalGood
          exact terminalGood

/-- Every original recorded good 33A pair supplies its actual 33A terminal
and goodness on the SAME terminalState image support. -/
theorem section14_tally_pair_terminal
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (shapes : ∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (V A : Finset data.incidence.Atom) (a : data.incidence.Atom) (memberA : a ∈ A)
    (member : (V, A) ∈ T.steps) (shape : data.incidence.PieceIsThirtyThreeA V A) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    let terminal := terminalOfOriginalAtom tree a
    (terminalData tree terminal).incidence.PieceIsThirtyThreeA Finset.univ Finset.univ ∧ (terminalData tree terminal).incidence.IsRegular ∧
      (∀ atom : (terminalData tree terminal).incidence.Atom, terminalAtomSigmaEquiv tree ⟨terminal, atom⟩ ∈ A) ∧
      ∀ (d : ℕ) (epsilon : ℝ) (original : data.incidence.Definition73AtomBranchPresentationFamily)
        (support : Set (Definition94Variables d data.incidence)),
        (∀ state ∈ support, ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon) →
        (GoodnessContext.mk epsilon support data.links data.layers).IsGoodThirtyThreeA
          ((CutComponent.remainderOf data.incidence V).piece A) →
        let read := fun state : Definition94Variables d data.incidence =>
          terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
            (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
        (GoodnessContext.mk epsilon (read '' support) (terminalData tree terminal).links (terminalData tree terminal).layers).IsGoodThirtyThreeA
          ((CutComponent.remainderOf (terminalData tree terminal).incidence Finset.univ).piece Finset.univ) :=
  pair_of_length T.steps.length data wf regular T rfl start shapes V A a memberA member shape

end
end Boltzmann.HardSphere
