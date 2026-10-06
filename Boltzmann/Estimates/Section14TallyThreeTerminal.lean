module

public import Boltzmann.Estimates.Section14SelectedThreeTerminal
public import Boltzmann.Estimates.Section14FixedThreePullback
public import Boltzmann.Estimates.Prop1217ActualTallyNativeCutTree

/-!
# Each recorded original Three gives its actual Three terminal

Follow the SAME complete tally through the literal actual fixed outputs.
At the selected step the actual free component retains its Three shape;
the original atom decoder is preserved through every earlier fixed cut.
This supplies the native shape required by the Section 14 position gains.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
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

private theorem three_of_length (n : ℕ) :
    ∀ (data : MoleculeData) (wf : data.WellFormed) (_regular : data.incidence.IsRegular)
      (T : data.incidence.proposition1217Tally), T.steps.length = n → T.start = Finset.univ →
      (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
      ∀ (V : Finset data.incidence.Atom) (a : data.incidence.Atom),
        (V, {a}) ∈ T.steps → data.incidence.PieceIsThree V {a} →
        let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
        let terminal := terminalOfOriginalAtom tree a
        (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ ∧
          (terminalData tree terminal).incidence.IsRegular ∧
          ∀ atom : (terminalData tree terminal).incidence.Atom,
            terminalAtomSigmaEquiv tree ⟨terminal, atom⟩ = a := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro data wf regular T length start shapes V a member shape
    cases steps : T.steps with
    | nil => simp only [steps, List.not_mem_nil] at member
    | cons sa rest =>
      have head : sa.1 = Finset.univ :=
        (T.head sa (by simp only [steps, List.head?_cons, Option.mem_some_iff])).trans start
      have member' : (V, {a}) ∈ sa :: rest := steps ▸ member
      rcases List.mem_cons.mp member' with equal | inRest
      · subst sa
        have whole : data.incidence.PieceIsThree Finset.univ {a} := head ▸ shape
        dsimp only
        rw [List.map_cons, q1217ActualNativeCutSpine]
        exact section14_selected_three_terminal data wf regular a whole
            (q1217ActualNativeCutSpine (generalCutOutputData data wf {a} false)
              (generalCutOutputData_wellFormed data wf {a} false)
              ((rest.map Prod.snd).map (fun B => Finset.univ.filter (fun b =>
                (generalCutOutputAtomEquiv data wf {a} false b).val ∈ B))))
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
        have aIn : a ∈ V := T.piece_subset (V, {a}) member (Finset.mem_singleton_self _)
        have aNot : a ∉ sa.2 := Finset.mem_compl.mp (inside aIn)
        let atoms := generalCutOutputAtomEquiv data wf sa.2 false
        let child := atoms.symm ⟨a, by simp [aNot]⟩
        have decoded : (atoms child).val = a := congrArg Subtype.val (atoms.apply_symm_apply _)
        let lift := fun A : Finset data.incidence.Atom =>
          Finset.univ.filter (fun b : fixed.incidence.Atom => (atoms b).val ∈ A)
        have singleton : lift {a} = {child} := by
          ext b
          simp only [lift, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro same
            apply atoms.injective
            exact Subtype.ext (same.trans decoded.symm)
          · intro same
            subst b
            exact decoded
        have nativeMember : (lift V, {child}) ∈ native.steps := by
          rw [nativeSteps]
          apply List.mem_map.mpr
          exact ⟨(V, {a}), inRest, Prod.ext rfl singleton⟩
        have nativeThree : fixed.incidence.PieceIsThree (lift V) {child} := by
          have pull := section14_fixed_three_pullback data wf regular sa.2ᶜ V inside
          dsimp only at pull
          rw [compl_compl sa.2] at pull
          apply pull child
          · change (atoms child).val ∈ V
            exact decoded.symm ▸ aIn
          · change data.incidence.PieceIsThree V {(atoms child).val}
            exact decoded.symm ▸ shape
        have continuation := ih rest.length smaller fixed fixedWf fixedRegular native
          nativeLength nativeStart nativeShapes (lift V) child nativeMember nativeThree
        have nativeCuts : native.steps.map Prod.snd = (rest.map Prod.snd).map lift := by
          rw [nativeSteps, List.map_map, List.map_map]
          rfl
        rw [nativeCuts] at continuation
        let fixedTree := q1217ActualNativeCutSpine fixed fixedWf ((rest.map Prod.snd).map lift)
        let freeTree := CutTree.leaf (generalCutOutputData data wf sa.2 true)
          (generalCutOutputData_wellFormed data wf sa.2 true)
        have owner : terminalOfOriginalAtom (.cut sa.2 freeTree fixedTree) a =
            Sum.inr (terminalOfOriginalAtom fixedTree child) :=
          (congrArg (terminalOfOriginalAtom (.cut sa.2 freeTree fixedTree)) decoded.symm).trans
            (owner_fixed sa.2 freeTree fixedTree child)
        dsimp only
        rw [List.map_cons, q1217ActualNativeCutSpine]
        change (terminalData (.cut sa.2 freeTree fixedTree)
          (terminalOfOriginalAtom (.cut sa.2 freeTree fixedTree) a)).incidence.PieceIsThree _ _ ∧ _
        rw [owner]
        refine ⟨continuation.1, continuation.2.1, ?_⟩
        intro atom
        change (atoms (terminalAtomSigmaEquiv fixedTree
          ⟨terminalOfOriginalAtom fixedTree child, atom⟩)).val = a
        rw [continuation.2.2 atom]
        exact decoded

/-- Every original singleton Three in the complete allowed tally owns the
actual Three terminal with precisely its original atom label. -/
theorem section14_tally_three_terminal
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (shapes : ∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (V : Finset data.incidence.Atom) (a : data.incidence.Atom)
    (member : (V, {a}) ∈ T.steps) (shape : data.incidence.PieceIsThree V {a}) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    let terminal := terminalOfOriginalAtom tree a
    (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ ∧
      (terminalData tree terminal).incidence.IsRegular ∧
      ∀ atom : (terminalData tree terminal).incidence.Atom,
        terminalAtomSigmaEquiv tree ⟨terminal, atom⟩ = a :=
  three_of_length T.steps.length data wf regular T rfl start shapes V a member shape

end
end Boltzmann.HardSphere
