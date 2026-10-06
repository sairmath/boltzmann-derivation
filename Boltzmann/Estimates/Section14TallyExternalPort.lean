module

public import Boltzmann.Estimates.Section14TallyThreeTerminal
public import Boltzmann.Molecule.Section14FixedExternalPortPullback
public import Boltzmann.Molecule.Section14FreeTerminalExternalPort

/-!
# The original external port is admissible at the SAME tally terminal

The original Three's nonfixed, nonserial port is retained through each
actual fixed cut and then its actual free terminal. The native exclusion
is derived from the original remaining state, not assumed for the gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open Section14TerminalWitnessReadback
noncomputable section

private abbrev ValidPort (M : RawIncidence) (V : Finset M.Atom) (q : M.Port) : Prop :=
  M.portForm V q ≠ .nonemptyEnd .fixed ∧
    ∀ p : M.Port, M.portAtom p = M.portAtom q →
      M.portForm V p = .nonemptyEnd .fixed →
      M.atomKind (M.portAtom q) = .O → ¬ M.SerialPortsAt q p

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

private theorem owner_free {data : MoleculeData} {wf : data.WellFormed}
    (selection : Finset data.incidence.Atom)
    (free : CutTree (generalCutOutputData data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true))
    (fixed : CutTree (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    (atom : (generalCutOutputData data wf selection true).incidence.Atom) :
    terminalOfOriginalAtom (.cut selection free fixed)
      (generalCutOutputAtomEquiv data wf selection true atom).val =
        Sum.inl (terminalOfOriginalAtom free atom) := by
  obtain ⟨⟨terminal, localAtom⟩, rfl⟩ := (terminalAtomSigmaEquiv free).surjective atom
  rw [terminalOfOriginalAtom_sigma]
  exact terminalOfOriginalAtom_sigma (.cut selection free fixed) (Sum.inl terminal) localAtom

private theorem external_of_length (n : ℕ) :
    ∀ (data : MoleculeData) (wf : data.WellFormed) (_regular : data.incidence.IsRegular)
      (T : data.incidence.proposition1217Tally), T.steps.length = n → T.start = Finset.univ →
      (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
      ∀ (V : Finset data.incidence.Atom) (a : data.incidence.Atom),
        (V, {a}) ∈ T.steps → data.incidence.PieceIsThree V {a} →
        let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
        let terminal := terminalOfOriginalAtom tree a
        ∀ q : (terminalData tree terminal).incidence.Port,
          ValidPort data.incidence V (originalPort tree terminal q) →
          ValidPort (terminalData tree terminal).incidence Finset.univ q := by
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
        let free := CutTree.leaf (generalCutOutputData data wf {a} true)
          (generalCutOutputData_wellFormed data wf {a} true)
        let fixed := q1217ActualNativeCutSpine (generalCutOutputData data wf {a} false)
          (generalCutOutputData_wellFormed data wf {a} false)
          ((rest.map Prod.snd).map (fun B => Finset.univ.filter (fun b =>
            (generalCutOutputAtomEquiv data wf {a} false b).val ∈ B)))
        let tree := CutTree.cut {a} free fixed
        let atoms := generalCutOutputAtomEquiv data wf {a} true
        let child := atoms.symm ⟨a, by simp⟩
        have decoded : (atoms child).val = a := congrArg Subtype.val (atoms.apply_symm_apply _)
        have owner : terminalOfOriginalAtom tree a = Sum.inl (terminalOfOriginalAtom free child) :=
          (congrArg (terminalOfOriginalAtom tree) decoded.symm).trans (owner_free {a} free fixed child)
        dsimp only
        rw [List.map_cons, q1217ActualNativeCutSpine]
        change ∀ q : (terminalData tree (terminalOfOriginalAtom tree a)).incidence.Port,
          ValidPort data.incidence V (originalPort tree (terminalOfOriginalAtom tree a) q) → _
        rw [owner]
        intro q valid
        have validWhole : ValidPort data.incidence Finset.univ
            (originalPort tree (Sum.inl (terminalOfOriginalAtom free child)) q) := head ▸ valid
        exact free_terminal_external_port data wf {a} fixed (terminalOfOriginalAtom free child) q
          validWhole.1 validWhole.2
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
        have terminalShape := section14_tally_three_terminal fixed fixedWf fixedRegular native
          nativeStart nativeShapes (lift V) child nativeMember nativeThree
        have nativeCuts : native.steps.map Prod.snd = (rest.map Prod.snd).map lift := by
          rw [nativeSteps, List.map_map, List.map_map]
          rfl
        rw [nativeCuts] at continuation terminalShape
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
        change ∀ q : (terminalData tree (terminalOfOriginalAtom tree a)).incidence.Port,
          ValidPort data.incidence V (originalPort tree (terminalOfOriginalAtom tree a) q) → _
        rw [owner]
        intro q valid
        let ports := generalCutOutputPortEquiv data wf sa.2 false
        let nativePort := originalPort fixedTree terminal q
        have nativeOwner : fixed.incidence.portAtom nativePort = child :=
          (originalPort_atom fixedTree terminal q).trans
            (terminalShape.2.2 ((terminalData fixedTree terminal).incidence.portAtom q))
        have originalOwner : data.incidence.portAtom (ports nativePort).val = a :=
          ((p1218_actual_output_literal_decoders data wf sa.2 false).2.1 nativePort).trans
            ((congrArg (fun b => (atoms b).val) nativeOwner).trans decoded)
        have degree : data.incidence.degreeIn V a = 3 := by
          rw [← data.incidence.pieceDegree_singleton wf.linePathWellFormed regular]
          obtain ⟨b, one, degree⟩ := shape
          have equal : b = a := (Finset.singleton_inj.mp one).symm
          simpa only [equal] using degree
        have pull := section14_fixed_external_port_pullback data wf regular sa.2ᶜ V inside
        dsimp only at pull
        rw [compl_compl sa.2] at pull
        have nativeValid : ValidPort fixed.incidence (lift V) nativePort := by
          apply pull nativePort
          · change data.incidence.portAtom (ports nativePort).val ∈ V
            exact originalOwner.symm ▸ aIn
          · change data.incidence.degreeIn V (data.incidence.portAtom (ports nativePort).val) = 3
            exact originalOwner.symm ▸ degree
          · exact valid.1
          · exact valid.2
        exact continuation q nativeValid

/-- The same recorded Three's original port exclusions imply the actual
terminal exclusions required by the external near-position gain. -/
theorem section14_tally_external_port
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (shapes : ∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (V : Finset data.incidence.Atom) (a : data.incidence.Atom)
    (member : (V, {a}) ∈ T.steps) (shape : data.incidence.PieceIsThree V {a}) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    let terminal := terminalOfOriginalAtom tree a
    let N := (terminalData tree terminal).incidence
    ∀ q : N.Port,
      data.incidence.portForm V (originalPort tree terminal q) ≠ .nonemptyEnd .fixed →
      (∀ f : data.incidence.Port,
        data.incidence.portAtom f = data.incidence.portAtom (originalPort tree terminal q) →
        data.incidence.portForm V f = .nonemptyEnd .fixed →
        data.incidence.atomKind (data.incidence.portAtom (originalPort tree terminal q)) = .O →
          ¬ data.incidence.SerialPortsAt (originalPort tree terminal q) f) →
      N.portForm Finset.univ q ≠ .nonemptyEnd .fixed ∧
      ∀ p : N.Port, N.portAtom p = N.portAtom q →
        N.portForm Finset.univ p = .nonemptyEnd .fixed →
        N.atomKind (N.portAtom q) = .O → ¬ N.SerialPortsAt q p := by
  intro tree terminal N q free nonserial
  exact external_of_length T.steps.length data wf regular T rfl start shapes V a member shape q ⟨free, nonserial⟩

end
end Boltzmann.HardSphere
