module

public import Boltzmann.Estimates.Prop1217ActualNativeCutSpine
public import Boltzmann.Estimates.Prop1217OriginalTallyActualFixed

/-!
# The same original tally constructs an actual tree with allowed leaves

Induct on the length of the given chronological list. Its first free
output has the original first piece's allowed shape. The exact original
tail becomes the actual fixed-output tally through its literal atom map,
and the induction continues on that shorter SAME list. Empty terminal
remainders remain actual leaves with all their edge components intact.
This is a structural tree producer, not a native measure composition law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

private theorem actual_spine_allowed_of_length (n : ℕ) :
    ∀ (data : MoleculeData) (wf : data.WellFormed) (_regular : data.incidence.IsRegular)
      (T : data.incidence.proposition1217Tally), T.steps.length = n → T.start = Finset.univ →
      (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
      q1217ActualAllowedNativeLeaves (q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro data wf regular T length start shapes
    cases steps : T.steps with
    | nil =>
      have empty : (Finset.univ : Finset data.incidence.Atom) = ∅ := by
        have complete := T.complete
        rw [steps, start] at complete
        exact complete
      simpa only [steps, List.map_nil, q1217ActualNativeCutSpine, q1217ActualAllowedNativeLeaves] using
        (Or.inl empty : (Finset.univ : Finset data.incidence.Atom) = ∅ ∨ _)
    | cons sa rest =>
      have head : sa.1 = Finset.univ := (T.head sa (by simp only [steps, List.head?_cons, Option.mem_some_iff])).trans start
      have firstShape : data.incidence.PieceIsTwo Finset.univ sa.2 ∨ data.incidence.PieceIsThree Finset.univ sa.2 ∨
          data.incidence.PieceIsFour Finset.univ sa.2 ∨ data.incidence.PieceIsThirtyThreeA Finset.univ sa.2 := by
        have first := shapes sa (by rw [steps]; exact List.mem_cons_self)
        rwa [head] at first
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
      have continuation := ih rest.length smaller fixed fixedWf fixedRegular native nativeLength nativeStart nativeShapes
      have nativeCuts : native.steps.map Prod.snd =
          (rest.map Prod.snd).map (fun B => Finset.univ.filter (fun a =>
            (generalCutOutputAtomEquiv data wf sa.2 false a).val ∈ B)) := by
        rw [nativeSteps, List.map_map, List.map_map]
        rfl
      rw [nativeCuts] at continuation
      rw [List.map_cons, q1217ActualNativeCutSpine]
      exact ⟨Or.inr (q1217_actual_native_free_allowed_shape data wf regular sa.2 firstShape), continuation⟩

/-- Following the given original complete tally produces the literal
actual cut tree whose every leaf has no atoms or an allowed whole shape.
Its complete terminal-component carrier still includes all empty edges. -/
theorem q1217_actual_tally_native_cut_tree
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (shapes : ∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) :
    q1217ActualAllowedNativeLeaves (q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)) :=
  actual_spine_allowed_of_length T.steps.length data wf regular T rfl start shapes

end Boltzmann.HardSphere
