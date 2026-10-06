module

public import Boltzmann.Estimates.Prop1217ActualNativeCutSpine
public import Boltzmann.Estimates.Prop1217ActualTallyCutOrder
public import Boltzmann.Molecule.ActualTerminalAtomPartition

/-!
# Original tally chronology is the actual terminal chronology

The same chronological selections construct the actual free-leaf/fixed-tail
spine. Disjoint original selected sets retain their order under its literal
atom partition and actual terminal enumeration. Empty components remain in
the enumeration; no independent ordering certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition

noncomputable section

private theorem owner_free {data : MoleculeData} {wf : data.WellFormed}
    (selection : Finset data.incidence.Atom)
    (free : ActualProfileCutTree.CutTree (generalCutOutputData data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true))
    (fixed : ActualProfileCutTree.CutTree (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    (atom : (generalCutOutputData data wf selection true).incidence.Atom) :
    terminalOfOriginalAtom (.cut selection free fixed)
      (generalCutOutputAtomEquiv data wf selection true atom).val =
        Sum.inl (terminalOfOriginalAtom free atom) := by
  obtain ⟨⟨terminal, localAtom⟩, rfl⟩ := (terminalAtomSigmaEquiv free).surjective atom
  rw [terminalOfOriginalAtom_sigma]
  exact terminalOfOriginalAtom_sigma (.cut selection free fixed) (Sum.inl terminal) localAtom

private theorem owner_fixed {data : MoleculeData} {wf : data.WellFormed}
    (selection : Finset data.incidence.Atom)
    (free : ActualProfileCutTree.CutTree (generalCutOutputData data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true))
    (fixed : ActualProfileCutTree.CutTree (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    (atom : (generalCutOutputData data wf selection false).incidence.Atom) :
    terminalOfOriginalAtom (.cut selection free fixed)
      (generalCutOutputAtomEquiv data wf selection false atom).val =
        Sum.inr (terminalOfOriginalAtom fixed atom) := by
  obtain ⟨⟨terminal, localAtom⟩, rfl⟩ := (terminalAtomSigmaEquiv fixed).surjective atom
  rw [terminalOfOriginalAtom_sigma]
  exact terminalOfOriginalAtom_sigma (.cut selection free fixed) (Sum.inr terminal) localAtom

private theorem spine_order_of_length (length : ℕ) :
    ∀ (data : MoleculeData) (wf : data.WellFormed)
      (cuts : List (Finset data.incidence.Atom)), cuts.length = length →
      cuts.Pairwise Disjoint → ∀ (i j : ℕ) (A B : Finset data.incidence.Atom),
      cuts[i]? = some A → cuts[j]? = some B → i < j →
      ∀ (a b : data.incidence.Atom), a ∈ A → b ∈ B →
      let tree := q1217ActualNativeCutSpine data wf cuts
      terminalEquivFin tree (terminalOfOriginalAtom tree a) <
        terminalEquivFin tree (terminalOfOriginalAtom tree b) := by
  induction length using Nat.strong_induction_on with
  | h length ih =>
    intro data wf cuts size disjoint i j A B first second before a b inA inB
    cases cuts with
    | nil => simp at first
    | cons head rest =>
      obtain ⟨apartHead, apartTail⟩ := List.pairwise_cons.mp disjoint
      have smaller : rest.length < length := by simp only [List.length_cons] at size; omega
      cases j with
      | zero => omega
      | succ j =>
        have secondTail : rest[j]? = some B := by simpa using second
        have bNot : b ∉ head := by
          intro member
          exact Finset.disjoint_left.mp
            (apartHead B (List.mem_of_getElem? secondTail)) member inB
        let F := generalCutOutputData data wf head false
        let wfF := generalCutOutputData_wellFormed data wf head false
        let pulled := fun C : Finset data.incidence.Atom =>
          Finset.univ.filter (fun x : F.incidence.Atom =>
            (generalCutOutputAtomEquiv data wf head false x).val ∈ C)
        let fixed := q1217ActualNativeCutSpine F wfF (rest.map pulled)
        let free := ActualProfileCutTree.CutTree.leaf
          (generalCutOutputData data wf head true) (generalCutOutputData_wellFormed data wf head true)
        let bF := (generalCutOutputAtomEquiv data wf head false).symm ⟨b, by simp [bNot]⟩
        have bRead : (generalCutOutputAtomEquiv data wf head false bF).val = b :=
          congrArg Subtype.val ((generalCutOutputAtomEquiv data wf head false).apply_symm_apply _)
        have bOwner : terminalOfOriginalAtom (.cut head free fixed) b =
            Sum.inr (terminalOfOriginalAtom fixed bF) := by
          rw [← bRead]
          exact owner_fixed head free fixed bF
        dsimp only
        rw [q1217ActualNativeCutSpine]
        change terminalEquivFin (.cut head free fixed)
            (terminalOfOriginalAtom (.cut head free fixed) a) <
          terminalEquivFin (.cut head free fixed) (terminalOfOriginalAtom (.cut head free fixed) b)
        rw [bOwner]
        cases i with
        | zero =>
            have headEq : head = A := by simpa using first
            have aIn : a ∈ head := headEq ▸ inA
            let aF := (generalCutOutputAtomEquiv data wf head true).symm ⟨a, by simp [aIn]⟩
            have aRead : (generalCutOutputAtomEquiv data wf head true aF).val = a :=
              congrArg Subtype.val ((generalCutOutputAtomEquiv data wf head true).apply_symm_apply _)
            have aOwner : terminalOfOriginalAtom (.cut head free fixed) a =
                Sum.inl (terminalOfOriginalAtom free aF) := by
              rw [← aRead]
              exact owner_free head free fixed aF
            rw [aOwner]
            exact free_before_fixed head free fixed _ _
        | succ i =>
            have firstTail : rest[i]? = some A := by simpa using first
            have aNot : a ∉ head := by
              intro member
              exact Finset.disjoint_left.mp
                (apartHead A (List.mem_of_getElem? firstTail)) member inA
            let aF := (generalCutOutputAtomEquiv data wf head false).symm ⟨a, by simp [aNot]⟩
            have aRead : (generalCutOutputAtomEquiv data wf head false aF).val = a :=
              congrArg Subtype.val ((generalCutOutputAtomEquiv data wf head false).apply_symm_apply _)
            have aOwner : terminalOfOriginalAtom (.cut head free fixed) a =
                Sum.inr (terminalOfOriginalAtom fixed aF) := by
              rw [← aRead]
              exact owner_fixed head free fixed aF
            rw [aOwner]
            have pulledApart : (rest.map pulled).Pairwise Disjoint := by
              apply List.pairwise_map.mpr
              apply apartTail.imp
              intro C E split
              apply Finset.disjoint_left.mpr
              intro x firstMember secondMember
              exact Finset.disjoint_left.mp split
                (Finset.mem_filter.mp firstMember).2 (Finset.mem_filter.mp secondMember).2
            have next := ih rest.length smaller F wfF (rest.map pulled)
              (List.length_map ..) pulledApart i j (pulled A) (pulled B)
              (by rw [List.getElem?_map, firstTail]; rfl)
              (by rw [List.getElem?_map, secondTail]; rfl)
              (by omega) aF bF
              (by apply Finset.mem_filter.mpr; exact ⟨Finset.mem_univ _, aRead ▸ inA⟩)
              (by apply Finset.mem_filter.mpr; exact ⟨Finset.mem_univ _, bRead ▸ inB⟩)
            change terminalCount free + (terminalEquivFin fixed (terminalOfOriginalAtom fixed aF)).val <
              terminalCount free + (terminalEquivFin fixed (terminalOfOriginalAtom fixed bF)).val
            exact Nat.add_lt_add_left next _

/-- Earlier recorded original atoms belong to strictly earlier ACTUAL
terminal components of the SAME constructed tally spine. No shape or
terminal-order hypothesis is substituted for the original tally. -/
theorem q1217_actual_tally_native_terminal_order
    (data : MoleculeData) (wf : data.WellFormed) (T : data.incidence.proposition1217Tally)
    (i j : ℕ) (sa sb : Finset data.incidence.Atom × Finset data.incidence.Atom)
    (first : T.steps[i]? = some sa) (second : T.steps[j]? = some sb) (before : i < j)
    (a b : data.incidence.Atom) (inA : a ∈ sa.2) (inB : b ∈ sb.2) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    terminalEquivFin tree (terminalOfOriginalAtom tree a) <
      terminalEquivFin tree (terminalOfOriginalAtom tree b) := by
  apply spine_order_of_length (T.steps.map Prod.snd).length data wf
    (T.steps.map Prod.snd) rfl
  · exact List.pairwise_map.mpr (q1217_run_pairwise_disjoint T.toproposition1217Run)
  · rw [List.getElem?_map, first]
    rfl
  · rw [List.getElem?_map, second]
    rfl
  · exact before
  · exact inA
  · exact inB

end

end Boltzmann.HardSphere
