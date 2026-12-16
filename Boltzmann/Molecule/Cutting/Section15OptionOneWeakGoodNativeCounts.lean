module

public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakGoodCounts
public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakGoodReadRun

/-!
# Chronological weak-good counts in the same actual reader list

Source: Proposition 15.10(1), sufficient weak alternatives of (9.46).
Only empty UP control records are removed. The retained output index has
exactly the retained original prefix; witnesses never use a later output.
The counting injection uses the proved disjoint original cuts, not output
shape uniqueness or a supplied good-output count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- A retained index has exactly the filtered chronological prefix. -/
theorem section15_filter_index {α : Type*} (p : α → Bool) (records : List α)
    (i : Fin records.length) (retained : p (records.get i) = true) :
    ∃ j : Fin (records.filter p).length,
      (records.filter p).get j = records.get i ∧
      (records.filter p).take j.val = (records.take i.val).filter p := by
  induction records with
  | nil => exact Fin.elim0 i
  | cons head tail ih =>
    obtain ⟨n, hn⟩ := i
    cases n with
    | zero =>
      have selected : p head = true := retained
      refine ⟨⟨0, by simp [selected]⟩, ?_, ?_⟩ <;> simp [selected]
    | succ n =>
      have hn' : n < tail.length := Nat.lt_of_succ_lt_succ hn
      obtain ⟨j, equal, earlierEq⟩ := ih ⟨n, hn'⟩ retained
      by_cases selected : p head = true
      · refine ⟨⟨j.val + 1, by simp [selected]⟩, ?_, ?_⟩
        · simpa [selected] using equal
        · simpa [selected] using congrArg (List.cons head) earlierEq
      · have rejected : p head = false := Bool.eq_false_iff.mpr selected
        refine ⟨⟨j.val, by simp [rejected]⟩, ?_, ?_⟩
        · simpa [rejected] using equal
        · simpa [rejected] using earlierEq

/-- Empty bookkeeping cannot supply the earlier-atom witness. -/
theorem Section15WeakGoodThree.filter_prior
    {d : ℕ} {epsilon : ℝ} {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior : List (Finset M.Atom × Finset M.Atom)} {S : Finset M.Atom} {a : M.Atom}
    (good : M.Section15WeakGoodThree d epsilon support prior S a) :
    M.Section15WeakGoodThree d epsilon support
      (prior.filter fun entry => decide (entry.2 ≠ ∅)) S a := by
  obtain ⟨shape, kind, fixed, velocity | time⟩ := good
  · exact ⟨shape, kind, fixed, Or.inl velocity⟩
  · obtain ⟨entry, member, b, inside, rest⟩ := time
    have nonempty : entry.2 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨b, inside⟩
    exact ⟨shape, kind, fixed, Or.inr ⟨entry,
      List.mem_filter.mpr ⟨member, decide_eq_true nonempty⟩, b, inside, rest⟩⟩

def section15NativeWeakGoodIndices (M : RawIncidence) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (outputs : List (ToyCutReadOutput M d)) : Finset (Fin outputs.length) :=
  Finset.univ.filter fun i => M.Section15NativeWeakGoodThree d epsilon support
    (outputs.take i.val) (outputs.get i)

/-- Original good positions inject into the exact decorated actual output
positions, with their actual earlier-reader prefix. -/
theorem section15_native_weak_good_card_le
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (d : ℕ) (epsilon : ℝ) (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (records : List (Finset M.Atom × Finset M.Atom))
    (outputs : List (ToyCutReadOutput M d))
    (disjoint : records.Pairwise (fun first second => Disjoint first.2 second.2))
    (paired : List.Forall₂ (fun output entry => Nonempty (M.Section15WeakReadPiece d entry output))
      outputs (records.filter fun entry => decide (entry.2 ≠ ∅))) :
    (M.section15OptionOneWeakGoodIndices d epsilon support records).card ≤
      (M.section15NativeWeakGoodIndices d epsilon support outputs).card := by
  let sourceGood := M.section15OptionOneWeakGoodIndices d epsilon support records
  let targetGood := M.section15NativeWeakGoodIndices d epsilon support outputs
  let filtered := records.filter fun entry => decide (entry.2 ≠ ∅)
  have existsTarget (i : {i : Fin records.length // i ∈ sourceGood}) :
      ∃ j : Fin outputs.length, j ∈ targetGood ∧
        filtered.get ⟨j.val, paired.length_eq ▸ j.isLt⟩ = records.get i.val := by
    obtain ⟨a, singleton, good⟩ := (Finset.mem_filter.mp i.property).2
    have retained : decide ((records.get i.val).2 ≠ ∅) = true := by
      rw [singleton]
      exact decide_eq_true (Finset.singleton_nonempty a).ne_empty
    obtain ⟨j, same, earlierEq⟩ := section15_filter_index
      (fun entry : Finset M.Atom × Finset M.Atom => decide (entry.2 ≠ ∅)) records i.val retained
    let target : Fin outputs.length := ⟨j.val, paired.length_eq.symm ▸ j.isLt⟩
    have head := paired.get target.isLt j.isLt
    rw [same] at head
    obtain ⟨certificate⟩ := head
    have previous := List.forall₂_take j.val paired
    rw [earlierEq] at previous
    have native := certificate.native_weakGoodThree path allC previous singleton good.filter_prior
    exact ⟨target, Finset.mem_filter.mpr ⟨Finset.mem_univ _, native⟩, same⟩
  let assign (i : {i : Fin records.length // i ∈ sourceGood}) : Fin outputs.length :=
    Classical.choose (existsTarget i)
  have injective : Function.Injective assign := by
    intro i j equal
    have same : records.get i.val = records.get j.val := by
      have first := (Classical.choose_spec (existsTarget i)).2
      have second := (Classical.choose_spec (existsTarget j)).2
      have valueEqual : (Classical.choose (existsTarget i)).val =
          (Classical.choose (existsTarget j)).val := congrArg Fin.val equal
      exact first.symm.trans ((congrArg filtered.get (Fin.ext valueEqual)).trans second)
    obtain ⟨a, singleton, _⟩ := (Finset.mem_filter.mp i.property).2
    have first : a ∈ (records.get i.val).2 := singleton.symm ▸ Finset.mem_singleton_self a
    exact Subtype.ext (M.section15OptionOne_index_unique disjoint first (same ▸ first))
  calc
    sourceGood.card = sourceGood.attach.card := Finset.card_attach.symm
    _ = (sourceGood.attach.image assign).card := (Finset.card_image_of_injective _ injective).symm
    _ ≤ targetGood.card := Finset.card_le_card (by
      intro j member
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp member
      exact (Classical.choose_spec (existsTarget i)).1)

end
end Boltzmann.Molecule.RawIncidence
