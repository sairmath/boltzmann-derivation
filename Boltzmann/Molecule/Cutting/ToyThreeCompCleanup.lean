module

public import Boltzmann.Molecule.Cutting.ToyThreeCompOne
public import Boltzmann.Molecule.Cutting.ToyComponentCarriers

/-!
# Section 11: finite cleanup of the one-mark components

Whole-component paths and actual port degrees identify the retained carrier.
The cleanup executes the one-mark UP sweep repeatedly, with strictly fewer
remaining atoms at each repetition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Retention is determined by the actual marked atoms in the displayed atom's component. -/
theorem toy_mem_retained_atoms (M : RawIncidence) (S : Finset M.Atom) (n : M.AtomIn S) :
    n.1 ∈ M.toyThreeRetainedAtoms S ↔
      2 ≤ (M.toyBondComponentAtoms S (M.atomBondComponent S n) ∩ M.toyDegreeThreeAtoms S).card := by
  rw [toyThreeRetainedAtoms, M.mem_toySelectedComponentAtoms, M.mem_toyThreeRetainedComponents]

/-- Removing an entire component leaves its complement closed under source neighbors. -/
theorem toy_component_complement_closed (M : RawIncidence) (S : Finset M.Atom)
    (c : M.BondComponent S) {a b : M.Atom}
    (ha : a ∈ S \ M.toyBondComponentAtoms S c) (hb : b ∈ S) (hab : M.BondAdjacent a b) :
    b ∈ S \ M.toyBondComponentAtoms S c := by
  refine Finset.mem_sdiff.mpr ⟨hb, ?_⟩
  intro hbC
  exact (Finset.mem_sdiff.mp ha).2
    (M.toyBondComponentAtoms_closed S c hbC (Finset.mem_sdiff.mp ha).1 (M.bondAdjacent_symm hab))

/-- Every surviving component keeps exactly its original marked atom set. -/
theorem toy_component_marks_after_remove_component (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (S : Finset M.Atom) (c : M.BondComponent S)
    (n : M.AtomIn (S \ M.toyBondComponentAtoms S c)) :
    M.toyBondComponentAtoms (S \ M.toyBondComponentAtoms S c)
        (M.atomBondComponent _ n) ∩ M.toyDegreeThreeAtoms (S \ M.toyBondComponentAtoms S c) =
      M.toyBondComponentAtoms S (M.atomBondComponent S ⟨n.1, Finset.sdiff_subset n.2⟩) ∩
        M.toyDegreeThreeAtoms S := by
  have hcarrier := M.toyBondComponentAtoms_restrict_closed Finset.sdiff_subset
    (fun _ ha _ hb hab => M.toy_component_complement_closed S c ha hb hab) n
  ext a
  by_cases ha : a ∈ M.toyBondComponentAtoms (S \ M.toyBondComponentAtoms S c)
      (M.atomBondComponent _ n)
  · have haT := M.toyBondComponentAtoms_subset _ _ ha
    have haS := Finset.sdiff_subset haT
    have heq := M.toy_degree_after_remove_component hpath hC S c haT
    have ha' := hcarrier ▸ ha
    simp only [Finset.mem_inter, mem_toyDegreeThreeAtoms, ha, ha', haT, haS, heq, true_and]
  · have ha' : a ∉ M.toyBondComponentAtoms S
        (M.atomBondComponent S ⟨n.1, Finset.sdiff_subset n.2⟩) := hcarrier ▸ ha
    simp only [Finset.mem_inter, ha, ha', false_and]

/-- An actual one-mark component deletion preserves the whole retained carrier. -/
theorem toy_retained_atoms_remove_one_component (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (S : Finset M.Atom) (c : M.BondComponent S)
    (hone : (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card = 1) :
    M.toyThreeRetainedAtoms (S \ M.toyBondComponentAtoms S c) = M.toyThreeRetainedAtoms S := by
  ext n
  by_cases hn : n ∈ S \ M.toyBondComponentAtoms S c
  · rw [M.toy_mem_retained_atoms _ ⟨n, hn⟩,
      M.toy_mem_retained_atoms _ ⟨n, Finset.sdiff_subset hn⟩,
      M.toy_component_marks_after_remove_component hpath hC S c ⟨n, hn⟩]
  · have hnL : n ∉ M.toyThreeRetainedAtoms (S \ M.toyBondComponentAtoms S c) :=
      fun h => hn (M.toySelectedComponentAtoms_subset _ _ h)
    have hnR : n ∉ M.toyThreeRetainedAtoms S := by
      intro h
      have hnS := M.toySelectedComponentAtoms_subset _ _ h
      have hnA : n ∈ M.toyBondComponentAtoms S c := by
        by_contra hnA
        exact hn (Finset.mem_sdiff.mpr ⟨hnS, hnA⟩)
      have hclass := (M.toy_mem_bondComponentAtoms S c ⟨n, hnS⟩).mp hnA
      have hkeep := (M.toy_mem_retained_atoms S ⟨n, hnS⟩).mp h
      rw [hclass, hone] at hkeep
      omega
    simp only [hnL, hnR]

/-- Positive marked counts in all components survive deletion of one full component. -/
theorem toy_component_positive_after_remove_component (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (S : Finset M.Atom) (c : M.BondComponent S)
    (hpositive : ∀ d : M.BondComponent S,
      0 < (M.toyBondComponentAtoms S d ∩ M.toyDegreeThreeAtoms S).card) :
    ∀ d : M.BondComponent (S \ M.toyBondComponentAtoms S c),
      0 < (M.toyBondComponentAtoms (S \ M.toyBondComponentAtoms S c) d ∩
        M.toyDegreeThreeAtoms (S \ M.toyBondComponentAtoms S c)).card := by
  intro d
  induction d using Quotient.inductionOn with
  | _ n =>
      change 0 < (M.toyBondComponentAtoms (S \ M.toyBondComponentAtoms S c)
        (M.atomBondComponent _ n) ∩ M.toyDegreeThreeAtoms (S \ M.toyBondComponentAtoms S c)).card
      rw [M.toy_component_marks_after_remove_component hpath hC S c n]
      exact hpositive _

/-- With positive component mark counts, absence of one-mark components
means that the retained atom carrier is the entire current carrier. -/
theorem toy_retained_atoms_eq_of_no_one (M : RawIncidence) (S : Finset M.Atom)
    (hpositive : ∀ c : M.BondComponent S,
      0 < (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card)
    (hnoOne : ∀ c : M.BondComponent S,
      (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card ≠ 1) :
    M.toyThreeRetainedAtoms S = S := by
  apply Finset.Subset.antisymm (M.toySelectedComponentAtoms_subset _ _) _
  intro n hn
  apply (M.toy_mem_retained_atoms S ⟨n, hn⟩).mpr
  have hp := hpositive (M.atomBondComponent S ⟨n, hn⟩)
  have hn := hnoOne (M.atomBondComponent S ⟨n, hn⟩)
  omega

/-- Definition 11.17(5) removes every one-mark component by actual legal
UP sweeps. The final carrier is exactly the union of the original components
with at least two marked atoms. -/
theorem toyThreeComp_cleanup_ones_exists (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    (st : ToyThreeCompState M) (hstage : st.stage = .cleanup) (hfocus : st.up.focus = ∅)
    (hnoTop : M.NoCTopFixedEndIn st.up.remaining st.up.remaining)
    (hforest : (M.bondSimpleGraph st.up.remaining).IsAcyclic)
    (hdegree : ∀ n ∈ st.up.remaining,
      M.degreeIn st.up.remaining n = 3 ∨ M.degreeIn st.up.remaining n = 4)
    (hpositive : ∀ c : M.BondComponent st.up.remaining,
      0 < (M.toyBondComponentAtoms st.up.remaining c ∩ M.toyDegreeThreeAtoms st.up.remaining).card) :
    ∃ steps fin, M.ToyThreeCompRun st steps fin ∧
      fin.up.remaining = M.toyThreeRetainedAtoms st.up.remaining ∧
      fin.stage = .cleanup ∧ fin.up.focus = ∅ ∧
      M.NoCTopFixedEndIn fin.up.remaining fin.up.remaining ∧
      (∀ n ∈ fin.up.remaining, M.degreeIn fin.up.remaining n = 3 ∨ M.degreeIn fin.up.remaining n = 4) ∧
      (∀ c : M.BondComponent fin.up.remaining,
        2 ≤ (M.toyBondComponentAtoms fin.up.remaining c ∩ M.toyDegreeThreeAtoms fin.up.remaining).card) ∧
      (∀ entry ∈ steps, entry.2.Nonempty → M.PieceIsElementary entry.1.up.remaining entry.2) ∧
      M.toyUpCount M.PieceIsFour (steps.map fun e => (e.1.up, e.2)) = 0 := by
  classical
  generalize hk : st.up.remaining.card = k
  induction k using Nat.strong_induction_on generalizing st with
  | h k ih =>
      by_cases hone : ∃ c : M.BondComponent st.up.remaining,
          (M.toyBondComponentAtoms st.up.remaining c ∩ M.toyDegreeThreeAtoms st.up.remaining).card = 1
      · obtain ⟨c, hc⟩ := hone
        obtain ⟨first, mid, hfirst, hrem, hmidStage, hmidFocus, hmidTop, hmidDeg, hfirstElem, hfirstFour⟩ :=
          M.toyThreeComp_remove_one_component_exists hpath hacyclic hC htop hbottom h104 hconn
            st hstage hfocus hnoTop hforest hdegree c hc
        have hsub : mid.up.remaining ⊆ st.up.remaining := hrem ▸ Finset.sdiff_subset
        have hlt : mid.up.remaining.card < k := by
          obtain ⟨n, hn⟩ := Finset.card_pos.mp (show
            0 < (M.toyBondComponentAtoms st.up.remaining c ∩ M.toyDegreeThreeAtoms st.up.remaining).card by omega)
          have hnS := M.toyBondComponentAtoms_subset _ _ (Finset.mem_inter.mp hn).1
          have hnmid : n ∉ mid.up.remaining := by
            rw [hrem]
            exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hn).1
          rw [← hk]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hnmid (heq.symm ▸ hnS)⟩)
        have hmidForest := M.toy_bondSimpleGraph_acyclic_of_subset hsub hforest
        have hmidPositive : ∀ d : M.BondComponent mid.up.remaining,
            0 < (M.toyBondComponentAtoms mid.up.remaining d ∩ M.toyDegreeThreeAtoms mid.up.remaining).card := by
          rw [hrem]
          exact M.toy_component_positive_after_remove_component hpath hC st.up.remaining c hpositive
        obtain ⟨rest, fin, hrest, hfinRem, hfinStage, hfinFocus, hfinTop, hfinDeg,
            hfinTwo, hrestElem, hrestFour⟩ :=
          ih mid.up.remaining.card hlt mid hmidStage hmidFocus hmidTop hmidForest hmidDeg hmidPositive rfl
        refine ⟨first ++ rest, fin, hfirst.append hrest, ?_, hfinStage, hfinFocus,
          hfinTop, hfinDeg, hfinTwo, ?_, ?_⟩
        · rw [hfinRem, hrem, M.toy_retained_atoms_remove_one_component hpath hC _ _ hc]
        · intro entry he hn
          rcases List.mem_append.mp he with he | he
          · exact hfirstElem entry he hn
          · exact hrestElem entry he hn
        · simpa only [List.map_append, toyUpCount, List.filter_append, List.length_append,
            Nat.add_eq_zero_iff] using And.intro hfirstFour hrestFour
      · have hnoOne : ∀ c : M.BondComponent st.up.remaining,
            (M.toyBondComponentAtoms st.up.remaining c ∩ M.toyDegreeThreeAtoms st.up.remaining).card ≠ 1 := by
          simpa only [not_exists] using hone
        refine ⟨[], st, ToyThreeCompRun.nil st,
          (M.toy_retained_atoms_eq_of_no_one st.up.remaining hpositive hnoOne).symm,
          hstage, hfocus, hnoTop, hdegree, ?_, ?_, ?_⟩
        · intro c
          have hp := hpositive c
          have hn := hnoOne c
          omega
        · simp
        · exact M.toyUpCount_nil _

end Boltzmann.Molecule.RawIncidence
