module

public import Boltzmann.Molecule.Cutting.ToyThreeCompGain

/-!
# Section 11: atom accounting along actual UP cuts

The selected atoms are counted in their original carrier, separately from
counts of pieces. Exact state differences and cut disjointness justify the
telescoping counts used in the aggregate proof of equation (11.12).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Number of atoms from the fixed original carrier `T` in recorded cuts
satisfying the indicated actual pre-cut piece predicate. -/
noncomputable def toyUpCutAtomCount (M : RawIncidence) (T : Finset M.Atom)
    (P : Finset M.Atom → Finset M.Atom → Prop)
    (steps : List (UpState M × Finset M.Atom)) : ℕ :=
  (steps.map fun entry => if P entry.1.remaining entry.2 then (entry.2 ∩ T).card else 0).sum

@[simp] theorem toyUpCutAtomCount_nil (M : RawIncidence) (T : Finset M.Atom)
    (P : Finset M.Atom → Finset M.Atom → Prop) : M.toyUpCutAtomCount T P [] = 0 := rfl

@[simp] theorem toyUpCutAtomCount_cons (M : RawIncidence) (T : Finset M.Atom)
    (P : Finset M.Atom → Finset M.Atom → Prop)
    (entry : UpState M × Finset M.Atom) (steps : List (UpState M × Finset M.Atom)) :
    M.toyUpCutAtomCount T P (entry :: steps) =
      (if P entry.1.remaining entry.2 then (entry.2 ∩ T).card else 0) +
        M.toyUpCutAtomCount T P steps := by simp [toyUpCutAtomCount]

/-- All selected atoms are counted exactly once when they leave the actual
remaining carrier. -/
theorem ToyUpRun.atom_count_conservation (M : RawIncidence) (T : Finset M.Atom)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st) :
    M.toyUpCutAtomCount T (fun _ _ => True) steps + (fin.remaining ∩ T).card =
      (st.remaining ∩ T).card := by
  induction hrun with
  | nil => simp
  | @cons st st' fin cut steps hstep _ ih =>
      have hsub : cut ∩ T ⊆ st.remaining ∩ T :=
        Finset.inter_subset_inter_right (toyUpStep_cut_subset hstep hinv)
      have hdiff : st'.remaining ∩ T = (st.remaining ∩ T) \ (cut ∩ T) := by
        rw [toyThreeComp_upStep_remaining hstep]
        ext a
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have hc := Finset.card_sdiff_add_card_eq_card hsub
      rw [← hdiff] at hc
      have hi := ih (hstep.upInvariant hinv)
      simp only [toyUpCutAtomCount_cons, ite_true]
      omega

/-- Restricting the fixed atom carrier can only decrease its count. -/
theorem toyUpCutAtomCount_mono_carrier (M : RawIncidence)
    {T U : Finset M.Atom} (hTU : T ⊆ U)
    (P : Finset M.Atom → Finset M.Atom → Prop)
    (steps : List (UpState M × Finset M.Atom)) :
    M.toyUpCutAtomCount T P steps ≤ M.toyUpCutAtomCount U P steps := by
  induction steps with
  | nil => simp
  | cons entry steps ih =>
      simp only [toyUpCutAtomCount_cons]
      split_ifs
      · exact Nat.add_le_add (Finset.card_le_card (Finset.inter_subset_inter_left hTU)) ih
      · exact Nat.add_le_add_left ih 0

/-- Counting only specified output shapes is bounded by counting every cut. -/
theorem toyUpCutAtomCount_le_all (M : RawIncidence) (T : Finset M.Atom)
    (P : Finset M.Atom → Finset M.Atom → Prop)
    (steps : List (UpState M × Finset M.Atom)) :
    M.toyUpCutAtomCount T P steps ≤ M.toyUpCutAtomCount T (fun _ _ => True) steps := by
  induction steps with
  | nil => simp
  | cons entry steps ih =>
      simp only [toyUpCutAtomCount_cons, ite_true]
      split_ifs <;> omega

/-- A predicate accepting every cut containing a selected atom counts all
selected atoms; the proof is pointwise on the actual intersections. -/
theorem toyUpCutAtomCount_eq_all_of_accepts (M : RawIncidence) (T : Finset M.Atom)
    (P : Finset M.Atom → Finset M.Atom → Prop)
    (steps : List (UpState M × Finset M.Atom))
    (haccepts : ∀ entry ∈ steps, (entry.2 ∩ T).Nonempty → P entry.1.remaining entry.2) :
    M.toyUpCutAtomCount T P steps = M.toyUpCutAtomCount T (fun _ _ => True) steps := by
  induction steps with
  | nil => simp
  | cons entry steps ih =>
      rw [toyUpCutAtomCount_cons, toyUpCutAtomCount_cons,
        ih (fun e he => haccepts e (List.mem_cons_of_mem _ he))]
      by_cases hp : P entry.1.remaining entry.2
      · simp [hp]
      · have hempty : entry.2 ∩ T = ∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          exact fun hne => hp (haccepts entry (List.mem_cons_self ..) hne)
        simp [hp, hempty]

/-- A fixed subset restriction of the atoms counted in each accepted cut
leaves the count unchanged. -/
theorem toyUpCutAtomCount_inter_eq (M : RawIncidence) (T A : Finset M.Atom)
    (P : Finset M.Atom → Finset M.Atom → Prop)
    (steps : List (UpState M × Finset M.Atom))
    (hsub : ∀ entry ∈ steps, P entry.1.remaining entry.2 → entry.2 ∩ T ⊆ A) :
    M.toyUpCutAtomCount T P steps = M.toyUpCutAtomCount (T ∩ A) P steps := by
  induction steps with
  | nil => simp
  | cons entry steps ih =>
      rw [toyUpCutAtomCount_cons, toyUpCutAtomCount_cons,
        ih (fun e he => hsub e (List.mem_cons_of_mem _ he))]
      by_cases hp : P entry.1.remaining entry.2
      · have heq : entry.2 ∩ T = entry.2 ∩ (T ∩ A) := by
          ext a
          simp only [Finset.mem_inter]
          exact ⟨fun h => ⟨h.1, h.2, hsub entry (List.mem_cons_self ..) hp
            (Finset.mem_inter.mpr h)⟩, fun h => ⟨h.1, h.2.1⟩⟩
        simp [hp, heq]
      · simp [hp]

/-- Every singleton degree-three cut occurs inside the current focus. -/
theorem toyUpStep_three_cut_subset_focus (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {st st' : UpState M} {cut : Finset M.Atom} (hstep : M.UpStep st cut st')
    (hthree : M.PieceIsThree st.remaining cut) : cut ⊆ st.focus :=
  M.toyUpStep_cut_subset_focus_of_three_or_four hpath hC hstep (fun _ => Or.inl hthree)

/-- Actual degree-three singleton cuts with all focuses in `A` contain at
most the original marked atoms in `A`, counted without repetition. -/
theorem ToyUpRun.three_atom_count_le_region_marks (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule) (T A : Finset M.Atom)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st)
    (hfocus : ∀ entry ∈ steps, entry.1.focus ⊆ A) :
    M.toyUpCutAtomCount T M.PieceIsThree steps ≤ (A ∩ T).card := by
  classical
  have hsub : ∀ entry ∈ steps, M.PieceIsThree entry.1.remaining entry.2 → entry.2 ∩ T ⊆ A := by
    induction hrun with
    | nil => simp
    | @cons st st' fin cut steps hstep _ ih =>
        intro entry he h3
        rcases List.mem_cons.mp he with rfl | he
        · exact Finset.inter_subset_left.trans
            ((M.toyUpStep_three_cut_subset_focus hpath hC hstep h3).trans
              (hfocus _ (List.mem_cons_self ..)))
        · exact ih (hstep.upInvariant hinv)
            (fun e he => hfocus e (List.mem_cons_of_mem _ he)) entry he h3
  rw [M.toyUpCutAtomCount_inter_eq T A M.PieceIsThree steps hsub]
  have hc := hrun.atom_count_conservation M (T ∩ A) hinv
  have hle := M.toyUpCutAtomCount_le_all (T ∩ A) M.PieceIsThree steps
  have hcard := Finset.card_le_card (Finset.inter_subset_right (s₁ := st.remaining) (s₂ := T ∩ A))
  rw [Finset.inter_comm T A] at hc hle hcard ⊢
  omega

/-- The exact marked/unmarked atom identity for one recorded elementary cut.
Only its actual shape and the disjoint atom partition are used. -/
theorem toy_cut_atom_mark_accounting (M : RawIncidence) (T S cut : Finset M.Atom)
    (hshape : cut.Nonempty → M.PieceIsTwo S cut ∨ M.PieceIsThree S cut ∨
      M.PieceIsThirtyThree S cut) :
    (cut ∩ T).card +
      (if M.PieceIsTwo S cut ∨ M.PieceIsThirtyThree S cut then (cut ∩ (Finset.univ \ T)).card else 0) =
      (if M.PieceIsTwo S cut then 1 else 0) +
      2 * (if M.PieceIsThirtyThree S cut then 1 else 0) +
      (if M.PieceIsThree S cut then (cut ∩ T).card else 0) := by
  classical
  have hdiff : cut ∩ (Finset.univ \ T) = cut \ T := by ext a; simp
  have hc := Finset.card_inter_add_card_sdiff cut T
  rw [hdiff]
  by_cases hne : cut.Nonempty
  · rcases hshape hne with h2 | h3 | h33
    · have hnot3 : ¬ M.PieceIsThree S cut := fun h3 =>
        M.toy_not_two_of_three_or_four (Or.inl h3) h2
      have hnot33 : ¬ M.PieceIsThirtyThree S cut := by
        intro h33
        have h1 := M.card_eq_one_of_pieceIsTwo h2
        have h2 := M.card_eq_two_of_pieceIsThirtyThree h33
        omega
      have hcard := M.card_eq_one_of_pieceIsTwo h2
      simp only [h2, true_or, ite_true, hnot33, ite_false, mul_zero,
        Nat.add_zero, hnot3]
      omega
    · have hnot2 := M.toy_not_two_of_three_or_four (Or.inl h3)
      have hnot33 : ¬ M.PieceIsThirtyThree S cut := by
        intro h33
        have h1 := M.card_eq_one_of_pieceIsThree h3
        have h2 := M.card_eq_two_of_pieceIsThirtyThree h33
        omega
      simp [h3, hnot2, hnot33]
    · have hnot2 : ¬ M.PieceIsTwo S cut := by
        intro h2
        have h1 := M.card_eq_one_of_pieceIsTwo h2
        have h2 := M.card_eq_two_of_pieceIsThirtyThree h33
        omega
      have hnot3 : ¬ M.PieceIsThree S cut := by
        intro h3
        have h1 := M.card_eq_one_of_pieceIsThree h3
        have h2 := M.card_eq_two_of_pieceIsThirtyThree h33
        omega
      have hcard := M.card_eq_two_of_pieceIsThirtyThree h33
      simp only [h33, or_true, ite_true, hnot2, ite_false, hnot3]
      omega
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    have hnot2 : ¬ M.PieceIsTwo S cut := by
      intro h
      have := M.card_eq_one_of_pieceIsTwo h
      simp [hempty] at this
    have hnot3 : ¬ M.PieceIsThree S cut := by
      intro h
      have := M.card_eq_one_of_pieceIsThree h
      simp [hempty] at this
    have hnot33 : ¬ M.PieceIsThirtyThree S cut := by
      intro h
      have := M.card_eq_two_of_pieceIsThirtyThree h
      simp [hempty] at this
    simp only [hnot2, hnot3, hnot33, false_or, ite_false, Nat.add_zero, Nat.mul_zero]
    simp [hempty]

/-- Summing the pointwise marked/unmarked partition gives an exact aggregate
identity, with no assertion of uniqueness among individual charge targets. -/
theorem toyUpCutAtomCount_mark_accounting (M : RawIncidence) (T : Finset M.Atom)
    (steps : List (UpState M × Finset M.Atom))
    (hshape : ∀ entry ∈ steps, entry.2.Nonempty →
      M.PieceIsTwo entry.1.remaining entry.2 ∨ M.PieceIsThree entry.1.remaining entry.2 ∨
        M.PieceIsThirtyThree entry.1.remaining entry.2) :
    M.toyUpCutAtomCount T (fun _ _ => True) steps +
      M.toyUpCutAtomCount (Finset.univ \ T)
        (fun S cut => M.PieceIsTwo S cut ∨ M.PieceIsThirtyThree S cut) steps =
      M.toyUpCount M.PieceIsTwo steps + 2 * M.toyUpCount M.PieceIsThirtyThree steps +
        M.toyUpCutAtomCount T M.PieceIsThree steps := by
  classical
  induction steps with
  | nil => simp [toyUpCount]
  | cons entry steps ih =>
      rcases entry with ⟨st, cut⟩
      have hlocal := M.toy_cut_atom_mark_accounting T st.remaining cut
        (hshape (st, cut) (List.mem_cons_self ..))
      have htail := ih (fun e he => hshape e (List.mem_cons_of_mem _ he))
      simp only [toyUpCutAtomCount_cons, toyUpCount_cons, ite_true]
      omega

/-- Every actual UP cut is either degree two, degree three, or `{33}` when
no degree-four cut occurs in the trace. -/
theorem ToyUpRun.shapes_of_no_four (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st) (hmono : M.MonoProperty st)
    (hnoFour : M.toyUpCount M.PieceIsFour steps = 0) :
    ∀ entry ∈ steps, entry.2.Nonempty →
      M.PieceIsTwo entry.1.remaining entry.2 ∨ M.PieceIsThree entry.1.remaining entry.2 ∨
        M.PieceIsThirtyThree entry.1.remaining entry.2 := by
  classical
  induction hrun with
  | nil => simp
  | @cons st st' fin cut steps hstep _ ih =>
      have hnot := (M.toyUpCount_eq_zero_iff _ _).mp hnoFour (st, cut) (List.mem_cons_self ..)
      have htail : M.toyUpCount M.PieceIsFour steps = 0 := by
        simpa only [toyUpCount_cons, ite_eq_right hnot, Nat.add_zero] using hnoFour
      intro entry he hnonempty
      rcases List.mem_cons.mp he with rfl | he
      · rcases M.upStep_pieceShape hpath hacyclic (M.isRegular_of_isCMolecule hC)
          htop hbottom h104 hstep hinv hmono hnonempty with h2 | h3 | h4 | h33
        · exact Or.inl h2
        · exact Or.inr (Or.inl h3)
        · exact False.elim (hnot h4)
        · exact Or.inr (Or.inr h33.1)
      · exact ih (hstep.upInvariant hinv)
          (M.monoProperty_step hpath hacyclic (M.isRegular_of_isCMolecule hC)
            htop hbottom hstep hinv hmono) htail entry he hnonempty

end Boltzmann.Molecule.RawIncidence
