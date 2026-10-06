module

public import Boltzmann.Molecule.Cutting.ToyRegionSigma

/-!
# Section 11: a selected two-mark sweep must produce a `{33}`

Locked source: arXiv:2408.07818v3, printed pages 116–118.
The positive localized sigma increment is combined with the actual UP trace.
The resulting output assertion is derived from graph and degree hypotheses;
it is not included as an execution certificate assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- If every nonempty cut is a degree-three or degree-four singleton, an UP
step can only cut inside its current focus. -/
theorem toyUpStep_cut_subset_focus_of_three_or_four (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {st st' : UpState M} {cut : Finset M.Atom}
    (hstep : M.UpStep st cut st')
    (hshape : cut.Nonempty → M.PieceIsThree st.remaining cut ∨
      M.PieceIsFour st.remaining cut) : cut ⊆ st.focus := by
  classical
  cases hstep with
  | @degTwo n _ _ htwo =>
      rcases hshape (by simp) with ⟨m, heq, hdeg⟩ | ⟨m, heq, hdeg⟩ <;>
        have hnm := Finset.singleton_injective heq <;> subst m <;>
        rw [M.pieceDegree_eq_degreeIn hpath (M.isRegular_of_isCMolecule hC) (by simp)] at hdeg <;>
        omega
  | chooseDegThree _ _ _ => exact Finset.empty_subset _
  | chooseAny _ _ _ _ => exact Finset.empty_subset _
  | cutSingle hhigh _ => exact Finset.singleton_subset_iff.mpr hhigh.1
  | @cutPair m k _ _ _ hkm _ _ =>
      rcases hshape (by simp) with ⟨n, heq, _⟩ | ⟨n, heq, _⟩ <;>
        have hcard := Finset.card_pair (Ne.symm hkm) <;>
        rw [heq] at hcard <;> simp at hcard

/-- A singleton-only sweep with focus in `A` leaves every atom outside `A`
untouched. This is an identity on atom carriers along the recorded trace. -/
theorem ToyUpRun.complement_survives_of_three_or_four (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S A : Finset M.Atom} {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin)
    (hshape : ∀ entry ∈ steps, entry.2.Nonempty →
      M.PieceIsThree entry.1.remaining entry.2 ∨ M.PieceIsFour entry.1.remaining entry.2)
    (hfocus : ∀ entry ∈ steps, entry.1.focus ⊆ A)
    (hremain : S \ A ⊆ st.remaining) : S \ A ⊆ fin.remaining := by
  induction hrun with
  | nil => exact hremain
  | @cons st st' fin cut steps hstep _ ih =>
      have hcut := (M.toyUpStep_cut_subset_focus_of_three_or_four hpath hC hstep
        (hshape _ (List.mem_cons_self ..))).trans (hfocus _ (List.mem_cons_self ..))
      apply ih (fun entry he => hshape entry (List.mem_cons_of_mem _ he))
        (fun entry he => hfocus entry (List.mem_cons_of_mem _ he))
      rw [toyThreeComp_upStep_remaining hstep]
      intro n hn
      exact Finset.mem_sdiff.mpr ⟨hremain hn, fun hcutn =>
        (Finset.mem_sdiff.mp hn).2 (hcut hcutn)⟩

/-- The elementary singleton shapes have distinct degrees. -/
theorem toy_not_two_of_three_or_four (M : RawIncidence)
    {S cut : Finset M.Atom}
    (hshape : M.PieceIsThree S cut ∨ M.PieceIsFour S cut) :
    ¬ M.PieceIsTwo S cut := by
  intro htwo
  obtain ⟨n, hcut, hn, _⟩ := htwo
  rcases hshape with ⟨m, hcut', hm⟩ | ⟨m, hcut', hm⟩ <;>
    have hnm := Finset.singleton_injective (hcut.symm.trans hcut') <;>
    subst m <;> omega

/-- The exact selected-region carrier and its positive sigma increment force
at least one genuine `{33}` in any source-legal sweep of that region. -/
theorem ToyUpRun.two_mark_sweep_has_thirtyThree (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdegree : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (htwo : (A ∩ M.toyDegreeThreeAtoms S).card = 2)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) (hstart : st.remaining = S)
    (hfin : fin.remaining ⊆ S) (hempty : fin.remaining ∩ A = ∅)
    (hfocus : ∀ entry ∈ steps, entry.1.focus ⊆ A) :
    1 ≤ M.toyUpCount M.PieceIsThirtyThree steps := by
  classical
  by_contra hpos
  have hzero : M.toyUpCount M.PieceIsThirtyThree steps = 0 := by omega
  have hnoTwo : ∀ n ∈ st.remaining, M.degreeIn st.remaining n ≠ 2 := by
    rw [hstart]
    intro n hn
    rcases hdegree n hn with h3 | h4 <;> omega
  have hshape := hrun.three_or_four_of_no_thirtyThree M hpath hacyclic hC
    htop hbottom h104 hconn hinv hmono hnoTwo hzero
  have hsurvive := hrun.complement_survives_of_three_or_four M hpath hC hshape hfocus
    (show S \ A ⊆ st.remaining by rw [hstart]; exact Finset.sdiff_subset)
  have hfinal : fin.remaining = S \ A := by
    apply Finset.Subset.antisymm _ hsurvive
    intro n hn
    refine Finset.mem_sdiff.mpr ⟨hfin hn, ?_⟩
    intro hnA
    have : n ∈ fin.remaining ∩ A := Finset.mem_inter.mpr ⟨hn, hnA⟩
    simp [hempty] at this
  have hnoTwoCuts : M.toyUpCount M.PieceIsTwo steps = 0 := by
    apply (M.toyUpCount_eq_zero_iff _ _).mpr
    intro entry he htwoCut
    have hnonempty : entry.2.Nonempty := by
      obtain ⟨n, hcut, _⟩ := htwoCut
      rw [hcut]
      exact Finset.singleton_nonempty n
    exact M.toy_not_two_of_three_or_four (hshape entry he hnonempty) htwoCut
  have hsigma := hrun.sigma_conservation M hpath hacyclic hC htop hbottom h104 hinv hmono
  rw [hstart, hfinal, hzero, hnoTwoCuts] at hsigma
  have hpositive := M.toySigma_sdiff_two_mark_positive hpath hC hAS hAconn
    (fun n hn => hdegree n (hAS hn)) htwo
  omega

/-- An actual UP step below a source carrier containing a degree-three atom
cannot output `{4}`. The existing fullness theorem and exact remaining
carrier theorem jointly rule it out. -/
theorem toyUpStep_not_four_below_marked_source (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hconn : M.IsOvConnected Finset.univ)
    {S : Finset M.Atom} (hmarked : ∃ n ∈ S, M.degreeIn S n = 3)
    {st st' : UpState M} {cut : Finset M.Atom} (hstep : M.UpStep st cut st')
    (hinv : M.UpInvariant st) (hmono : M.MonoProperty st) (hRS : st.remaining ⊆ S) :
    ¬ M.PieceIsFour st.remaining cut := by
  intro hfour
  have hreg := M.isRegular_of_isCMolecule hC
  have huniv := M.remaining_eq_univ_of_pieceIsFour hpath hacyclic hreg htop hbottom
    hconn hstep hinv hmono hfour
  have hfull := M.isFull_of_pieceIsFour hpath hacyclic hreg htop hbottom
    hconn hstep hinv hmono hfour
  have hS : S = Finset.univ := Finset.eq_univ_of_forall (fun n => hRS (huniv.symm ▸ Finset.mem_univ n))
  obtain ⟨n, _, hn3⟩ := hmarked
  rw [hS] at hn3
  have hn4 := (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr hfull n
  rw [← M.degreeIn_univ_eq_degree hpath hacyclic] at hn4
  omega

/-- No `{4}` occurs anywhere along an actual UP trace beginning below a
carrier with a marked atom. -/
theorem ToyUpRun.four_count_zero_below_marked_source (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hconn : M.IsOvConnected Finset.univ)
    {S : Finset M.Atom} (hmarked : ∃ n ∈ S, M.degreeIn S n = 3)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) (hRS : st.remaining ⊆ S) :
    M.toyUpCount M.PieceIsFour steps = 0 := by
  classical
  induction hrun with
  | nil => simp [toyUpCount]
  | @cons st st' fin cut steps hstep _ ih =>
      have hnot := M.toyUpStep_not_four_below_marked_source hpath hacyclic hC htop hbottom
        hconn hmarked hstep hinv hmono hRS
      rw [toyUpCount_cons, ite_eq_right hnot, Nat.add_zero]
      exact ih (hstep.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic (M.isRegular_of_isCMolecule hC)
          htop hbottom hstep hinv hmono)
        ((M.toyUpStep_remaining_subset hstep).trans hRS)

end Boltzmann.Molecule.RawIncidence
