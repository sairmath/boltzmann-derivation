module

public import Boltzmann.Molecule.Cutting.ToyThreeCompEquation

/-!
# Section 11: the recorded UP trace of an exact marked-closure loop

Resetting the bookkeeping anchor between empty-focus phases is transported
through the actual next transition. Ordered pre-cut remaining carriers and
cut sets are retained, including their nonempty output order.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Actual UP traces concatenate at a common state. -/
theorem ToyUpRun.append {st mid fin : UpState M}
    {left right : List (UpState M × Finset M.Atom)}
    (hleft : M.ToyUpRun st left mid) (hright : M.ToyUpRun mid right fin) :
    M.ToyUpRun st (left ++ right) fin := by
  induction hleft with
  | nil => exact hright
  | cons hs _ ih => exact ToyUpRun.cons hs (ih hright)

/-- An empty-focus state may carry any bookkeeping anchor. Retargeting that
anchor preserves every ordered pre-cut atom carrier and cut set, since the
next actual transition resets the anchor before any active phase. -/
theorem ToyUpRun.retarget_empty_focus (M : RawIncidence)
    {st fin fresh : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hfocus : st.focus = ∅)
    (hremaining : fresh.remaining = st.remaining) (hfresh : fresh.focus = ∅)
    (A : Finset M.Atom) (hfocusAll : ∀ entry ∈ steps, entry.1.focus ⊆ A) :
    ∃ steps' fin', M.ToyUpRun fresh steps' fin' ∧
      steps'.map (fun e => (e.1.remaining, e.2)) = steps.map (fun e => (e.1.remaining, e.2)) ∧
      fin'.remaining = fin.remaining ∧ fin'.focus = fin.focus ∧
      ∀ entry ∈ steps', entry.1.focus ⊆ A := by
  cases hrun with
  | nil =>
      exact ⟨[], fresh, ToyUpRun.nil fresh, rfl, hremaining, hfresh.trans hfocus.symm, by simp⟩
  | @cons old next last cut rest hstep htail =>
      have hnewStep : M.UpStep fresh cut next := by
        cases fresh with
        | mk remaining focus anchor =>
            simp only at hremaining hfresh
            subst remaining
            subst focus
            cases hstep with
            | degTwo _ hn hd => exact UpStep.degTwo rfl hn hd
            | chooseDegThree _ htwo hlow => exact UpStep.chooseDegThree rfl htwo hlow
            | chooseAny _ htwo hthree hlow => exact UpStep.chooseAny rfl htwo hthree hlow
            | cutSingle hhigh _ => exact False.elim (Finset.notMem_empty _ (hfocus ▸ hhigh.1))
            | cutPair hhigh _ _ _ _ _ => exact False.elim (Finset.notMem_empty _ (hfocus ▸ hhigh.1))
      refine ⟨(fresh, cut) :: rest, fin, ToyUpRun.cons hnewStep htail, ?_, rfl, rfl, ?_⟩
      · simp only [List.map_cons, hremaining]
      · intro entry he
        rcases List.mem_cons.mp he with rfl | he
        · rw [hfresh]
          exact Finset.empty_subset _
        · exact hfocusAll entry (List.mem_cons_of_mem _ he)

/-- The exact marked-closure loop has a genuine UP trace with the same
ordered nonempty output carriers. Its focus stays inside the selected `A`. -/
theorem toyThreeComp_exact_closure_trace_exists (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (S A : Finset M.Atom) (hnoTop : M.NoCTopFixedEndIn S S)
    (hAbottom : M.ToyNoBottomIn S A)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (htwo : (A ∩ M.toyDegreeThreeAtoms S).card = 2)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4) :
    ∃ steps fin rawSteps rawFin,
      M.ToyThreeCompRun (M.toyThreeCompInitial S) steps fin ∧
      M.ToyUpRun ⟨S, ∅, ∅⟩ rawSteps rawFin ∧
      fin.up.remaining = S \ M.toyThreeClosure S A ∧ fin.stage = .cleanup ∧
      fin.up.focus = ∅ ∧
      rawFin.remaining = fin.up.remaining ∧ rawFin.focus = ∅ ∧
      M.NoCTopFixedEndIn fin.up.remaining fin.up.remaining ∧
      (∀ entry ∈ steps, entry.2.Nonempty → M.PieceIsElementary entry.1.up.remaining entry.2) ∧
      (∀ entry ∈ rawSteps, entry.1.focus ⊆ A) ∧
      ((steps.map fun e => (e.1.up.remaining, e.2)).filter fun e => e.2.Nonempty) =
        ((rawSteps.map fun e => (e.1.remaining, e.2)).filter fun e => e.2.Nonempty) := by
  classical
  obtain ⟨steps, fin, hrun, hrem, hfinFocus, hfinTop, helem, hfinStage, sweep, mid, cleanup,
      hsteps, hsweep, hcleanup, hmidFocus, hsweepFocus, hcleanupFocus⟩ :=
    M.toyThreeComp_cut_exact_closure_phases hpath hacyclic hC htop hbottom h104 S A
      hnoTop hAbottom hforest hAconn htwo hdeg
  have hcleanupFocus' : ∀ entry ∈ cleanup.map (fun e => (e.1.up, e.2)), entry.1.focus ⊆ A := by
    intro entry he
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp he
    rw [hcleanupFocus old hold]
    exact Finset.empty_subset _
  obtain ⟨rawCleanup, rawFin, hrawCleanup, hrawObs, hrawRem, hrawFocus, hrawFocusAll⟩ :=
    hcleanup.retarget_empty_focus M (fresh := mid.up) rfl rfl hmidFocus A hcleanupFocus'
  let rawSteps := sweep.map (fun e => (e.1.up, e.2)) ++ rawCleanup
  refine ⟨steps, fin, rawSteps, rawFin, hrun, hsweep.append hrawCleanup, hrem, hfinStage, hfinFocus, hrawRem,
    hrawFocus.trans hfinFocus, hfinTop, helem, ?_, ?_⟩
  · intro entry he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨old, hold, rfl⟩ := List.mem_map.mp he
      exact hsweepFocus old hold
    · exact hrawFocusAll entry he
  · rw [hsteps]
    simp only [List.map_cons, List.map_append, List.filter_cons, Finset.not_nonempty_empty,
      decide_false, Bool.false_eq_true, reduceIte, List.filter_append, rawSteps, List.map_map]
    rw [hrawObs]
    simp only [List.map_map, Function.comp_def]

/-- Piece counts are counts of the ordered nonempty remaining/cut
observations whenever the piece predicate excludes empty cuts. -/
theorem toyUpCount_eq_filtered_observation_count (M : RawIncidence)
    (P : Finset M.Atom → Finset M.Atom → Prop)
    (hP : ∀ R cut, P R cut → cut.Nonempty)
    (steps : List (UpState M × Finset M.Atom)) :
    M.toyUpCount P steps =
      ((((steps.map fun e => (e.1.remaining, e.2)).filter fun e => e.2.Nonempty).filter
        fun e => P e.1 e.2).length) := by
  classical
  induction steps with
  | nil => simp [toyUpCount]
  | cons entry steps ih =>
      rcases entry with ⟨st, cut⟩
      by_cases hp : P st.remaining cut
      · have hne := hP st.remaining cut hp
        simp [toyUpCount_cons, hp, hne, ih, Nat.add_comm]
      · by_cases hne : cut.Nonempty <;>
          simp [toyUpCount_cons, hp, hne, ih]

/-- Exact ordered nonempty observations preserve all source piece counts. -/
theorem toyUpCount_eq_of_nonempty_observations (M : RawIncidence)
    (P : Finset M.Atom → Finset M.Atom → Prop)
    (hP : ∀ R cut, P R cut → cut.Nonempty)
    (left right : List (UpState M × Finset M.Atom))
    (hobs : ((left.map fun e => (e.1.remaining, e.2)).filter fun e => e.2.Nonempty) =
      ((right.map fun e => (e.1.remaining, e.2)).filter fun e => e.2.Nonempty)) :
    M.toyUpCount P left = M.toyUpCount P right := by
  rw [M.toyUpCount_eq_filtered_observation_count P hP left,
    M.toyUpCount_eq_filtered_observation_count P hP right, hobs]

/-- One source-legal core loop through the selected marked closure exists,
with exact (11.12), elementary outputs, no `{4}`, and its actual cleanup
state ready for removal of one-mark components. -/
theorem toyThreeComp_closure_gain_exists (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    (S A : Finset M.Atom) (hnoTop : M.NoCTopFixedEndIn S S)
    (hAbottom : M.ToyNoBottomIn S A)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (htwo : (A ∩ M.toyDegreeThreeAtoms S).card = 2)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4) :
    ∃ steps fin, M.ToyThreeCompRun (M.toyThreeCompInitial S) steps fin ∧
      fin.up.remaining = S \ M.toyThreeClosure S A ∧ fin.stage = .cleanup ∧ fin.up.focus = ∅ ∧
      M.NoCTopFixedEndIn fin.up.remaining fin.up.remaining ∧
      (∀ entry ∈ steps, entry.2.Nonempty → M.PieceIsElementary entry.1.up.remaining entry.2) ∧
      M.toyUpCount M.PieceIsFour (steps.map fun e => (e.1.up, e.2)) = 0 ∧
      max (1 : ℚ) ((((M.toyThreeAdjacentComponents S A).card : ℚ) - 6) / 2) ≤
        (M.toyUpCount M.PieceIsThirtyThree (steps.map fun e => (e.1.up, e.2)) : ℚ) := by
  classical
  obtain ⟨steps, fin, rawSteps, rawFin, hrun, hraw, hrem, hstage, hfocusFin, hrawRem,
      hrawFocus, htopFin, helem, hfocus, hobs⟩ :=
    M.toyThreeComp_exact_closure_trace_exists hpath hacyclic hC htop hbottom h104
      S A hnoTop hAbottom hforest hAconn htwo hdeg
  have hinv : M.UpInvariant (⟨S, ∅, ∅⟩ : UpState M) :=
    ⟨by simp, Or.inl ⟨rfl, rfl⟩,
      fun n hn => False.elim ((Finset.singleton_ne_empty n) hn.symm)⟩
  have hmono : M.MonoProperty (⟨S, ∅, ∅⟩ : UpState M) := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp at hp
    · simpa only [Finset.empty_sdiff, Finset.sdiff_empty] using hnoTop
  have hcount33 := M.toyUpCount_eq_of_nonempty_observations M.PieceIsThirtyThree
    (fun _ cut h => Finset.card_pos.mp (by have := M.card_eq_two_of_pieceIsThirtyThree h; omega))
    (steps.map fun e => (e.1.up, e.2)) rawSteps (by simpa only [List.map_map, Function.comp_def] using hobs)
  have hcount4 := M.toyUpCount_eq_of_nonempty_observations M.PieceIsFour
    (fun _ cut h => Finset.card_pos.mp (by have := M.card_eq_one_of_pieceIsFour h; omega))
    (steps.map fun e => (e.1.up, e.2)) rawSteps (by simpa only [List.map_map, Function.comp_def] using hobs)
  have hg := hraw.toy_equation1112 M hpath hacyclic hC htop hbottom h104 hconn hAbottom
    hforest hAconn hdeg htwo hinv hmono rfl (hrawRem.trans hrem) hfocus
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (A ∩ M.toyDegreeThreeAtoms S).card by omega)
  have hwT := (M.mem_toyDegreeThreeAtoms S w).mp (Finset.mem_inter.mp hw).2
  have hno4 := hraw.four_count_zero_below_marked_source M hpath hacyclic hC htop hbottom
    hconn ⟨w, hwT.1, hwT.2⟩ hinv hmono (Finset.Subset.refl S)
  refine ⟨steps, fin, hrun, hrem, hstage, hfocusFin, htopFin, helem, ?_, ?_⟩
  · exact hcount4.trans hno4
  · rwa [hcount33]

end Boltzmann.Molecule.RawIncidence
