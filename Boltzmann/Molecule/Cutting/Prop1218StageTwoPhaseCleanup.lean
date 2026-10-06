module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFirstRun
public import Boltzmann.Molecule.Cutting.Option1Run
public import Boltzmann.Molecule.Cutting.Section15MaintrPreprocess

/-!
# Whole-state lower cleanup after a completed focus

When the phase focus is empty, its local MONO property says that the current
lower carrier has no C-bottom fixed end. The existing finite degree-two
selector then constructs a terminal cleanup. Every atom it selects is cut
in its actual whole pre-state, where its singleton has shape `{2}`.

The original run is produced by replaying that same recorded atom list.
Its exact steps, final state, and zero Four and 33A counts are proved here;
no terminal execution or output-shape certificate is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Chronological whole-state records of a singleton cleanup list. -/
def proposition1218DegreeTwoSteps (M : RawIncidence) (S : Finset M.Atom) :
    List M.Atom → List (Finset M.Atom × Finset M.Atom)
  | [] => []
  | n :: rest => (S, {n}) :: M.proposition1218DegreeTwoSteps (S \ {n}) rest

/-- A local no-bottom condition suffices for the exact singleton shape. -/
theorem p1218_noBottom_singleton_two
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) {S L : Finset M.Atom}
    (noBottom : M.NoCBottomFixedEndIn S L) {n : M.Atom}
    (hnS : n ∈ S) (hnL : n ∈ L) (degree : M.degreeIn S n = 2) :
    M.PieceIsTwo S {n} := by
  refine ⟨n, rfl, M.pieceIsTwoAt_of_degreeIn_two hpath hacyclic hreg hnS degree ?_⟩
  intro kind
  refine ⟨.top, fun p atom fixed => ?_⟩
  cases side : M.portSide p with
  | top => rfl
  | bottom => exact False.elim (noBottom p (atom ▸ hnL) (atom ▸ kind) side fixed)

/-- The generic C/O zone lemma preserves no-bottom after each selected cut. -/
theorem p1218_cleanup_noBottom_step
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {A S : Finset M.Atom}
    (noBottom : M.NoCBottomFixedEndIn S (A ∩ S))
    {n : M.Atom} (member : n ∈ A ∩ S) (degree : M.degreeIn S n = 2) :
    M.NoCBottomFixedEndIn (S \ {n}) (A ∩ (S \ {n})) := by
  classical
  have result := M.opt1NoCBottomFixedEndIn_erase hpath hacyclic hreg htop hbottom
    Finset.inter_subset_right member degree noBottom
  have region : (A ∩ S).erase n = A ∩ S.erase n := by
    ext a
    simp only [Finset.mem_erase, Finset.mem_inter]
    tauto
  rw [region] at result
  simpa only [Finset.sdiff_singleton_eq_erase] using result

/-- Replay the existing actual selector trace in the original run interface.
The equality of complete step lists ties every shape to that same trace. -/
theorem p1218_cleanup_trace_replay
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {A S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun A S cuts T) :
    M.NoCBottomFixedEndIn S (A ∩ S) →
      ∃ R : M.proposition1217Run, R.start = S ∧ R.remaining = T ∧
        R.steps = M.proposition1218DegreeTwoSteps S cuts ∧
        (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2) ∧
        M.NoCBottomFixedEndIn T (A ∩ T) := by
  classical
  induction trace with
  | nil S =>
      intro noBottom
      refine ⟨M.p1218_emptyRun S, rfl, rfl, rfl, ?_, noBottom⟩
      simp [p1218_emptyRun]
  | @cons S T n rest member degree tail ih =>
      intro noBottom
      have nextNoBottom := p1218_cleanup_noBottom_step hpath hacyclic hreg
        htop hbottom noBottom member degree
      obtain ⟨tailRun, tailStart, tailRemaining, tailSteps, tailTwo, finalNoBottom⟩ :=
        ih nextNoBottom
      have hnS := (Finset.mem_inter.mp member).2
      have two := p1218_noBottom_singleton_two hpath hacyclic hreg
        noBottom hnS member degree
      have elementary := M.pieceIsElementary_of_pieceIsTwo two
      let R := M.p1218_prependSingleton S n tailRun tailStart hnS elementary
      refine ⟨R, rfl, ?_, ?_, ?_, finalNoBottom⟩
      · exact (p1218_prependSingleton_remaining S n tailRun tailStart hnS elementary).trans
          tailRemaining
      · change (S, {n}) :: tailRun.steps =
          (S, {n}) :: M.proposition1218DegreeTwoSteps (S \ {n}) rest
        rw [tailSteps]
      · intro sa entry
        change sa ∈ (S, {n}) :: tailRun.steps at entry
        rcases List.mem_cons.mp entry with rfl | entry
        · exact two
        · exact tailTwo sa entry

/-- The singleton degree and cardinality exclude all counted exceptional shapes. -/
theorem p1218_cleanup_two_noExceptional {S A : Finset M.Atom}
    (two : M.PieceIsTwo S A) :
    ¬ M.PieceIsFour S A ∧ ¬ M.PieceIsThirtyThreeA S A ∧
      ¬ M.PieceIsThirtyThreeB S A ∧ ¬ M.PieceIsFortyFour S A := by
  have card := M.card_eq_one_of_pieceIsTwo two
  refine ⟨p1218_not_four_of_two two, ?_, ?_, ?_⟩
  · intro bad
    have other := M.card_eq_two_of_pieceIsThirtyThree bad.1
    omega
  · intro bad
    have other := M.card_eq_two_of_pieceIsThirtyThree bad.1
    omega
  · intro bad
    have other := M.card_eq_two_of_pieceIsFortyFour bad
    omega

theorem p1218_run_thirtyThreeACount_eq_zero_of_two (R : M.proposition1217Run)
    (two : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2) :
    R.thirtyThreeACount = 0 := by
  classical
  show List.countP _ R.steps = 0
  rw [List.countP_eq_zero]
  intro sa entry
  simp only [decide_eq_true_eq]
  exact (p1218_cleanup_two_noExceptional (two sa entry)).2.1

/-- Construct terminal lower cleanup and its exact original run after the
focus has finished. Only the natural current no-bottom condition is required. -/
theorem proposition1218_stageTwo_cleanup_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (S L : Finset M.Atom) (hLS : L ⊆ S)
    (noBottom : M.NoCBottomFixedEndIn S L) :
    ∃ (cuts : List M.Atom) (T : Finset M.Atom) (R : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun L S cuts T ∧
      (∀ n ∈ L ∩ T, M.degreeIn T n ≠ 2) ∧
      M.NoCBottomFixedEndIn T (L ∩ T) ∧
      R.start = S ∧ R.remaining = T ∧
      R.steps = M.proposition1218DegreeTwoSteps S cuts ∧
      R.fourCount = 0 ∧ R.thirtyThreeACount = 0 ∧
      ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 := by
  have initial : M.NoCBottomFixedEndIn S (L ∩ S) := by
    rw [Finset.inter_eq_left.mpr hLS]
    exact noBottom
  obtain ⟨cuts, T, trace, terminal⟩ := M.section15MaintrDegreeTwo_exists_terminal L S
  obtain ⟨R, start, remaining, steps, two, finalNoBottom⟩ :=
    p1218_cleanup_trace_replay hpath hacyclic hreg htop hbottom trace initial
  exact ⟨cuts, T, R, trace, terminal, finalNoBottom, start, remaining, steps,
    p1218_run_fourCount_eq_zero_of_two R two,
    p1218_run_thirtyThreeACount_eq_zero_of_two R two, two⟩

end Boltzmann.Molecule.RawIncidence
