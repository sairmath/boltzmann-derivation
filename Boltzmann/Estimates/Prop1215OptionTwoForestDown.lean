module

public import Boltzmann.Molecule.Cutting.Prop133DownCountedReplay

/-!
# The same original DOWN execution on an Option 2 tree

Replay a counted execution with no Two or pair cuts as its exact sequence
of Three/Four pieces. On a connected forest with at most one degree-three
atom, derive those zero counters from Proposition 12.2, then serialize that
same execution. No output count, terminal tally or chosen witness is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem step_remaining {st next : DownState M} {B : Finset M.Atom}
    (step : M.DownStep st B next) : next.remaining = st.remaining \ B := by
  cases step <;> ext a <;>
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton,
      Finset.notMem_empty, not_false_eq_true, and_true] <;> tauto

/-- Literal replay of the supplied original DOWN execution, retaining
every nonempty step and its Four counter. -/
theorem q1215_down_singleton_replay
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    {st fin : DownState M} {t f p : ℕ} (run : M.DownCountedRun st fin t f p) :
    t = 0 → p = 0 → M.DownInvariant st →
    ∃ R : M.proposition1217Run,
      R.start = st.remaining ∧ R.remaining = fin.remaining ∧
      M.proposition133DownRecordedRun st R.steps fin ∧ R.fourCount = f ∧
      ∀ sa ∈ R.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 := by
  classical
  have prepend {st next fin : DownState M} {B : Finset M.Atom}
      (step : M.DownStep st B next) (inv : M.DownInvariant st)
      (shape : M.PieceIsThree st.remaining B ∨ M.PieceIsFour st.remaining B)
      (R : M.proposition1217Run) (start : R.start = next.remaining)
      (recorded : M.proposition133DownRecordedRun next R.steps fin)
      (shapes : ∀ sa ∈ R.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2) :
      ∃ Q : M.proposition1217Run,
        Q.start = st.remaining ∧ Q.remaining = R.remaining ∧
        M.proposition133DownRecordedRun st Q.steps fin ∧
        Q.fourCount = R.fourCount + (if decide (M.PieceIsFour st.remaining B) then 1 else 0) ∧
        ∀ sa ∈ Q.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 := by
    have elementary : M.PieceIsElementary st.remaining B :=
      shape.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h)))
    have nonempty : B.Nonempty := by
      have card : B.card = 1 := shape.elim M.card_eq_one_of_pieceIsThree M.card_eq_one_of_pieceIsFour
      exact Finset.card_pos.mp (by omega)
    have subset : B ⊆ st.remaining := fun _ member => M.downMem_remaining_of_mem_cut step inv member
    let Q := M.p1218_upPrependPiece st.remaining B R
      (start.trans (step_remaining step)) subset elementary
    refine ⟨Q, rfl, p1218_upPrependPiece_remaining _ _ _ _ _ _,
      .cut step nonempty recorded, List.countP_cons, ?_⟩
    intro sa member
    change sa ∈ (st.remaining, B) :: R.steps at member
    rcases List.mem_cons.mp member with rfl | member
    · exact shape
    · exact shapes sa member
  induction run with
  | nil st =>
      intro _ _ _
      exact ⟨M.p1218_emptyRun st.remaining, rfl, rfl, .nil st, rfl,
        fun _ member => False.elim (List.not_mem_nil member)⟩
  | @bookkeeping st next fin B t f p step empty tail ih =>
      intro zeroT zeroP inv
      obtain ⟨R, start, finish, recorded, four, shapes⟩ := ih zeroT zeroP (step.downInvariant inv)
      have unchanged : next.remaining = st.remaining := by
        simpa only [empty, Finset.sdiff_empty] using step_remaining step
      exact ⟨R, start.trans unchanged, finish, .bookkeeping step empty recorded, four, shapes⟩
  | cutTwo _ _ _ _ _ => intro impossible; omega
  | @cutThree st next fin B t f p n step singleton degree tail ih =>
      intro zeroT zeroP inv
      obtain ⟨R, start, finish, recorded, four, shapes⟩ := ih zeroT zeroP (step.downInvariant inv)
      have three : M.PieceIsThree st.remaining B := singleton.symm ▸
        M.pieceIsThree_of_degreeIn_eq_three path regular degree
      obtain ⟨Q, qStart, qFinish, qRecorded, qFour, qShapes⟩ :=
        prepend step inv (Or.inl three) R start recorded shapes
      have notFour : ¬ M.PieceIsFour st.remaining B := by
        rintro ⟨a, equal, deg⟩
        have same : n = a := Finset.singleton_inj.mp (singleton.symm.trans equal)
        subst a
        rw [singleton, M.pieceDegree_eq_degreeIn path regular (Finset.mem_singleton_self n)] at deg
        omega
      refine ⟨Q, qStart, qFinish.trans finish, qRecorded, ?_, qShapes⟩
      simpa only [four, notFour, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero] using qFour
  | @cutFour st next fin B t f p n step singleton degree tail ih =>
      intro zeroT zeroP inv
      obtain ⟨R, start, finish, recorded, four, shapes⟩ := ih zeroT zeroP (step.downInvariant inv)
      have isFour : M.PieceIsFour st.remaining B := singleton.symm ▸
        M.pieceIsFour_of_degreeIn_eq_four path regular degree
      obtain ⟨Q, qStart, qFinish, qRecorded, qFour, qShapes⟩ :=
        prepend step inv (Or.inr isFour) R start recorded shapes
      refine ⟨Q, qStart, qFinish.trans finish, qRecorded, ?_, qShapes⟩
      simpa only [four, isFour, decide_true, ite_true] using qFour
  | cutPair _ _ _ _ _ => intro _ impossible; omega

/-- Original DOWN on a connected forest with at most one degree-three
atom constructs a complete tally consisting only of Three and Four pieces. -/
theorem q1215_option2_forest_down_tally
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (connected : M.IsOvConnected Finset.univ) (nonempty : (Finset.univ : Finset M.Atom).Nonempty)
    (noBottom : M.NoCBottomFixedEnd)
    (forest : M.IsForestIn path.bondOrientation Finset.univ)
    (degrees : ∀ a : M.Atom, M.degreeIn Finset.univ a = 3 ∨ M.degreeIn Finset.univ a = 4)
    (marks : (M.degreeThreeAtoms Finset.univ).card ≤ 1) :
    ∃ (fin : DownState M) (f : ℕ) (T : M.proposition1217Tally),
      M.DownCountedRun M.initialDownState fin 0 f 0 ∧ fin.remaining = ∅ ∧
      T.start = Finset.univ ∧ M.proposition133DownRecordedRun M.initialDownState T.steps fin ∧
      T.fourCount = f ∧ f ≤ 1 ∧ (f = 1 ↔ M.IsFull) ∧
      ∀ sa ∈ T.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 := by
  classical
  have invariant : M.DownInvariant M.initialDownState :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun n equal => False.elim ((Finset.singleton_ne_empty n) equal.symm)⟩
  have mono := M.monoDownProperty_initialDownState noBottom
  obtain ⟨fin, t, f, p, run, empty⟩ :=
    M.downExists_countedRun path acyclic regular top bottom M.initialDownState invariant mono
  have components : M.bondComponentNumber Finset.univ = 1 :=
    le_antisymm (M.bondComponentNumber_univ_le_one_of_isOvConnected path connected)
      (M.one_le_bondComponentNumber_univ nonempty)
  have tree : M.IsTreeMolecule := by
    apply (M.bondCount_add_one_eq_card_iff_isTree path connected).mp
    unfold IsForestIn recollisionNumber at forest
    rw [M.bondNumberWithin_univ, components] at forest
    have same : M.stateBondCount Finset.univ = M.bondCount := by
      rw [M.bondCount_univ_eq_card_bondEdges]
      rfl
    rw [same]
    omega
  obtain ⟨zeroT, zeroP, bound⟩ := M.downProposition1223_second path acyclic regular top bottom
    noTwo connected noBottom nonempty run empty degrees tree marks
  obtain ⟨R, start, finish, recorded, four, shapes⟩ :=
    q1215_down_singleton_replay path regular run zeroT zeroP invariant
  have iffFull : f = 1 ↔ M.IsFull := by
    constructor
    · intro one
      exact M.downIsFull_of_countFour_pos path acyclic regular top bottom connected run
        invariant mono (by omega)
    · intro full
      exact M.downTrace_count_eq_one_of_isFull path acyclic regular top bottom connected
        full nonempty noBottom (M.downTrace_of_countedRun path regular run) empty
  let T : M.proposition1217Tally := { toproposition1217Run := R, complete := finish.trans empty }
  have runZero : M.DownCountedRun M.initialDownState fin 0 f 0 := by
    simpa only [zeroT, zeroP] using run
  exact ⟨fin, f, T, runZero, empty, start, recorded, four, bound, iffFull, shapes⟩

end Boltzmann.HardSphere
