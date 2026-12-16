module

public import Boltzmann.Molecule.Cutting.ToyThreeCompAllSweep
public import Boltzmann.Molecule.Cutting.ToyThreeCompAllCleanup
public import Boltzmann.Molecule.Cutting.ToyThreeCompPhaseSplit
public import Boltzmann.Molecule.Cutting.ToyThreeCompPartition
public import Boltzmann.Molecule.Cutting.ToyThreeCompTrace

/-!
# Every actual two-mark core of 3COMPUP

Locked source: printed pages 115–118, Definition 11.17(1)–(5) and
equation (11.12). The sweep and degree-two cleanup below are supplied
actual runs. Their original choice, states, cuts and order are retained.
The existing UP transport changes only empty-focus bookkeeping anchors;
its ordered nonempty observations justify the exact source piece counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Every supplied two-mark sweep, its actual finish step, and the supplied
degree-two cleanup up to its stopping rule cut precisely the existing
marked closure. They admit a genuine UP trace preserving all ordered
nonempty pre-cut carriers and cuts. -/
theorem toyThreeComp_core_trace_of_runs (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (S A : Finset M.Atom) (hnoTop : M.NoCTopFixedEndIn S S)
    (hAbottom : M.ToyNoBottomIn S A)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (htwo : (A ∩ M.toyDegreeThreeAtoms S).card = 2)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    {sweep cleanup : List (ToyThreeCompState M × Finset M.Atom)}
    {mid fin : ToyThreeCompState M}
    (hsweep : M.ToyThreeCompRun ⟨⟨S, ∅, ∅⟩, A, .twoMarkSweep⟩ sweep mid)
    (hsweepStage : ∀ entry ∈ sweep, entry.1.stage = .twoMarkSweep)
    (hmidStage : mid.stage = .twoMarkSweep)
    (hfinish : M.ToyThreeCompStep mid ∅ ⟨⟨mid.up.remaining, ∅, ∅⟩, ∅, .cleanup⟩)
    (hcleanup : M.ToyThreeCompRun
      ⟨⟨mid.up.remaining, ∅, ∅⟩, ∅, .cleanup⟩ cleanup fin)
    (hcleanupStage : ∀ entry ∈ cleanup, entry.1.stage = .cleanup)
    (hfinStage : fin.stage = .cleanup)
    (hnoTwo : ∀ n ∈ fin.up.remaining, M.degreeIn fin.up.remaining n ≠ 2) :
    let steps := (M.toyThreeCompInitial S, ∅) :: sweep ++ (mid, ∅) :: cleanup
    ∃ rawSteps rawFin,
      M.ToyThreeCompRun (M.toyThreeCompInitial S) steps fin ∧
      M.ToyUpRun ⟨S, ∅, ∅⟩ rawSteps rawFin ∧
      fin.up.remaining = S \ M.toyThreeClosure S A ∧ fin.up.focus = ∅ ∧
      rawFin.remaining = fin.up.remaining ∧ rawFin.focus = ∅ ∧
      M.NoCTopFixedEndIn fin.up.remaining fin.up.remaining ∧
      (∀ entry ∈ steps, entry.2.Nonempty →
        M.PieceIsElementary entry.1.up.remaining entry.2) ∧
      (∀ entry ∈ rawSteps, entry.1.focus ⊆ A) ∧
      ((steps.map fun e => (e.1.up.remaining, e.2)).filter fun e => e.2.Nonempty) =
        ((rawSteps.map fun e => (e.1.remaining, e.2)).filter fun e => e.2.Nonempty) := by
  classical
  dsimp only
  have hmarked : ∃ n ∈ A, M.degreeIn S n = 3 := by
    obtain ⟨n, hn⟩ := Finset.card_pos.mp (show 0 < (A ∩ M.toyDegreeThreeAtoms S).card by omega)
    exact ⟨n, (Finset.mem_inter.mp hn).1,
      ((M.mem_toyDegreeThreeAtoms S n).mp (Finset.mem_inter.mp hn).2).2⟩
  have hA : A.Nonempty := ⟨hmarked.choose, hmarked.choose_spec.1⟩
  let start : ToyThreeCompState M := ⟨⟨S, ∅, ∅⟩, A, .twoMarkSweep⟩
  have huinv : M.UpInvariant start.up :=
    ⟨by simp [start], Or.inl ⟨rfl, rfl⟩,
      fun n hn => False.elim ((Finset.singleton_ne_empty n) hn.symm)⟩
  have hmono : M.MonoProperty start.up := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp [start] at hp
    · simpa only [start, Finset.empty_sdiff, Finset.sdiff_empty] using hnoTop
  have hinv : M.ToyThreeCompSweepInvariant S A start :=
    ⟨Or.inl rfl, rfl, Finset.Subset.refl _, by simp [start], huinv, hmono⟩
  obtain ⟨hupsweep, hmid, hsweepEntries⟩ := hsweep.sweep_spec M hpath hacyclic hC
    htop hbottom hAbottom.1 hAconn hmarked hAbottom hinv
    (fun entry he => Or.inl (hsweepStage entry he)) (Or.inl hmidStage)
  have hsweepFocus : ∀ entry ∈ sweep, entry.1.up.focus ⊆ A := by
    intro entry he atom ha
    exact (Finset.mem_inter.mp ((hsweepEntries entry he).focus ha)).2
  have hcomp : S \ M.toyThreeClosure S A ⊆ mid.up.remaining :=
    hupsweep.threeComp_complement_survives M hpath hacyclic hC h104 hAbottom.1
      hforest hA hAconn hdeg huinv (by
        intro entry he
        obtain ⟨old, hold, rfl⟩ := List.mem_map.mp he
        exact hsweepFocus old hold) (Finset.Subset.refl _) Finset.sdiff_subset
  obtain ⟨_, hmidFocus, hregion, _⟩ := hfinish.sweep_exit (Or.inl hmidStage)
    (by simp [hmidStage])
  have hregionEmpty : mid.up.remaining ∩ A = ∅ := by
    simpa only [hmid.region] using hregion
  let clean : ToyThreeCompState M := ⟨⟨mid.up.remaining, ∅, ∅⟩, ∅, .cleanup⟩
  have hcleanUp : M.UpInvariant clean.up :=
    ⟨by simp [clean], Or.inl ⟨rfl, rfl⟩,
      fun n hn => False.elim ((Finset.singleton_ne_empty n) hn.symm)⟩
  have hcleanMono : M.MonoProperty clean.up := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp [clean] at hp
    · simpa only [clean, hmidFocus, Finset.empty_sdiff, Finset.sdiff_empty] using hmid.mono.2
  have hcleanInv : M.ToyThreeCompCleanupInvariant S A clean :=
    ⟨rfl, rfl, hmid.remaining, hcomp, hcleanUp, hcleanMono⟩
  obtain ⟨hupcleanup, hfin, hcleanupEntries⟩ := hcleanup.cleanup_spec M hpath hacyclic
    hC htop hbottom h104 hAbottom.1 hforest hA hAconn hdeg hcleanInv
    hcleanupStage hfinStage
  have hfinRegion : fin.up.remaining ∩ A = ∅ := by
    apply Finset.subset_empty.mp
    intro atom ha
    exact hregionEmpty ▸ Finset.mem_inter.mpr
      ⟨hcleanup.remaining_subset (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩
  have hrem := M.toyThreeComp_cleanup_remaining_eq hpath hacyclic hC htop hbottom
    hAbottom.1 hfin hfinRegion hnoTwo
  have hcleanupFocus : ∀ entry ∈ cleanup, entry.1.up.focus = ∅ :=
    fun entry he => (hcleanupEntries entry he).focus
  have hcleanupFocus' : ∀ entry ∈ cleanup.map (fun e => (e.1.up, e.2)), entry.1.focus ⊆ A := by
    intro entry he
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp he
    rw [hcleanupFocus old hold]
    exact Finset.empty_subset _
  obtain ⟨rawCleanup, rawFin, hrawCleanup, hrawObs, hrawRem, hrawFocus, hrawFocusAll⟩ :=
    hupcleanup.retarget_empty_focus M (fresh := mid.up) rfl rfl hmidFocus A hcleanupFocus'
  let rawSteps := sweep.map (fun e => (e.1.up, e.2)) ++ rawCleanup
  have hselect : M.ToyThreeCompStep (M.toyThreeCompInitial S) ∅ start :=
    ToyThreeCompStep.select rfl rfl hAbottom hAconn htwo
  refine ⟨rawSteps, rawFin,
    .cons hselect (hsweep.append (.cons hfinish hcleanup)), hupsweep.append hrawCleanup,
    hrem, hfin.focus, hrawRem, hrawFocus.trans hfin.focus, ?_, ?_, ?_, ?_⟩
  · simpa only [hfin.focus, Finset.empty_sdiff, Finset.sdiff_empty] using hfin.mono.2
  · intro entry he hne
    rcases List.mem_cons.mp he with rfl | he
    · exact False.elim (Finset.not_nonempty_empty hne)
    · rcases List.mem_append.mp he with hs | hc
      · exact (hupsweep.entry_spec M hpath hacyclic (M.isRegular_of_isCMolecule hC)
          htop hbottom h104 huinv hmono _ (List.mem_map.mpr ⟨entry, hs, rfl⟩)).2.2 hne
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact False.elim (Finset.not_nonempty_empty hne)
        · exact (hupcleanup.entry_spec M hpath hacyclic (M.isRegular_of_isCMolecule hC)
            htop hbottom h104 hcleanUp hcleanMono _ (List.mem_map.mpr ⟨entry, hc, rfl⟩)).2.2 hne
  · intro entry he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨old, hold, rfl⟩ := List.mem_map.mp he
      exact hsweepFocus old hold
    · exact hrawFocusAll entry he
  · simp only [List.map_cons, List.map_append, List.filter_cons, Finset.not_nonempty_empty,
      decide_false, Bool.false_eq_true, reduceIte, List.filter_append, rawSteps, List.map_map]
    rw [hrawObs]
    simp only [List.map_map, Function.comp_def]

/-- The literal outputs of any supplied source-legal two-mark core satisfy
equation (11.12), contain no `{4}`, and are elementary. The exact closure
complement is its supplied cleanup endpoint, before any one-mark choice. -/
theorem toyThreeComp_core_gain_of_runs (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    (S A : Finset M.Atom) (hnoTop : M.NoCTopFixedEndIn S S)
    (hAbottom : M.ToyNoBottomIn S A)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (htwo : (A ∩ M.toyDegreeThreeAtoms S).card = 2)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    {sweep cleanup : List (ToyThreeCompState M × Finset M.Atom)}
    {mid fin : ToyThreeCompState M}
    (hsweep : M.ToyThreeCompRun ⟨⟨S, ∅, ∅⟩, A, .twoMarkSweep⟩ sweep mid)
    (hsweepStage : ∀ entry ∈ sweep, entry.1.stage = .twoMarkSweep)
    (hmidStage : mid.stage = .twoMarkSweep)
    (hfinish : M.ToyThreeCompStep mid ∅ ⟨⟨mid.up.remaining, ∅, ∅⟩, ∅, .cleanup⟩)
    (hcleanup : M.ToyThreeCompRun
      ⟨⟨mid.up.remaining, ∅, ∅⟩, ∅, .cleanup⟩ cleanup fin)
    (hcleanupStage : ∀ entry ∈ cleanup, entry.1.stage = .cleanup)
    (hfinStage : fin.stage = .cleanup)
    (hnoTwo : ∀ n ∈ fin.up.remaining, M.degreeIn fin.up.remaining n ≠ 2) :
    let steps := (M.toyThreeCompInitial S, ∅) :: sweep ++ (mid, ∅) :: cleanup
    M.ToyThreeCompRun (M.toyThreeCompInitial S) steps fin ∧
      fin.up.remaining = S \ M.toyThreeClosure S A ∧ fin.up.focus = ∅ ∧
      M.NoCTopFixedEndIn fin.up.remaining fin.up.remaining ∧
      (∀ entry ∈ steps, entry.2.Nonempty →
        M.PieceIsElementary entry.1.up.remaining entry.2) ∧
      M.toyUpCount M.PieceIsFour (steps.map fun e => (e.1.up, e.2)) = 0 ∧
      max (1 : ℚ) ((((M.toyThreeAdjacentComponents S A).card : ℚ) - 6) / 2) ≤
        (M.toyUpCount M.PieceIsThirtyThree (steps.map fun e => (e.1.up, e.2)) : ℚ) := by
  classical
  let steps := (M.toyThreeCompInitial S, ∅) :: sweep ++ (mid, ∅) :: cleanup
  obtain ⟨rawSteps, rawFin, hrun, hraw, hrem, hfinFocus, hrawRem,
      _, hfinTop, helem, hfocus, hobs⟩ :=
    M.toyThreeComp_core_trace_of_runs hpath hacyclic hC htop hbottom h104
      S A hnoTop hAbottom hforest hAconn htwo hdeg hsweep hsweepStage hmidStage
      hfinish hcleanup hcleanupStage hfinStage hnoTwo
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
    (steps.map fun e => (e.1.up, e.2)) rawSteps
    (by simpa only [steps, List.map_map, Function.comp_def] using hobs)
  have hcount4 := M.toyUpCount_eq_of_nonempty_observations M.PieceIsFour
    (fun _ cut h => Finset.card_pos.mp (by have := M.card_eq_one_of_pieceIsFour h; omega))
    (steps.map fun e => (e.1.up, e.2)) rawSteps
    (by simpa only [steps, List.map_map, Function.comp_def] using hobs)
  have hg := hraw.toy_equation1112 M hpath hacyclic hC htop hbottom h104 hconn hAbottom
    hforest hAconn hdeg htwo hinv hmono rfl (hrawRem.trans hrem) hfocus
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (A ∩ M.toyDegreeThreeAtoms S).card by omega)
  have hwT := (M.mem_toyDegreeThreeAtoms S w).mp (Finset.mem_inter.mp hw).2
  have hno4 := hraw.four_count_zero_below_marked_source M hpath hacyclic hC htop hbottom
    hconn ⟨w, hwT.1, hwT.2⟩ hinv hmono (Finset.Subset.refl S)
  exact ⟨hrun, hrem, hfinFocus, hfinTop, helem, hcount4.trans hno4, by rwa [hcount33]⟩

end Boltzmann.Molecule.RawIncidence
