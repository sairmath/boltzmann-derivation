module

public import Boltzmann.Molecule.Cutting.Prop1218LowerNativeShapes
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreeTwo
public import Boltzmann.Molecule.Cutting.Prop1218LowerOriginalRun

/-!
# Replay of an actual free-output tally on its original input

The literal atom map preserves every Two/Three/Four/33 piece, including
MAINUD's upper Two cleanup. Replay the given tally's exact list while
retaining all atoms outside the selected free output. This constructs an
original chronological run, with its exact endpoint and Four count.
No new execution, goodness premise or numerical bound is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- A Two singleton on any later state of an actual free output keeps
its original degree and fixed-side condition under the literal decoder. -/
theorem p1218_actual_free_twoAt
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A D : Finset data.incidence.Atom) (inside : D ⊆ A) :
    let M := data.incidence
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun b => decode b ∉ D)
    ∀ a : F.incidence.Atom, decode a ∉ D → F.incidence.PieceIsTwoAt V {a} a →
      M.PieceIsTwoAt (Finset.univ \ D) {decode a} (decode a) := by
  intro M F atoms decode V a survives two
  let wfF := generalCutOutputData_wellFormed data wf A true
  let ports := generalCutOutputPortEquiv data wf A true
  have regF := generalCutOutputData_isRegular data wf A regular true
  obtain ⟨kinds, owners, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf A true
  have degree : M.degreeIn (Finset.univ \ D) (decode a) = 2 :=
    (p1218_actual_free_output_degree_sdiff data wf A D inside a).symm.trans
      ((F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regF
        (Finset.mem_singleton_self a)).symm.trans two.1)
  apply M.pieceIsTwoAt_of_degreeIn_two wf.linePathWellFormed wf.parentAcyclic regular
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, survives⟩) degree
  intro hC
  have nativeKind : F.incidence.atomKind a = .C := (kinds a).trans hC
  have liftFixed (q : M.Port) (qOwner : M.portAtom q = decode a)
      (qFixed : M.portForm (Finset.univ \ D) q = .nonemptyEnd .fixed) :
      ∃ p : F.incidence.Port,
        p ∈ F.incidence.fixedPiecePortsAt V {a} a ∧ F.incidence.portSide p = M.portSide q := by
    have selected : decide (M.portAtom q ∈ A) = true := by
      rw [qOwner]
      exact (atoms a).property
    let p := ports.symm ⟨q, selected⟩
    have decoded : (ports p).val = q :=
      congrArg Subtype.val (ports.apply_symm_apply ⟨q, selected⟩)
    have owner : F.incidence.portAtom p = a := by
      apply atoms.injective
      apply Subtype.ext
      exact (owners p).symm.trans ((congrArg M.portAtom decoded).trans qOwner)
    have fixed : F.incidence.portForm V p = .nonemptyEnd .fixed := by
      apply (p1218_actual_free_output_fixed_sdiff_iff data wf A D inside p).mpr
      rwa [decoded]
    refine ⟨p, ?_, (sides p).trans (congrArg M.portSide decoded)⟩
    rw [F.incidence.fixedPiecePortsAt_eq wfF.linePathWellFormed regF
      (Finset.mem_singleton_self a)]
    exact (F.incidence.mem_fixedPortsIn _ _ _).mpr ⟨owner, fixed⟩
  rcases two.2.1 nativeKind with top | bottom
  · refine ⟨.top, fun q owner fixed => ?_⟩
    obtain ⟨p, member, side⟩ := liftFixed q owner fixed
    exact side.symm.trans (top p member)
  · refine ⟨.bottom, fun q owner fixed => ?_⟩
    obtain ⟨p, member, side⟩ := liftFixed q owner fixed
    exact side.symm.trans (bottom p member)

/-- Replay the exact native free-output tally on the original input.
The selected output is exhausted, its complement survives, and every
piece and Four count comes from the same mapped chronological list. -/
theorem p1218_actual_free_tally_original_run
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) :
    let M := data.incidence
    let G := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : G.incidence.Atom => (atoms a).val
    ∀ tally : G.incidence.proposition1217Tally,
      tally.start = Finset.univ →
      (∀ sa ∈ tally.steps, G.incidence.PieceIsTwo sa.1 sa.2 ∨ G.incidence.PieceIsThree sa.1 sa.2 ∨
        G.incidence.PieceIsFour sa.1 sa.2 ∨ G.incidence.PieceIsThirtyThree sa.1 sa.2) →
      ∃ R : M.proposition1217Run,
        R.start = Finset.univ ∧ R.remaining = Finset.univ \ A ∧
        R.steps = tally.steps.map (fun sa => (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) ∧
        R.fourCount = tally.fourCount ∧
        (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
        (∀ sa ∈ R.steps, sa.2 ⊆ A) := by
  classical
  intro M G atoms decode tally start shapes
  let state := fun V : Finset G.incidence.Atom => Finset.univ \ (A \ V.image decode)
  let entry := fun sa : Finset G.incidence.Atom × Finset G.incidence.Atom =>
    (state sa.1, sa.2.image decode)
  have injective : Function.Injective decode := fun _ _ equal => atoms.injective (Subtype.ext equal)
  have selected (a : G.incidence.Atom) : decode a ∈ A := of_decide_eq_true (atoms a).property
  have imageMember (V : Finset G.incidence.Atom) (a : G.incidence.Atom) :
      decode a ∈ V.image decode ↔ a ∈ V := by
    constructor
    · rintro member
      obtain ⟨b, inV, equal⟩ := Finset.mem_image.mp member
      exact injective equal ▸ inV
    · intro member
      exact Finset.mem_image.mpr ⟨a, member, rfl⟩
  have whole : (Finset.univ.image decode : Finset M.Atom) = A := by
    ext a
    constructor
    · intro member
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp member
      exact selected b
    · intro member
      let b := atoms.symm ⟨a, decide_eq_true member⟩
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _,
        congrArg Subtype.val (atoms.apply_symm_apply ⟨a, decide_eq_true member⟩)⟩
  have nativeState (V : Finset G.incidence.Atom) :
      (Finset.univ.filter (fun a => decode a ∉ A \ V.image decode)) = V := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected a, true_and, imageMember, not_not]
  have difference (V B : Finset G.incidence.Atom) :
      state (V \ B) = state V \ B.image decode := by
    change Finset.univ \ (A \ (V \ B).image decode) = (Finset.univ \ (A \ V.image decode)) \ B.image decode
    rw [Finset.image_sdiff V B injective]
    ext a
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨inS, keep⟩
      refine ⟨⟨inS, fun bad => keep ⟨bad.1, fun live => bad.2 live.1⟩⟩, ?_⟩
      intro inB
      obtain ⟨b, _, equal⟩ := Finset.mem_image.mp inB
      exact keep ⟨equal ▸ selected b, fun live => live.2 inB⟩
    · rintro ⟨⟨inS, keep⟩, outside⟩
      exact ⟨inS, fun bad => keep ⟨bad.1, fun live => bad.2 ⟨live, outside⟩⟩⟩
  have facts (sa : Finset G.incidence.Atom × Finset G.incidence.Atom)
      (member : sa ∈ tally.steps) :
      (G.incidence.PieceIsFour sa.1 sa.2 ↔ M.PieceIsFour (entry sa).1 (entry sa).2) ∧
      (M.PieceIsTwo (entry sa).1 (entry sa).2 ∨ M.PieceIsThree (entry sa).1 (entry sa).2 ∨ M.PieceIsFour (entry sa).1 (entry sa).2 ∨
        M.PieceIsThirtyThree (entry sa).1 (entry sa).2) := by
    have contained : sa.2 ⊆ Finset.univ.filter (fun a => decode a ∉ A \ sa.1.image decode) := by
      rw [nativeState]
      exact tally.piece_subset sa member
    have comparison := p1218_lower_actual_free_piece_shapes data wf regular A
      (A \ sa.1.image decode) Finset.sdiff_subset sa.2 contained
    change (G.incidence.PieceIsFour
        (Finset.univ.filter (fun a => decode a ∉ A \ sa.1.image decode)) sa.2 ↔
        M.PieceIsFour (entry sa).1 (entry sa).2) ∧ _ at comparison
    rw [nativeState] at comparison
    refine ⟨comparison.1, ?_⟩
    rcases shapes sa member with two | other
    · obtain ⟨a, single, atTwo⟩ := two
      have native : G.incidence.PieceIsTwoAt sa.1 {a} a := by rwa [single] at atTwo
      have selectedA : a ∈ sa.1 := tally.piece_subset sa member (by rw [single]; simp)
      have survives : decode a ∉ A \ sa.1.image decode :=
        fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr ⟨a, selectedA, rfl⟩)
      have pulled := p1218_actual_free_twoAt data wf regular A
        (A \ sa.1.image decode) Finset.sdiff_subset a survives
        (by rwa [nativeState])
      exact Or.inl ⟨decode a, by change sa.2.image decode = {decode a}; rw [single, Finset.image_singleton],
        by simpa only [entry, state, single, Finset.image_singleton] using pulled⟩
    · exact Or.inr (comparison.2 other)
  let R : M.proposition1217Run :=
    { start := state tally.start
      steps := tally.steps.map entry
      piece_subset := by
        intro sa member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        intro a cut
        obtain ⟨b, bCut, rfl⟩ := Finset.mem_image.mp cut
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun removed =>
          (Finset.mem_sdiff.mp removed).2
            (Finset.mem_image.mpr ⟨b, tally.piece_subset old oldMember bCut, rfl⟩)⟩
      elementary := by
        intro sa member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        rcases (facts old oldMember).2 with two | three | four | pair
        · exact M.pieceIsElementary_of_pieceIsTwo two
        · exact M.pieceIsElementary_of_pieceIsThree three
        · exact M.pieceIsElementary_of_pieceIsFour four
        · exact M.pieceIsElementary_of_pieceIsThirtyThree pair
      chain := by
        apply List.isChain_map_of_isChain entry _ tally.chain
        intro sa sb link
        change state sb.1 = state sa.1 \ sa.2.image decode
        rw [link, difference]
      head := by
        intro sa member
        have mapped : (tally.steps.map entry).head? = some sa := member
        rw [List.head?_map] at mapped
        obtain ⟨old, oldHead, rfl⟩ := Option.map_eq_some_iff.mp mapped
        change state old.1 = state tally.start
        rw [tally.head old oldHead] }
  have remaining (V : Finset G.incidence.Atom)
      (steps : List (Finset G.incidence.Atom × Finset G.incidence.Atom)) :
      M.proposition1217Remaining (state V) (steps.map entry) =
        state (G.incidence.proposition1217Remaining V steps) := by
    induction steps generalizing V with
    | nil => rfl
    | cons sa rest ih =>
        change M.proposition1217Remaining (state V \ sa.2.image decode) (rest.map entry) =
          state (G.incidence.proposition1217Remaining (V \ sa.2) rest)
        rw [← difference]
        exact ih (V \ sa.2)
  refine ⟨R, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · change state tally.start = Finset.univ
    rw [start]
    change Finset.univ \ (A \ Finset.univ.image decode) = Finset.univ
    rw [whole, Finset.sdiff_self, Finset.sdiff_empty]
  · change M.proposition1217Remaining (state tally.start) (tally.steps.map entry) = Finset.univ \ A
    rw [remaining, tally.complete]
    simp only [state, Finset.image_empty, Finset.sdiff_empty]
  · change (tally.steps.map entry).countP (fun sa => decide (M.PieceIsFour sa.1 sa.2)) =
      tally.steps.countP (fun sa => decide (G.incidence.PieceIsFour sa.1 sa.2))
    rw [List.countP_map]
    apply List.countP_congr
    intro sa member
    simpa only [Function.comp_apply, decide_eq_true_eq] using (facts sa member).1.symm
  · intro sa member
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
    exact (facts old oldMember).2

  · intro sa member a alive
    obtain ⟨old, _, rfl⟩ := List.mem_map.mp member
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp alive
    exact selected b


end Boltzmann.Molecule.RawIncidence
