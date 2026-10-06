module

public import Boltzmann.Molecule.Section14RecordedClusterReplay
public import Boltzmann.Molecule.Section14ReplaySingletonDegrees
public import Boltzmann.Molecule.Section14RunPrefix
public import Boltzmann.Molecule.Section14RunFirstPairGood
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreeDegree

/-!
# The supplied native first pair gives a good original replay block

Replay the very tally containing the first pair, preserve its Three
prefix through both actual atom maps, and construct free-reference
witnesses on the original run. Native degree four at the pair's initial
atoms gives initially nonfixed original ports. Original contact phases
then give original Definition 9.4 good counts in both subcases.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular
noncomputable section

/-- The original replay of the specified native first-pair tally has a
good piece in both subcases, read on original regular-contact support. -/
theorem section14_replayed_first_pair_witnesses
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    {d : ℕ} (epsilon : ℝ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d data.incidence))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    let B := Finset.univ.filter (fun a => decode a ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    ∀ (T : free.incidence.proposition1217Tally), T.start = Finset.univ →
    (∀ entry ∈ T.steps, ¬ free.incidence.PieceIsThirtyThreeB entry.1 entry.2 ∧
      ¬ free.incidence.PieceIsFour entry.1 entry.2 ∧ ¬ free.incidence.PieceIsFortyFour entry.1 entry.2) →
    ∀ (pre post : List (Finset free.incidence.Atom × Finset free.incidence.Atom))
      (V C : Finset free.incidence.Atom),
    T.steps = pre ++ (V, C) :: post →
    (∀ entry ∈ pre, free.incidence.PieceIsThree entry.1 entry.2) →
    free.incidence.PieceIsThirtyThreeA V C →
    (∀ a ∈ C, free.incidence.degreeIn Finset.univ a = 4) →
    ∃ R : data.incidence.proposition1217Run,
      ∃ first second : Section14FreeReference data.incidence R.steps,
      ∃ _pair : Section14FirstPairWitness data.incidence R.steps first.port second.port,
      R.start = S ∧ R.remaining = S \ A ∧ R.fourCount = 0 ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge first.port)
        (data.incidence.portEdge second.port) ∧
      ∀ (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (index : Fin 2),
        let ctx : GoodnessContext d data.incidence := ⟨epsilon,
          support ∩ nearFarCases d data.incidence epsilon
            (data.incidence.portEdge first.port) (data.incidence.portEdge second.port) index, links, layers⟩
        1 ≤ ctx.goodCount (data.incidence.section14RecordedPieces R.steps) := by
  intro fixed wfFixed atoms decode B free T start excluded pre post V C record threes pair initialFour
  let freeAtoms := generalCutOutputAtomEquiv fixed wfFixed B true
  let freeDecode := fun a : free.incidence.Atom => (freeAtoms a).val
  let M := data.incidence
  let freeEntry := fun sa : Finset free.incidence.Atom × Finset free.incidence.Atom =>
    (Finset.univ \ (B \ sa.1.image freeDecode), sa.2.image freeDecode)
  let entry := fun sa : Finset free.incidence.Atom × Finset free.incidence.Atom =>
    ((freeEntry sa).1.image decode, (freeEntry sa).2.image decode)
  obtain ⟨nativeR, R, _, _, nativeSteps, rStart, rEnd, rSteps, rFour, shapes⟩ :=
    section14_recorded_cluster_original_replay data wf regular S A inside T start excluded
  have mapped : R.steps = T.steps.map entry := by
    rw [rSteps, nativeSteps, List.map_map]
    rfl
  have replayRecord : R.steps = pre.map entry ++ entry (V, C) :: post.map entry := by
    rw [mapped, record, List.map_append, List.map_cons]
  obtain ⟨P, pStart, pSteps, pEnd⟩ := M.section14_run_prefix R
    (pre.map entry) (entry (V, C)) (post.map entry) replayRecord
  have preMember (sa : Finset free.incidence.Atom × Finset free.incidence.Atom) (member : sa ∈ pre) :
      sa ∈ T.steps := by
    rw [record]; exact List.mem_append_left _ member
  have regFixed := generalCutOutputData_isRegular data wf Sᶜ regular false
  have prefixThree : ∀ sa ∈ P.steps, M.PieceIsThree sa.1 sa.2 := by
    intro sa member
    rw [pSteps] at member
    obtain ⟨source, inPre, rfl⟩ := List.mem_map.mp member
    have sourceThree := section14_free_replay_three fixed wfFixed regFixed B source.1 source.2 (threes source inPre)
    have selected : freeEntry source ∈ nativeR.steps := by
      rw [nativeSteps]
      exact List.mem_map.mpr ⟨source, preMember source inPre, rfl⟩
    exact section14_fixed_replay_three data wf regular S (freeEntry source).1 (freeEntry source).2
      (nativeR.piece_subset _ selected) sourceThree
  have pairMember : entry (V, C) ∈ R.steps := by
    rw [replayRecord]; exact List.mem_append_right _ List.mem_cons_self
  have injective : Function.Injective decode := fun _ _ equal => atoms.injective (Subtype.ext equal)
  have freeInjective : Function.Injective freeDecode := fun _ _ equal => freeAtoms.injective (Subtype.ext equal)
  have twoAtoms : (entry (V, C)).2.card = 2 := by
    change ((C.image freeDecode).image decode).card = 2
    rw [Finset.card_image_of_injective _ injective, Finset.card_image_of_injective _ freeInjective]
    exact free.incidence.card_eq_two_of_pieceIsThirtyThree pair.1
  have originalPair : M.PieceIsThirtyThreeA (entry (V, C)).1 (entry (V, C)).2 := by
    rcases shapes _ pairMember with two | three | pair
    · have one := M.card_eq_one_of_pieceIsTwo two; omega
    · have one := M.card_eq_one_of_pieceIsThree three; omega
    · exact pair
  have originalInitial : ∀ port : M.Port, M.portAtom port ∈ (entry (V, C)).2 →
      M.portForm P.start port ≠ .nonemptyEnd .fixed := by
    intro port selected form
    change M.portAtom port ∈ (C.image freeDecode).image decode at selected
    obtain ⟨aFixed, inFixed, owner⟩ := Finset.mem_image.mp selected
    obtain ⟨a, inC, toFixed⟩ := Finset.mem_image.mp inFixed
    have nativeDegree := p1218_stageFour_second_free_degree data wf regular S A inside a
    change free.incidence.degreeIn Finset.univ a = M.degreeIn S (decode (freeDecode a)) at nativeDegree
    have value : M.degreeIn S (M.portAtom port) = 4 := by
      rw [← owner, ← toFixed]
      exact nativeDegree.symm.trans (initialFour a inC)
    have count := M.degreeIn_add_card_fixedPortsIn wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts S (M.portAtom port)
    have fixedHere : port ∈ M.fixedPortsIn S (M.portAtom port) := by
      apply (M.mem_fixedPortsIn _ _ _).mpr
      exact ⟨rfl, by simpa only [pStart, rStart] using form⟩
    have positive := Finset.card_pos.mpr ⟨port, fixedHere⟩
    omega
  have originalRecord : R.steps = P.steps ++ (P.remaining, (entry (V, C)).2) :: post.map entry := by
    rw [pSteps, pEnd]
    exact replayRecord
  obtain ⟨first, second, pairWitness, notSame, good⟩ := M.section14_run_first_pair_witnesses wf.linePathWellFormed wf.parentAcyclic
    regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo R P originalRecord prefixThree
    (pEnd.symm ▸ originalPair) originalInitial epsilon presentations support contacts
  let extend (ref : Section14FreeReference M P.steps) : Section14FreeReference M R.steps :=
    ⟨ref.before, ref.remaining, ref.creator,
      ref.after ++ (P.remaining, (entry (V, C)).2) :: post.map entry, ref.port,
      by
        have appended := congrArg (fun rows : List (Finset M.Atom × Finset M.Atom) =>
          rows ++ (P.remaining, (entry (V, C)).2) :: post.map entry) ref.record
        exact originalRecord.trans (by simpa only [List.append_assoc, List.cons_append] using appended),
      ref.three, ref.owner, ref.free, ref.later_nonserial⟩
  exact ⟨R, extend first, extend second, pairWitness, rStart, rEnd, rFour, shapes, notSame, good⟩

/-- The existing full-run reference API projects the SAME pair witness. -/
theorem section14_replayed_first_pair_good_references
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    {d : ℕ} (epsilon : ℝ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d data.incidence))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    let B := Finset.univ.filter (fun a => decode a ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    ∀ (T : free.incidence.proposition1217Tally), T.start = Finset.univ →
    (∀ entry ∈ T.steps, ¬ free.incidence.PieceIsThirtyThreeB entry.1 entry.2 ∧
      ¬ free.incidence.PieceIsFour entry.1 entry.2 ∧ ¬ free.incidence.PieceIsFortyFour entry.1 entry.2) →
    ∀ (pre post : List (Finset free.incidence.Atom × Finset free.incidence.Atom))
      (V C : Finset free.incidence.Atom),
    T.steps = pre ++ (V, C) :: post →
    (∀ entry ∈ pre, free.incidence.PieceIsThree entry.1 entry.2) →
    free.incidence.PieceIsThirtyThreeA V C →
    (∀ a ∈ C, free.incidence.degreeIn Finset.univ a = 4) →
    ∃ R : data.incidence.proposition1217Run,
      ∃ first second : Section14FreeReference data.incidence R.steps,
      R.start = S ∧ R.remaining = S \ A ∧ R.fourCount = 0 ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge first.port)
        (data.incidence.portEdge second.port) ∧
      ∀ (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (index : Fin 2),
        let ctx : GoodnessContext d data.incidence := ⟨epsilon,
          support ∩ nearFarCases d data.incidence epsilon
            (data.incidence.portEdge first.port) (data.incidence.portEdge second.port) index, links, layers⟩
        1 ≤ ctx.goodCount (data.incidence.section14RecordedPieces R.steps) := by
  intro fixed wfFixed atoms decode B free T start excluded pre post V C record threes pair initialFour
  obtain ⟨R, first, second, _pair, rStart, rEnd, rFour, shapes, notSame, good⟩ :=
    section14_replayed_first_pair_witnesses data wf regular noTwo S A inside
      epsilon presentations support contacts T start excluded pre post V C record threes pair initialFour
  exact ⟨R, first, second, rStart, rEnd, rFour, shapes, notSame, good⟩

/-- The unchanged edge-only replay result projects the same full-run
reference witnesses used for the native near-position gains. -/
theorem section14_replayed_first_pair_good
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    {d : ℕ} (epsilon : ℝ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d data.incidence))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    let B := Finset.univ.filter (fun a => decode a ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    ∀ (T : free.incidence.proposition1217Tally), T.start = Finset.univ →
    (∀ entry ∈ T.steps, ¬ free.incidence.PieceIsThirtyThreeB entry.1 entry.2 ∧
      ¬ free.incidence.PieceIsFour entry.1 entry.2 ∧ ¬ free.incidence.PieceIsFortyFour entry.1 entry.2) →
    ∀ (pre post : List (Finset free.incidence.Atom × Finset free.incidence.Atom))
      (V C : Finset free.incidence.Atom),
    T.steps = pre ++ (V, C) :: post →
    (∀ entry ∈ pre, free.incidence.PieceIsThree entry.1 entry.2) →
    free.incidence.PieceIsThirtyThreeA V C →
    (∀ a ∈ C, free.incidence.degreeIn Finset.univ a = 4) →
    ∃ (R : data.incidence.proposition1217Run) (first second : data.incidence.Edge),
      R.start = S ∧ R.remaining = S \ A ∧ R.fourCount = 0 ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      ∀ (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (index : Fin 2),
        let ctx : GoodnessContext d data.incidence := ⟨epsilon,
          support ∩ nearFarCases d data.incidence epsilon first second index, links, layers⟩
        1 ≤ ctx.goodCount (data.incidence.section14RecordedPieces R.steps) := by
  intro fixed wfFixed atoms decode B free T start excluded pre post V C record threes pair initialFour
  obtain ⟨R, first, second, rStart, rEnd, rFour, shapes, _, good⟩ :=
    section14_replayed_first_pair_good_references data wf regular noTwo S A inside
      epsilon presentations support contacts T start excluded pre post V C record threes pair initialFour
  exact ⟨R, data.incidence.portEdge first.port, data.incidence.portEdge second.port,
    rStart, rEnd, rFour, shapes, good⟩

end
end Boltzmann.Molecule.RawIncidence
