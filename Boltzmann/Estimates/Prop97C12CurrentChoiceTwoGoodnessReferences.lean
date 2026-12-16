module

public import Boltzmann.Molecule.Cutting.Definition94
public import Boltzmann.Molecule.Section14FirstPairWitness
public import Boltzmann.Molecule.Section14RunPrefix
public import Boltzmann.Molecule.Section14RecordedClusterReplay
public import Boltzmann.Molecule.Section14ReplaySingletonDegrees
public import Boltzmann.Molecule.Section14UniqueThreeFirstPair
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreeDegree
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases

/-!
# Choice 2 original-reference goodness for the current Definition 9.4

The original near/far proof is extracted on the same recorded components,
reference ports and first pair. Near creates a Three witness; far creates a
ThirtyThreeA witness. Neither case uses the repaired FortyFour reader.
The replay and native-block proofs retain the original source, support,
contact eligibility and chronological order, with no goodness premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular
noncomputable section

theorem GoodnessContext.prop97_current_one_le_goodCount_of_decomposition {M : RawIncidence} {d : ℕ}
    (ctx : GoodnessContext d M) {mol l₁ l₂ : M.CutMolecule} {X : M.CutComponent}
    (hmol : mol = l₁ ++ X :: l₂) (hgood : ctx.IsGood l₁ X) : 1 ≤ ctx.goodCount mol := by
  classical
  unfold GoodnessContext.goodCount
  have hlt : l₁.length < mol.length := by rw [hmol]; simp
  have hget : mol[l₁.length]? = some X := by
    rw [hmol, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  have htake : mol.take l₁.length = l₁ := by rw [hmol, List.take_left]
  have hmem : l₁.length ∈ (List.range mol.length).filter fun i =>
      ∃ X, mol[i]? = some X ∧ ctx.IsGood (mol.take i) X := by
    rw [List.mem_filter, List.mem_range]
    refine ⟨hlt, by simp only [decide_eq_true_eq]; exact ⟨X, hget, by rw [htake]; exact hgood⟩⟩
  exact List.length_pos_of_mem hmem

private theorem reference_get {M : RawIncidence} {steps : List (Finset M.Atom × Finset M.Atom)}
    (ref : Section14FreeReference M steps) :
    steps[ref.before.length]? = some (ref.remaining, {ref.creator}) := by
  have h := congrArg (fun rows => rows[ref.before.length]?) ref.record
  rw [List.getElem?_append_right le_rfl, Nat.sub_self] at h
  exact h

private theorem reference_before {M : RawIncidence} {steps : List (Finset M.Atom × Finset M.Atom)}
    (early late : Section14FreeReference M steps) (order : early.before.length < late.before.length) :
    (early.remaining, {early.creator}) ∈ late.before := by
  have take : steps.take late.before.length = late.before := by
    have h := congrArg (List.take late.before.length) late.record
    rw [List.take_left] at h
    exact h
  rw [← take]
  exact List.mem_of_getElem? ((List.getElem?_take_of_lt order).trans (reference_get early))

private theorem reference_same_position {M : RawIncidence}
    {steps : List (Finset M.Atom × Finset M.Atom)} (first second : Section14FreeReference M steps)
    (equal : first.before.length = second.before.length) :
    first.remaining = second.remaining ∧ first.creator = second.creator := by
  have one := reference_get first
  have two := reference_get second
  rw [equal] at one
  rw [one] at two
  obtain ⟨state, atoms⟩ := Prod.mk.inj (Option.some.inj two)
  exact ⟨state, Finset.singleton_inj.mp atoms⟩

private theorem near_earlier {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {steps : List (Finset M.Atom × Finset M.Atom)} (tail : List (Finset M.Atom × Finset M.Atom))
    (early late : Section14FreeReference M steps) (order : early.before.length < late.before.length)
    {d : ℕ} (ctx : GoodnessContext d M)
    (near : ctx.PositionsNear (M.portEdge late.port) (M.portEdge early.port)) :
    1 ≤ ctx.goodCount (M.section14RecordedPieces (steps ++ tail)) := by
  let X := (CutComponent.remainderOf M late.remaining).piece {late.creator}
  have earlier : GoodnessContext.EarlierLivePort (M.section14RecordedPieces late.before)
      early.creator early.port := by
    refine ⟨(CutComponent.remainderOf M early.remaining).piece {early.creator}, ?_,
      by rw [CutComponent.piece_atoms]; simp, early.owner, early.free.1, ?_⟩
    · exact List.mem_map.mpr ⟨(early.remaining, {early.creator}), reference_before early late order, rfl⟩
    · rw [early.free.2]
      intro impossible; cases impossible
  obtain ⟨fixed, owner, form, kept⟩ := M.section14_three_fixed_port path acyclic regular top bottom late.three
  have good : ctx.IsGood (M.section14RecordedPieces late.before) X := by
    refine Or.inl ⟨(CutComponent.piece_remainderOf_isThree_iff M path acyclic regular _ _).mpr late.three,
      late.creator, by rw [CutComponent.piece_atoms], fixed, kept, owner,
      Or.inl ⟨early.creator, early.port, earlier, Or.inr ⟨late.port, late.free, late.owner, ?_, Or.inl near⟩⟩⟩
    apply late.later_nonserial (fun empty => by simp only [empty, List.length_nil] at order; omega)
      fixed owner form
  apply ctx.prop97_current_one_le_goodCount_of_decomposition (l₁ := M.section14RecordedPieces late.before)
    (l₂ := M.section14RecordedPieces (late.after ++ tail)) (X := X) _ good
  have h := congrArg (fun rows => M.section14RecordedPieces (rows ++ tail)) late.record
  simpa only [section14RecordedPieces, List.append_assoc, List.cons_append, List.map_append, List.map_cons] using h

private theorem near_common {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {steps : List (Finset M.Atom × Finset M.Atom)} (tail : List (Finset M.Atom × Finset M.Atom))
    (first second : Section14FreeReference M steps) (equal : first.before.length = second.before.length)
    (notSame : ¬ M.SameMaximalOvSegment (M.portEdge first.port) (M.portEdge second.port))
    {d : ℕ} (ctx : GoodnessContext d M)
    (near : ctx.PositionsNear (M.portEdge first.port) (M.portEdge second.port)) :
    1 ≤ ctx.goodCount (M.section14RecordedPieces (steps ++ tail)) := by
  obtain ⟨state, creator⟩ := reference_same_position first second equal
  let X := (CutComponent.remainderOf M first.remaining).piece {first.creator}
  have secondFree : X.IsFreePort second.port := by
    change ((CutComponent.remainderOf M first.remaining).piece {first.creator}).IsFreePort second.port
    rw [state, creator]; exact second.free
  have owner : M.portAtom second.port = first.creator := second.owner.trans creator.symm
  have ends : X.EndPairAt first.creator first.port second.port := by
    refine ⟨first.owner, owner, ?_, ⟨first.free.1, .free, first.free.2⟩,
      ⟨secondFree.1, .free, secondFree.2⟩, ?_⟩
    · intro same; exact notSame (same ▸ M.sameMaximalOvSegment_refl _)
    · intro isO serial
      exact notSame (M.sameMaximalOvSegment_of_serialPortsAt (first.owner ▸ isO) serial)
  obtain ⟨fixed, fixedOwner, _, kept⟩ :=
    M.section14_three_fixed_port path acyclic regular top bottom first.three
  have good : ctx.IsGood (M.section14RecordedPieces first.before) X :=
    Or.inl ⟨(CutComponent.piece_remainderOf_isThree_iff M path acyclic regular _ _).mpr first.three,
      first.creator, by rw [CutComponent.piece_atoms], fixed, kept, fixedOwner,
      Or.inr ⟨first.port, second.port, ends, Or.inr (Or.inl near)⟩⟩
  apply ctx.prop97_current_one_le_goodCount_of_decomposition (l₁ := M.section14RecordedPieces first.before)
    (l₂ := M.section14RecordedPieces (first.after ++ tail)) (X := X) _ good
  have h := congrArg (fun rows => M.section14RecordedPieces (rows ++ tail)) first.record
  simpa only [section14RecordedPieces, List.append_assoc, List.cons_append, List.map_append, List.map_cons] using h

/-- The actual two-reference dichotomy gives at least one good piece in
both subcases. All phase equalities refer to the original base support;
no good-piece or numerical count premise is used. -/
theorem prop97_current_choice_two_reference_near_far (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {pre after : List (Finset M.Atom × Finset M.Atom)} {S : Finset M.Atom} {n1 n2 : M.Atom}
    (different : n1 ≠ n2) (pair : M.PieceIsThirtyThreeA S {n1, n2})
    {f1 f2 : M.Port} (owner1 : M.portAtom f1 = n1) (owner2 : M.portAtom f2 = n2)
    (fixed1 : M.portForm S f1 = .nonemptyEnd .fixed) (fixed2 : M.portForm S f2 = .nonemptyEnd .fixed)
    (first second : Section14FreeReference M pre)
    (notSame : ¬ M.SameMaximalOvSegment (M.portEdge first.port) (M.portEdge second.port))
    {d : ℕ} (epsilon : ℝ) (support : Set (Definition94Variables d M))
    (phase1 : ∀ z ∈ support, z.1 (M.portEdge first.port) = z.1 (M.portEdge f1))
    (phase2 : ∀ z ∈ support, z.1 (M.portEdge second.port) = z.1 (M.portEdge f2))
    (links : InitialLinkData M) (layers : LayerData M) (index : Fin 2) :
    let ctx : GoodnessContext d M := ⟨epsilon,
      support ∩ nearFarCases d M epsilon (M.portEdge first.port) (M.portEdge second.port) index, links, layers⟩
    1 ≤ ctx.goodCount (M.section14RecordedPieces (pre ++ (S, {n1, n2}) :: after)) := by
  intro ctx
  fin_cases index
  · have near : ctx.PositionsNear (M.portEdge first.port) (M.portEdge second.port) := fun _ hz => hz.2
    rcases lt_trichotomy first.before.length second.before.length with order | equal | order
    · exact near_earlier path acyclic regular top bottom _ first second order ctx near.symm
    · exact near_common path acyclic regular top bottom _ first second equal notSame ctx near
    · exact near_earlier path acyclic regular top bottom _ second first order ctx near
  · have kept (port : M.Port) (member : M.portAtom port ∈ ({n1, n2} : Finset M.Atom))
        (fixed : M.portForm S port = .nonemptyEnd .fixed) :
        ((CutComponent.remainderOf M S).piece {n1, n2}).IsFixedPort port := by
      refine ⟨member, ?_⟩
      rw [CutComponent.piece_remainderOf_portForm M path acyclic regular _ _ member]
      have h : port ∈ M.fixedPiecePortsAt S {n1, n2} (M.portAtom port) := by
        rw [M.fixedPiecePortsAt_eq path regular member]
        exact (M.mem_fixedPortsIn _ _ _).mpr ⟨rfl, fixed⟩
      exact ((M.mem_fixedPiecePortsAt _ _ _ _).mp h).2
    have good : ctx.IsGood (M.section14RecordedPieces pre)
        ((CutComponent.remainderOf M S).piece {n1, n2}) := by
      refine Or.inr (Or.inl ⟨(CutComponent.piece_remainderOf_isThirtyThreeA_iff M path acyclic regular _ _).mpr pair,
        n1, n2, different, by rw [CutComponent.piece_atoms], f1, f2,
        kept f1 (by rw [owner1]; simp) fixed1, owner1,
        kept f2 (by rw [owner2]; simp) fixed2, owner2, Or.inl ?_⟩)
      intro z hz
      have far := hz.2
      change nearThreshold d epsilon < dist (z.1 (M.portEdge first.port)).1
        (z.1 (M.portEdge second.port)).1 at far
      rw [phase1 z hz.1, phase2 z hz.1] at far
      exact le_of_lt far
    apply ctx.prop97_current_one_le_goodCount_of_decomposition (l₁ := M.section14RecordedPieces pre)
      (l₂ := M.section14RecordedPieces after) _ good
    simp only [section14RecordedPieces, List.map_append, List.map_cons]

/-- The original replay itself has one good piece in each subcase whenever
its first-pair fixed ends were created during its recorded Three prefix. -/
theorem prop97_current_choice_two_run_first_pair_witnesses (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (R P : M.proposition1217Run) {post : List (Finset M.Atom × Finset M.Atom)} {A : Finset M.Atom}
    (steps : R.steps = P.steps ++ (P.remaining, A) :: post)
    (threes : ∀ entry ∈ P.steps, M.PieceIsThree entry.1 entry.2)
    (pair : M.PieceIsThirtyThreeA P.remaining A)
    (initial : ∀ port : M.Port, M.portAtom port ∈ A →
      M.portForm P.start port ≠ .nonemptyEnd .fixed)
    {d : ℕ} (epsilon : ℝ) (presentations : M.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d M))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∃ first second : Section14FreeReference M P.steps,
      ∃ _pair : Section14FirstPairWitness M R.steps first.port second.port,
      ¬ M.SameMaximalOvSegment (M.portEdge first.port) (M.portEdge second.port) ∧
      ∀ (links : InitialLinkData M) (layers : LayerData M) (index : Fin 2),
        let ctx : GoodnessContext d M := ⟨epsilon,
          support ∩ nearFarCases d M epsilon (M.portEdge first.port) (M.portEdge second.port) index, links, layers⟩
        1 ≤ ctx.goodCount (M.section14RecordedPieces R.steps) := by
  obtain ⟨n1, n2, different, atoms, _, degree1, degree2⟩ := pair.1
  have pairMember : (P.remaining, A) ∈ R.steps := by
    rw [steps]; exact List.mem_append_right _ List.mem_cons_self
  have inside := R.piece_subset (P.remaining, A) pairMember
  have fixed (atom : M.Atom) (selected : atom ∈ A) (degree : M.pieceDegree P.remaining A atom = 3) :
      ∃ port : M.Port, M.portAtom port = atom ∧ M.portForm P.remaining port = .nonemptyEnd .fixed := by
    have value : M.degreeIn P.remaining atom = 3 :=
      (M.pieceDegree_eq_degreeIn path regular selected).symm.trans degree
    have count := M.degreeIn_add_card_fixedPortsIn top bottom P.remaining atom
    obtain ⟨port, singleton⟩ := Finset.card_eq_one.mp (by omega : (M.fixedPortsIn P.remaining atom).card = 1)
    refine ⟨port, (M.mem_fixedPortsIn _ _ _).mp ?_⟩
    rw [singleton]; exact Finset.mem_singleton_self _
  obtain ⟨f1, owner1, form1⟩ := fixed n1 (by rw [atoms]; simp) degree1
  obtain ⟨f2, owner2, form2⟩ := fixed n2 (by rw [atoms]; simp) degree2
  have alive1 : M.portAtom f1 ∈ P.remaining := owner1.symm ▸ inside (by rw [atoms]; simp)
  have alive2 : M.portAtom f2 ∈ P.remaining := owner2.symm ▸ inside (by rw [atoms]; simp)
  obtain ⟨first, same1, removed⟩ := M.section14_run_created_reference path acyclic regular
    P threes alive1 (initial f1 (by rw [owner1, atoms]; simp)) form1
  obtain ⟨second, same2, _⟩ := M.section14_run_created_reference path acyclic regular
    P threes alive2 (initial f2 (by rw [owner2, atoms]; simp)) form2
  have pair' : M.PieceIsThirtyThreeA P.remaining {n1, n2} := atoms ▸ pair
  have notSame := M.section14_pair_references_not_same noTwo different pair'.1 removed
    owner1 owner2 first.owner same1 same2
  let witness : Section14FirstPairWitness M R.steps first.port second.port :=
    ⟨P.steps, P.remaining, n1, n2, post,
      by simpa only [atoms] using steps,
      different, pair', f1, f2, owner1, owner2, form1, form2, same1, same2⟩
  refine ⟨first, second, witness, notSame, ?_⟩
  intro links layers index ctx
  have phase1 : ∀ z ∈ support, z.1 (M.portEdge first.port) = z.1 (M.portEdge f1) := by
    intro z selected
    exact (path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment presentations epsilon z (contacts z selected) same1).symm
  have phase2 : ∀ z ∈ support, z.1 (M.portEdge second.port) = z.1 (M.portEdge f2) := by
    intro z selected
    exact (path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment presentations epsilon z (contacts z selected) same2).symm
  have good := M.prop97_current_choice_two_reference_near_far path acyclic regular top bottom different pair'
    owner1 owner2 form1 form2 first second notSame epsilon support phase1 phase2 links layers index (after := post)
  change 1 ≤ ctx.goodCount (M.section14RecordedPieces _) at good
  have recorded : R.steps = P.steps ++ (P.remaining, {n1, n2}) :: post := by
    simpa only [atoms] using steps
  rwa [← recorded] at good

/-- The original replay of the specified native first-pair tally has a
good piece in both subcases, read on original regular-contact support. -/
theorem prop97_current_choice_two_replayed_first_pair_witnesses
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
  obtain ⟨first, second, pairWitness, notSame, good⟩ := M.prop97_current_choice_two_run_first_pair_witnesses wf.linePathWellFormed wf.parentAcyclic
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

/-- A complete recorded one-three native block with a positive pair count
supplies a good original chronological block on original contact support. -/
theorem prop97_current_choice_two_native_block_original_witnesses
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
    ∀ (joining : free.incidence.Atom),
    free.incidence.degreeIn Finset.univ joining = 3 →
    (∀ a : free.incidence.Atom, a ≠ joining → free.incidence.degreeIn Finset.univ a = 4) →
    free.incidence.NoCBottomFixedEnd →
    ∀ (T : free.incidence.proposition1217Tally) (fin : DownState free.incidence),
    T.start = Finset.univ →
    free.incidence.proposition133DownRecordedRun free.incidence.initialDownState T.steps fin →
    (∀ entry ∈ T.steps, ¬ free.incidence.PieceIsThirtyThreeB entry.1 entry.2 ∧
      ¬ free.incidence.PieceIsFour entry.1 entry.2 ∧ ¬ free.incidence.PieceIsFortyFour entry.1 entry.2) →
    0 < (T.steps.countP fun entry => decide (free.incidence.PieceIsThirtyThreeA entry.1 entry.2)) →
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
  intro fixed wfFixed atoms decode B free joining three others noBottom T fin start recorded excluded positive
  let wfFree := generalCutOutputData_wellFormed fixed wfFixed B true
  have regFixed := generalCutOutputData_isRegular data wf Sᶜ regular false
  have regFree := generalCutOutputData_isRegular fixed wfFixed B regFixed true
  have noTwoFixed := p1218_actual_output_noTwoOvSegments data wf noTwo Sᶜ false
  have noTwoFree := p1218_actual_output_noTwoOvSegments fixed wfFixed noTwoFixed B true
  let F := free.incidence
  have invariant : F.DownInvariant F.initialDownState :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have mono := F.monoDownProperty_initialDownState noBottom
  have lower : F.AllDegreeAtLeastThree F.initialDownState.remaining := by
    intro a _
    change 3 ≤ F.degreeIn Finset.univ a
    by_cases equal : a = joining
    · rw [equal, three]
    · rw [others a equal]; omega
  have existsPair : ∃ entry ∈ T.steps, F.PieceIsThirtyThreeA entry.1 entry.2 := by
    obtain ⟨entry, member, pair⟩ := List.countP_pos_iff.mp positive
    exact ⟨entry, member, of_decide_eq_true pair⟩
  obtain ⟨pre, current, next, C, post, record, prefixRun, _, _, pair, threes⟩ :=
    F.section14_down_first_pair wfFree.linePathWellFormed wfFree.parentAcyclic regFree
      wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts noTwoFree recorded invariant mono lower
      (fun entry member => (excluded entry member).2.1) existsPair
  have removed := (F.section14_one_three_first_pair_boundary wfFree.linePathWellFormed regFree
    wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts joining others T.toproposition1217Run
      start record prefixRun threes pair).1
  have initialFour : ∀ a ∈ C, F.degreeIn Finset.univ a = 4 := by
    intro a member
    apply others a
    intro equal
    apply removed
    rw [← equal]
    apply T.piece_subset (current.remaining, C) _ member
    rw [record]; exact List.mem_append_right _ List.mem_cons_self
  exact prop97_current_choice_two_replayed_first_pair_witnesses data wf regular noTwo S A inside epsilon presentations support contacts
    T start excluded pre post current.remaining C record threes pair initialFour

/-- The actual permitted Choice 2 shapes exclude FortyFour components.
This reads the emitted pieces themselves, without a no-FortyFour premise. -/
theorem prop97_current_choice_two_recorded_no_fortyFour (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (steps : List (Finset M.Atom × Finset M.Atom))
    (shapes : ∀ entry ∈ steps, M.PieceIsTwo entry.1 entry.2 ∨
      M.PieceIsThree entry.1 entry.2 ∨ M.PieceIsFour entry.1 entry.2 ∨
        M.PieceIsThirtyThreeA entry.1 entry.2) :
    ∀ X ∈ M.section14RecordedPieces steps, ¬ X.IsFortyFour := by
  rintro X member
  obtain ⟨entry, selected, rfl⟩ := List.mem_map.mp member
  rw [CutComponent.piece_remainderOf_isFortyFour_iff M path acyclic regular]
  have single {k : ℕ} (h : M.PieceIsSingleOfDegree entry.1 entry.2 k) :
      ¬ M.PieceIsFortyFour entry.1 entry.2 := fun bad =>
    M.false_of_pieceIsSinglePair h (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
  rcases shapes entry selected with two | three | four | pair
  · exact single (M.pieceIsSingleOfDegree_of_pieceIsTwo two)
  · exact single (M.pieceIsSingleOfDegree_of_pieceIsThree three)
  · exact single (M.pieceIsSingleOfDegree_of_pieceIsFour four)
  · exact fun bad => M.false_of_pieceIsPairOfDegree
      (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair.1)
      (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad) (by decide)

end
end Boltzmann.Molecule.RawIncidence
