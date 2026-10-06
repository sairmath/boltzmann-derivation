module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateNearProofTree
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateNear
public import Boltzmann.Molecule.Section14OriginalNearPorts
public import Boltzmann.Molecule.Section14ReferenceTallyIndices
public import Boltzmann.Molecule.Section14FixedTopSpineOrderProof
public import Boltzmann.Molecule.Section14FixedTopSpineFixedPortsProof
public import Boltzmann.Molecule.Cutting.CutEffect

/-!
# The near step of the tally sided spine (node B5, proof of `TallyNearStatement`)

Locked arXiv:2408.07818v3, Definition 9.4(3a) ((9.46)), Proposition 9.1(2)
((9.10)--(9.15)), Section 14.3 Point 5 and (14.30).

`tallyNear : TallyNearStatement`. The creator is chosen from the record, before any analytic
input, as in `section14_reference_near_terminal`:

* the two references lie at different positions of the block: the LATER reference's creator
  (a later reference, so its port obeys the nonserial condition of Definition 9.4); its
  reference port is near the earlier reference's port, which lives on a strictly earlier
  terminal (the terminal order of the sided spine is the peel order, `sidedSpineOrder`);
* the same position: the common creator, with two internal ports, distinct and (at an O atom)
  not serial since they lie on distinct maximal ov-segments.

The later reference port carries no fixed end in its sided-spine terminal and is off the line of
every fixed end there (`sidedSpineFixedPorts`): it is free in the DOWN piece, so its maximal
ov-segment is intact in the remaining set of its step (a broken top end at an O atom would be
serial with a fixed bottom end, against the nonserial condition), hence it sees no atom peeled
before its creator, and it is not an original fixed end (Remark 8.7: the segment of a fixed end
of a regular molecule has the single atom, so the piece would keep it fixed). A fixed end of the
terminal on the same O line would lie on the same intact segment, hence be an original fixed end
of the remaining state, again against the nonserial condition.

The near event reads the current states of the creator's terminal (and of the earlier terminal);
the regular-contact readback (`terminal_internal_near_ports`, `terminal_earlier_near_port`)
transports the original near reference ends to it, and the single-atom leaf factories give the
gain (`nearGain_of_internal`, `nearGain_of_external`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical MeasureTheory
open Boltzmann.Molecule ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualTerminalBoundaryCausality Section14SelectedNativeIntegration Section14FixedTopCutStepLaw
open MixedFixedRootCompositionTopFixed
open ActualCutTreeRegularContact Section14TerminalWitnessReadback
open Boltzmann.HardSphere
open scoped ENNReal

noncomputable section

namespace NearProof

/-! ## Lists -/

theorem split_of_getElem? {α : Type*} {l : List α} {j : ℕ} {x : α} (h : l[j]? = some x) :
    ∃ pre post : List α, l = pre ++ x :: post ∧ pre.length = j := by
  obtain ⟨hj, hx⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨l.take j, l.drop (j + 1), ?_, ?_⟩
  · conv_lhs => rw [← List.take_append_drop j l]
    rw [List.drop_eq_getElem_cons hj, hx]
  · rw [List.length_take]
    omega

theorem mem_pre_of_index {α : Type*} {l pre post : List α} {x y : α} {i : ℕ}
    (split : l = pre ++ x :: post) (lt : i < pre.length) (atIndex : l[i]? = some y) : y ∈ pre := by
  rw [split, List.getElem?_append_left lt] at atIndex
  exact List.mem_of_getElem? atIndex

theorem chain_state_subset {α : Type*} [DecidableEq α] :
    ∀ (rest : List (Finset α × Finset α)) (s : Finset α × Finset α),
      (s :: rest).IsChain (fun s t => t.1 = s.1 \ s.2) → ∀ sa ∈ rest, sa.1 ⊆ s.1 \ s.2
  | [], _, _, sa, member => absurd member List.not_mem_nil
  | sc :: rest, s, chain, sa, member => by
      have split := List.isChain_cons_cons.mp chain
      rcases List.mem_cons.mp member with equal | inner
      · subst equal
        rw [split.1]
      · have tail := chain_state_subset rest sc split.2 sa inner
        rw [← split.1]
        exact tail.trans Finset.sdiff_subset

/-- In a chain of DOWN states, an atom cut before a step is not in that step's state. -/
theorem chain_cut_not_mem {α : Type*} [DecidableEq α] (S A : Finset α)
    (post : List (Finset α × Finset α)) :
    ∀ (pre : List (Finset α × Finset α)),
      (pre ++ (S, A) :: post).IsChain (fun s t => t.1 = s.1 \ s.2) →
      ∀ sb ∈ pre, ∀ x ∈ sb.2, x ∉ S
  | [], _, sb, member, _, _ => absurd member List.not_mem_nil
  | s :: pre, chain, sb, member, x, piece => by
      rcases List.mem_cons.mp member with equal | inner
      · subst equal
        have subset := chain_state_subset (pre ++ (S, A) :: post) sb chain (S, A)
          (List.mem_append_right _ List.mem_cons_self)
        intro inS
        exact (Finset.mem_sdiff.mp (subset inS)).2 piece
      · exact chain_cut_not_mem S A post pre (List.isChain_cons.mp chain).2 sb inner x piece

theorem takeWhile_prefix {α : Type*} (L₁ L₂ : List α) (a : α) (p : α → Bool)
    (hp : ∀ x, p x = true ↔ x ≠ a) (notIn : a ∉ L₁) : (L₁ ++ a :: L₂).takeWhile p = L₁ := by
  rw [List.takeWhile_append_of_pos (fun x member => (hp x).mpr (fun equal => notIn (equal ▸ member)))]
  have stop : ¬ p a = true := fun holds => (hp a).mp holds rfl
  rw [List.takeWhile_cons_of_neg stop, List.append_nil]

theorem eq_singleton_of_mem_iff {α : Type*} {l : List α} {a : α} (nodup : l.Nodup)
    (members : ∀ x, x ∈ l ↔ x = a) : l = [a] := by
  have inside : a ∈ l := (members a).mpr rfl
  obtain ⟨pre, post, split⟩ := List.mem_iff_append.mp inside
  have preEmpty : pre = [] := by
    cases pre with
    | nil => rfl
    | cons y rest =>
        have yIn : y ∈ l := by rw [split]; simp
        have yEq := (members y).mp yIn
        subst yEq
        rw [split] at nodup
        simp at nodup
  have postEmpty : post = [] := by
    cases post with
    | nil => rfl
    | cons y rest =>
        have yIn : y ∈ l := by rw [split]; simp
        have yEq := (members y).mp yIn
        subst yEq
        rw [split, preEmpty] at nodup
        simp at nodup
  rw [split, preEmpty, postEmpty]
  rfl

theorem idxOf_lt_of_split {α : Type*} [DecidableEq α] {L₁ L₂ : List α} {x a : α}
    (xIn : x ∈ L₁) (aNot : a ∉ L₁) : (L₁ ++ a :: L₂).idxOf x < (L₁ ++ a :: L₂).idxOf a := by
  rw [List.idxOf_append_of_mem xIn, List.idxOf_append_of_notMem aNot]
  exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem xIn) (Nat.le_add_right _ _)

/-! ## The peel order of a recorded cutting -/

/-- A certified singleton step peels its atom. -/
theorem stepAtoms_singleton (M : RawIncidence) {S : Finset M.Atom} {a : M.Atom}
    (certificate : M.Section14FixedTopPeelStep S {a}) : stepAtoms M S {a} = [a] := by
  obtain ⟨nodup, finset, _⟩ := stepAtoms_spec M certificate
  apply eq_singleton_of_mem_iff nodup
  intro x
  rw [← List.mem_toFinset, finset, Finset.mem_singleton]

theorem tallyAtoms_split {M : RawIncidence} (steps pre post : List (Finset M.Atom × Finset M.Atom))
    {S : Finset M.Atom} {a : M.Atom} (split : steps = pre ++ (S, {a}) :: post)
    (single : stepAtoms M S {a} = [a]) :
    tallyAtoms M steps = tallyAtoms M pre ++ a :: tallyAtoms M post := by
  rw [split]
  simp only [tallyAtoms, List.flatMap_append, List.flatMap_cons, single, List.cons_append,
    List.nil_append]

/-! ## The terminal states of the reassembled original input -/

theorem terminalState_originalState {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (x : Inputs tree d) (t : TerminalComponent tree) :
    terminalState tree d (definition73RestrictFixedPhase d data.incidence (originalState tree d fixed x).1)
      (definition73RestrictStarPhase d data.incidence (originalState tree d fixed x).1,
        (originalState tree d fixed x).2) t =
      currentState tree d fixed x t :=
  originalRead_originalState tree d fixed x t

/-! ## A later reference port -/

/-- The reference port is free in the DOWN piece of its creator. -/
theorem reference_piece_free {data : MoleculeData} (wf : data.WellFormed)
    (regular : data.incidence.IsRegular)
    {steps : List (Finset data.incidence.Atom × Finset data.incidence.Atom)}
    (ref : RawIncidence.Section14FreeReference data.incidence steps) :
    data.incidence.piecePortForm ref.remaining {ref.creator} ref.port = .nonemptyEnd .free := by
  have free := ref.free.2
  rwa [RawIncidence.CutComponent.piece_remainderOf_portForm data.incidence wf.linePathWellFormed
    wf.parentAcyclic regular _ _ (by rw [ref.owner]; exact Finset.mem_singleton_self _)] at free

/-- A later reference port has its maximal ov-segment intact in the remaining set of its step:
a broken top end at an O atom would be serial with a fixed bottom end. -/
theorem later_reference_intact {data : MoleculeData} (wf : data.WellFormed)
    (regular : data.incidence.IsRegular)
    {steps : List (Finset data.incidence.Atom × Finset data.incidence.Atom)}
    (ref : RawIncidence.Section14FreeReference data.incidence steps) (later : ref.before ≠ []) :
    data.incidence.SegmentIntact ref.remaining (data.incidence.portEdge ref.port) := by
  have free := reference_piece_free wf regular ref
  by_contra broken
  rw [data.incidence.piecePortForm_of_broken broken] at free
  cases kind : data.incidence.atomKind (data.incidence.portAtom ref.port) with
  | C =>
      rw [data.incidence.portForm_of_broken_cAtom broken kind] at free
      cases free
  | O =>
      cases side : data.incidence.portSide ref.port with
      | bottom =>
          rw [data.incidence.portForm_of_broken_oAtom_bottom broken kind side] at free
          cases free
      | top =>
          obtain ⟨r, serial⟩ := data.incidence.exists_serialPartner wf.linePathWellFormed ref.port
          have rAtom : data.incidence.portAtom r = ref.creator := serial.1.symm.trans ref.owner
          have rSide : data.incidence.portSide r = .bottom := by
            have differ := serial.2.1
            rw [side] at differ
            cases rs : data.incidence.portSide r with
            | bottom => rfl
            | top => exact absurd rs.symm differ
          have same := data.incidence.sameMaximalOvSegment_of_serialPortsAt kind serial
          have rBroken : ¬ data.incidence.SegmentIntact ref.remaining (data.incidence.portEdge r) :=
            fun intact => broken ((data.incidence.segmentIntact_congr ref.remaining same).mpr intact)
          have rKind : data.incidence.atomKind (data.incidence.portAtom r) = .O := by
            rw [← serial.1]
            exact kind
          have rFixed := data.incidence.portForm_of_broken_oAtom_bottom rBroken rKind rSide
          exact ref.later_nonserial later r rAtom rFixed (by rw [← ref.owner]; exact kind) serial

/-- A reference port is not an original fixed end (Remark 8.7). -/
theorem reference_not_fixed_end {data : MoleculeData} (wf : data.WellFormed)
    (regular : data.incidence.IsRegular)
    {steps : List (Finset data.incidence.Atom × Finset data.incidence.Atom)}
    (ref : RawIncidence.Section14FreeReference data.incidence steps)
    (inside : ref.creator ∈ ref.remaining) :
    data.incidence.edgeForm (data.incidence.portEdge ref.port) ≠ .nonemptyEnd .fixed := by
  intro fixedEnd
  have free := reference_piece_free wf regular ref
  have single : data.incidence.SegmentIntact {ref.creator} (data.incidence.portEdge ref.port) := by
    have subset := data.incidence.segmentAtoms_subset_singleton_of_fixed wf.linePathWellFormed
      regular fixedEnd (p₀ := ref.port) rfl
    rw [ref.owner] at subset
    exact subset
  have whole : data.incidence.SegmentIntact ref.remaining (data.incidence.portEdge ref.port) :=
    single.mono (Finset.singleton_subset_iff.mpr inside)
  rw [data.incidence.piecePortForm_of_inside whole single, fixedEnd] at free
  cases free

/-! ## The two cases -/

/-- **External case.** The later reference's creator: its port is near the earlier reference's
port on a strictly earlier terminal. -/
theorem external_case {data : MoleculeData} (wf : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (tally : data.incidence.proposition1217Tally) (start : tally.start = Finset.univ)
    (peel : ∀ entry ∈ tally.steps, data.incidence.Section14FixedTopPeelStep entry.1 entry.2)
    {tree : CutTree data wf} (spine : SidedSpine tree)
    (atoms : sidedSpineAtoms spine = tallyAtoms data.incidence tally.steps) (base : spine.BaseSmall)
    {steps : List (Finset data.incidence.Atom × Finset data.incidence.Atom)} (offset : ℕ)
    (early late : RawIncidence.Section14FreeReference data.incidence steps)
    (earlyAt : tally.steps[offset + early.before.length]? = some (early.remaining, {early.creator}))
    (lateAt : tally.steps[offset + late.before.length]? = some (late.remaining, {late.creator}))
    (before : early.before.length < late.before.length) :
    NearGain spine (terminalOfOriginalAtom tree late.creator) late.port early.port := by
  -- the step of `late` splits the tally
  obtain ⟨pre, post, split, preLength⟩ := split_of_getElem? lateAt
  have lateMem : (late.remaining, {late.creator}) ∈ tally.steps := List.mem_of_getElem? lateAt
  have single : stepAtoms data.incidence late.remaining {late.creator} = [late.creator] :=
    stepAtoms_singleton data.incidence (peel _ lateMem)
  have decomposition := tallyAtoms_split tally.steps pre post split single
  have nodup := (tallyAtoms_complete_spec tally start peel).1
  have lateNotPre : late.creator ∉ tallyAtoms data.incidence pre := by
    intro inPre
    rw [decomposition] at nodup
    exact (List.nodup_append.mp nodup).2.2 _ inPre _ List.mem_cons_self rfl
  -- the step of `early` lies before it
  have earlyMem : (early.remaining, {early.creator}) ∈ pre :=
    mem_pre_of_index split (by omega) earlyAt
  have earlyIn : early.creator ∈ tallyAtoms data.incidence pre := by
    have stepEarly := stepAtoms_singleton data.incidence
      (peel _ (by rw [split]; exact List.mem_append_left _ earlyMem))
    refine List.mem_flatMap.mpr ⟨_, earlyMem, ?_⟩
    show early.creator ∈ stepAtoms data.incidence early.remaining {early.creator}
    rw [stepEarly]
    exact List.mem_singleton_self _
  -- the terminal order is the peel order
  have order := Section14FixedTopSpineOrderProof.sidedSpineOrder spine noEmpty base
  have prior : terminalEquivFin tree (terminalOfOriginalAtom tree early.creator) <
      terminalEquivFin tree (terminalOfOriginalAtom tree late.creator) := by
    rw [Fin.lt_def, order.2.2.2, order.2.2.2, atoms, decomposition]
    exact idxOf_lt_of_split earlyIn lateNotPre
  -- the atoms peeled before `late.creator` are cut before its step
  have disjoint : ∀ (p : data.incidence.Atom → Bool), (∀ x, p x = true ↔ x ≠ late.creator) →
      ∀ b ∈ (sidedSpineAtoms spine).takeWhile p, b ∉ late.remaining := by
    intro p hp b member
    rw [atoms, decomposition, takeWhile_prefix _ _ _ p hp lateNotPre] at member
    obtain ⟨sb, sbMem, bIn⟩ := List.mem_flatMap.mp member
    have sbStep : sb ∈ tally.steps := by
      rw [split]
      exact List.mem_append_left _ sbMem
    have piece : b ∈ sb.2 := by
      have finset := (stepAtoms_spec data.incidence (peel sb sbStep)).2.1
      rw [← finset]
      exact List.mem_toFinset.mpr bIn
    have chain := tally.chain
    rw [split] at chain
    exact chain_cut_not_mem late.remaining {late.creator} post pre chain sb sbMem b piece
  -- the later reference port
  have later : late.before ≠ [] := by
    intro empty
    rw [empty, List.length_nil] at before
    omega
  have inside : late.creator ∈ late.remaining :=
    tally.piece_subset _ lateMem (Finset.mem_singleton_self _)
  have intact := later_reference_intact wf regular late later
  have notEnd := reference_not_fixed_end wf regular late inside
  -- its terminal
  let ct := terminalOfOriginalAtom tree late.creator
  let atom := ((terminalAtomSigmaEquiv tree).symm late.creator).2
  have read : terminalAtomSigmaEquiv tree ⟨ct, atom⟩ = late.creator :=
    (terminalAtomSigmaEquiv tree).apply_symm_apply late.creator
  obtain ⟨u, uAt, decoded⟩ := exists_terminal_port tree ct atom late.port (late.owner.trans read.symm)
  -- the port carries no fixed end of the terminal
  have F3u := sidedSpineFixedPorts spine noEmpty base ct u
  dsimp only at F3u
  rw [decoded] at F3u
  have notFixed : (terminalData tree ct).incidence.edgeForm
      ((terminalData tree ct).incidence.portEdge u) ≠ .nonemptyEnd .fixed := by
    intro fixedU
    rcases F3u.mp fixedU with ⟨⟨b, bE, _, sees⟩, _⟩ | origFixed
    · exact disjoint _ (fun x => by simp only [decide_eq_true_eq, late.owner]) b
        (List.mem_toFinset.mp bE) (intact (data.incidence.mem_segmentAtoms_of_seesAtom sees))
    · exact notEnd origFixed
  -- and is off the line of every fixed end of the terminal
  have nonserial : ∀ f : (terminalData tree ct).incidence.Port,
      (terminalData tree ct).incidence.edgeForm ((terminalData tree ct).incidence.portEdge f) =
        .nonemptyEnd .fixed →
      (terminalData tree ct).incidence.atomKind atom = .O →
      ¬ (terminalData tree ct).incidence.SerialPortsAt u f := by
    intro f fixedF isO serial
    have origSerial := terminal_serial_reflect tree ct u f serial
    rw [decoded] at origSerial
    have kindCreator : data.incidence.atomKind late.creator = .O := by
      have kind := ActualThreeOriginalAtomReadback.terminalAtomSigmaEquiv_kind tree ct atom
      rw [read] at kind
      rw [kind]
      exact isO
    have kindPort : data.incidence.atomKind (data.incidence.portAtom late.port) = .O := by
      rw [late.owner]
      exact kindCreator
    have same := data.incidence.sameMaximalOvSegment_of_serialPortsAt kindPort origSerial
    have intactF := (data.incidence.segmentIntact_congr late.remaining same).mp intact
    have atF : data.incidence.portAtom (originalPort tree ct f) = late.creator :=
      origSerial.1.symm.trans late.owner
    have F3f := sidedSpineFixedPorts spine noEmpty base ct f
    dsimp only at F3f
    rcases F3f.mp fixedF with ⟨⟨b, bE, _, sees⟩, _⟩ | origFixed
    · exact disjoint _ (fun x => by simp only [decide_eq_true_eq, atF]) b
        (List.mem_toFinset.mp bE) (intactF (data.incidence.mem_segmentAtoms_of_seesAtom sees))
    · have form : data.incidence.portForm late.remaining (originalPort tree ct f) =
          .nonemptyEnd .fixed := by
        rw [data.incidence.portForm_of_intact intactF]
        exact origFixed
      exact late.later_nonserial later _ atF form kindCreator origSerial
  -- the earlier reference port on its earlier terminal
  obtain ⟨e, eBefore, w, _, position⟩ :=
    terminal_earlier_near_port tree ct u early.port (by rw [early.owner]; exact prior)
  refine nearGain_of_external spine ct e eBefore atom u uAt notFixed nonserial w late.port early.port ?_
  intro d epsilon family fixed x regularState close
  have bound := position d epsilon family {originalState tree d fixed x}
    (fun state member a => by
      have equal : state = originalState tree d fixed x := member
      rw [equal]
      exact regularState a)
    (by
      intro z member
      have equal : z = originalState tree d fixed x := member
      subst equal
      rw [decoded]
      exact close)
    (originalState tree d fixed x) (Set.mem_singleton _)
  dsimp only at bound
  rw [terminalState_originalState, terminalState_originalState] at bound
  exact bound

/-- **Internal case.** The common creator of two references at the same position, with two
internal ports. -/
theorem internal_case {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : SidedSpine tree)
    {steps : List (Finset data.incidence.Atom × Finset data.incidence.Atom)}
    (first second : RawIncidence.Section14FreeReference data.incidence steps)
    (sameCreator : first.creator = second.creator)
    (notSame : ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge first.port)
      (data.incidence.portEdge second.port)) :
    NearGain spine (terminalOfOriginalAtom tree first.creator) first.port second.port := by
  let ct := terminalOfOriginalAtom tree first.creator
  let atom := ((terminalAtomSigmaEquiv tree).symm first.creator).2
  have read : terminalAtomSigmaEquiv tree ⟨ct, atom⟩ = first.creator :=
    (terminalAtomSigmaEquiv tree).apply_symm_apply first.creator
  have ownerFirst : data.incidence.portAtom first.port = terminalAtomSigmaEquiv tree ⟨ct, atom⟩ :=
    first.owner.trans read.symm
  have ownerSecond : data.incidence.portAtom second.port = terminalAtomSigmaEquiv tree ⟨ct, atom⟩ :=
    second.owner.trans (sameCreator.symm.trans read.symm)
  have different : first.port ≠ second.port := fun same =>
    notSame (same ▸ data.incidence.sameMaximalOvSegment_refl _)
  have nonserial : data.incidence.atomKind (data.incidence.portAtom first.port) = .O →
      ¬ data.incidence.SerialPortsAt first.port second.port :=
    fun isO serial => notSame (data.incidence.sameMaximalOvSegment_of_serialPortsAt isO serial)
  obtain ⟨u, v, uAt, vAt, differentNative, nonserialNative, _, _, position⟩ :=
    terminal_internal_near_ports tree ct atom first.port second.port ownerFirst ownerSecond different
      nonserial
  refine nearGain_of_internal spine ct atom u v uAt vAt differentNative nonserialNative first.port
    second.port ?_
  intro d epsilon family fixed x regularState close
  have bound := position d epsilon family {originalState tree d fixed x}
    (fun state member a => by
      have equal : state = originalState tree d fixed x := member
      rw [equal]
      exact regularState a)
    (by
      intro z member
      have equal : z = originalState tree d fixed x := member
      subst equal
      exact close)
    (originalState tree d fixed x) (Set.mem_singleton _)
  dsimp only at bound
  rw [terminalState_originalState] at bound
  exact bound

/-- `TallyNearStatement` for an abstract sided spine with the peel order of the tally. -/
theorem tallyNear_core {data : MoleculeData} (wf : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (tally : data.incidence.proposition1217Tally) (start : tally.start = Finset.univ)
    (peel : ∀ entry ∈ tally.steps, data.incidence.Section14FixedTopPeelStep entry.1 entry.2)
    {tree : CutTree data wf} (spine : SidedSpine tree)
    (atoms : sidedSpineAtoms spine = tallyAtoms data.incidence tally.steps) (base : spine.BaseSmall)
    {n : ℕ} (blocks : Fin n → data.incidence.proposition1217Run)
    (record : tally.steps = (List.ofFn fun i => (blocks i).steps).flatten)
    (index : Fin n) (first second : RawIncidence.Section14FreeReference data.incidence (blocks index).steps)
    (notSame : ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge first.port)
      (data.incidence.portEdge second.port)) :
    ∃ creator : data.incidence.Atom, (creator = first.creator ∨ creator = second.creator) ∧
      NearGain spine (terminalOfOriginalAtom tree creator) first.port second.port := by
  obtain ⟨offset, atIndex⟩ := RawIncidence.section14_reference_tally_indices blocks tally record index
  rcases lt_trichotomy first.before.length second.before.length with order | equal | order
  · exact ⟨second.creator, Or.inr rfl, nearGain_swap (external_case wf regular noEmpty tally start
      peel spine atoms base offset first second (atIndex first) (atIndex second) order)⟩
  · have one := atIndex first
    have two := atIndex second
    rw [equal] at one
    have same := Prod.mk.inj (Option.some.inj (one.symm.trans two))
    exact ⟨first.creator, Or.inl rfl,
      internal_case spine first second (Finset.singleton_inj.mp same.2) notSame⟩
  · exact ⟨first.creator, Or.inl rfl, external_case wf regular noEmpty tally start peel spine atoms
      base offset second first (atIndex second) (atIndex first) order⟩

end NearProof

/-- **The near step of a tally spine holds** (`TallyNearStatement`). -/
theorem tallyNear : TallyNearStatement := by
  intro data wf tally start peel noEmpty _fixedTop regular _shapes n blocks record index first second
    notSame
  exact NearProof.tallyNear_core wf regular noEmpty tally start peel
    (sidedSpine_of_tally tally start peel wf).2 (sidedSpineAtoms_sidedSpine_of_tally tally start peel wf)
    (baseSmall_sidedSpine_of_tally tally start peel wf) blocks record index first second notSame

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
