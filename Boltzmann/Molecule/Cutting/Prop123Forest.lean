module

public import Boltzmann.Molecule.Cutting.ComponentRun
public import Boltzmann.Molecule.Cutting.Prop123Components
public import Boltzmann.Molecule.Cutting.Prop122Four

/-!
# Pieces cut inside an acyclic component, and the first cut on a segment

Locked source: arXiv:2408.07818v3, Part 3 of the proof of Proposition 12.3,
printed page 131:

> "After this, we are left with a forest without fixed end, so each of the
> subsequent elementary molecules we cut will be `{3}` or `{4}` molecules by
> Proposition 12.2 (3). ... Let `p` be the first atom in `σ1` that is cut,
> then `p` must be cut as a `{3}` or `{4}` molecule and has no fixed end along
> `σ1` (as it is the first atom cut in `σ1`)."

On a full molecule, equation (12.1) on an acyclic component `W` reads
`#{4} − #{2} − #{33} = 1` with `#{4} ≤ 1`, so no `{2}` and no `{33}` piece is
cut inside `W`: every piece inside `W` is a single atom of degree 3 or 4.
The first step cutting an atom of a maximal ov-segment finds that segment
intact, so the port of the cut atom along it is a free end of the piece.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- Each recorded entry carries an actual transition witness. -/
theorem ToyUpRun.exists_step_of_mem_steps {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun st steps fin) :
    ∀ entry ∈ steps, ∃ next, M.UpStep entry.1 entry.2 next := by
  induction hrun with
  | nil => simp
  | @cons st st' fin cut steps hstep _ ih =>
      intro entry he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨st', hstep⟩
      · exact ih entry he

/-! ## Pieces inside an acyclic component of a full molecule -/

/-- **Proposition 12.2(3) on an acyclic component of a full molecule.**  Every
piece cut inside it along a complete execution of UP is a single atom of
degree 3 or 4. -/
theorem piece_single_of_acyclic_component (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments) (hfull : M.IsFull)
    (hnoTop : M.NoCTopFixedEnd) (anchor : M.AtomIn (Finset.univ : Finset M.Atom))
    (hacyc : ¬ M.IsRecollisional hpath.bondOrientation
      (M.connectedComponentAtomsAt Finset.univ anchor))
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) (hfin : fin.remaining = ∅) :
    ∀ e ∈ steps, e.2 ⊆ M.connectedComponentAtomsAt Finset.univ anchor → e.2.Nonempty →
      ∃ p : M.Atom, e.2 = {p} ∧
        (M.degreeIn e.1.remaining p = 3 ∨ M.degreeIn e.1.remaining p = 4) := by
  classical
  set W := M.connectedComponentAtomsAt Finset.univ anchor with hWdef
  have hW : M.SegmentClosed W := M.segmentClosed_connectedComponentAtomsAt hpath hacyclic anchor
  have hconn : M.IsOvConnected W := by
    intro a ha b hb
    obtain ⟨_, hsa⟩ := (M.mem_connectedComponentAtomsAt _ _ _).mp ha
    obtain ⟨_, hsb⟩ := (M.mem_connectedComponentAtomsAt _ _ _).mp hb
    exact M.ovConnected_of_sameBondComponent_univ
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsa) hsb)
  have hdeg4 : ∀ a : M.Atom, M.degreeIn Finset.univ a = 4 := by
    intro a
    rw [M.degreeIn_univ_eq_degree hpath hacyclic]
    exact (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr hfull a
  have hinv := M.toyUp_initial_invariant
  have hmono := M.monoProperty_initialUpState hnoTop
  -- the bond count of an acyclic component
  have hbond : M.bondCountIn W + 1 = W.card := by
    have h1 := (M.isRecollisional_component_iff hpath hacyclic anchor)
    change ¬ M.IsRecollisional hpath.bondOrientation W at hacyc
    have h2 : ¬ W.card ≤ M.bondCountIn W := fun h => hacyc (h1.mpr h)
    have h3 := M.atomCard_le_bondNumber_add_componentNumber hpath.bondOrientation W
    rw [M.bondComponentNumber_component anchor, ← M.bondCountIn_eq_bondNumberWithin hpath hW] at h3
    omega
  have hthree : M.degreeThreeCountIn W = 0 := by
    unfold degreeThreeCountIn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _ h
    rw [hdeg4 a] at h
    exact absurd h (by decide)
  have hid := M.toyUp_complete_equation_12_1_in hpath hacyclic hreg htop hbottom h104 hnoTop hW
    (fun a _ => Or.inr (hdeg4 a)) hrun hfin
  have hfour := hrun.countFourIn_le_one M hpath hacyclic hreg htop hbottom hconn hinv hmono
  have h2 : M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsTwo S A) steps = 0 := by omega
  have h33 : M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsThirtyThree S A) steps = 0 := by omega
  -- no step cuts a `{2}` or `{33}` piece inside `W`
  have hnone : ∀ (P : Finset M.Atom → Finset M.Atom → Prop),
      M.toyUpCount (fun S A => A ⊆ W ∧ P S A) steps = 0 →
      ∀ e ∈ steps, ¬ (e.2 ⊆ W ∧ P e.1.remaining e.2) := by
    intro P hP e he
    rw [toyUpCount, List.length_eq_zero_iff, List.filter_eq_nil_iff] at hP
    simpa using hP e he
  -- shapes along the run
  have hspec := hrun.entry_spec M hpath hacyclic hreg htop hbottom h104 hinv hmono
  intro e he heW hne
  obtain ⟨hinv', hmono', _⟩ := hspec e he
  -- the step at `e`
  have hstep : ∃ st', M.UpStep e.1 e.2 st' := hrun.exists_step_of_mem_steps e he
  obtain ⟨st', hstep⟩ := hstep
  rcases M.upStep_pieceShape hpath hacyclic hreg htop hbottom h104 hstep hinv' hmono' hne
    with htwo | ⟨n, hAn, hthree'⟩ | ⟨n, hAn, hfour'⟩ | h33A
  · exact absurd ⟨heW, htwo⟩ (hnone M.PieceIsTwo h2 e he)
  · refine ⟨n, hAn, Or.inl ?_⟩
    rw [← M.pieceDegree_singleton hpath hreg, ← hAn]; exact hthree'
  · refine ⟨n, hAn, Or.inr ?_⟩
    rw [← M.pieceDegree_singleton hpath hreg, ← hAn]; exact hfour'
  · exact absurd ⟨heW, h33A.1⟩ (hnone M.PieceIsThirtyThree h33 e he)

/-! ## The first step meeting a set of atoms -/

/-- Atoms not cut by any recorded step survive. -/
theorem ToyUpRun.subset_remaining_of_disjoint (M : RawIncidence) {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun st steps fin)
    {T : Finset M.Atom} (hT : T ⊆ st.remaining) (hdisj : ∀ e ∈ steps, Disjoint e.2 T) :
    T ⊆ fin.remaining := by
  induction hrun with
  | nil => exact hT
  | @cons st st' fin A steps hstep _ ih =>
      refine ih ?_ (fun e he => hdisj e (List.mem_cons_of_mem _ he))
      intro x hx
      rw [hstep.remaining_eq_sdiff, Finset.mem_sdiff]
      exact ⟨hT hx, fun hxA => Finset.disjoint_left.mp (hdisj (st, A) List.mem_cons_self) hxA hx⟩

/-- **The first step cutting an atom of a set.**  Along an execution from the
initial state, a set of atoms that loses an atom is first met by some step,
before which all of it survives. -/
theorem ToyUpRun.exists_first_touch (M : RawIncidence) {fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun M.initialUpState steps fin)
    {T : Finset M.Atom} (hT : ∃ t ∈ T, t ∉ fin.remaining) :
    ∃ (pre : List (UpState M × Finset M.Atom)) (st : UpState M) (A : Finset M.Atom)
      (post : List (UpState M × Finset M.Atom)),
      steps = pre ++ (st, A) :: post ∧ (A ∩ T).Nonempty ∧
        (∀ e ∈ pre, Disjoint e.2 T) ∧ M.ToyUpRun M.initialUpState pre st ∧
        T ⊆ st.remaining := by
  classical
  have hpos : 1 ≤ M.toyUpCount (fun _ A => (A ∩ T).Nonempty) steps := by
    by_contra hlt
    have hzero : M.toyUpCount (fun _ A => (A ∩ T).Nonempty) steps = 0 := by omega
    have hdisj : ∀ e ∈ steps, Disjoint e.2 T := by
      intro e he
      rw [toyUpCount, List.length_eq_zero_iff, List.filter_eq_nil_iff] at hzero
      have := hzero e he
      simp only [decide_eq_true_eq] at this
      rw [Finset.disjoint_left]
      intro x hxA hxT
      exact this ⟨x, Finset.mem_inter.mpr ⟨hxA, hxT⟩⟩
    have hsub := hrun.subset_remaining_of_disjoint M (Finset.subset_univ T) hdisj
    obtain ⟨t, ht, htfin⟩ := hT
    exact htfin (hsub ht)
  obtain ⟨pre, ⟨st, A⟩, post, hsteps, hmeet, hpre⟩ :=
    M.exists_first_of_count_pos (fun _ A => (A ∩ T).Nonempty) steps hpos
  simp only at hmeet hpre
  have hdisj : ∀ e ∈ pre, Disjoint e.2 T := by
    intro e he
    rw [Finset.disjoint_left]
    intro x hxA hxT
    exact hpre e he ⟨x, Finset.mem_inter.mpr ⟨hxA, hxT⟩⟩
  obtain ⟨mid, hrun₁, hrun₂⟩ := (ToyUpRun.append_iff M pre _).mp (hsteps ▸ hrun)
  obtain ⟨hmid, _, _, _⟩ := (ToyUpRun.cons_iff M _ _).mp hrun₂
  simp only at hmid
  subst hmid
  exact ⟨pre, st, A, post, hsteps, hmeet, hdisj, hrun₁,
    hrun₁.subset_remaining_of_disjoint M (Finset.subset_univ T) hdisj⟩

/-- Atoms cut by a recorded step are absent at the end of the execution. -/
theorem ToyUpRun.notMem_remaining_of_mem_cut (M : RawIncidence) {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun st steps fin)
    {e : UpState M × Finset M.Atom} (he : e ∈ steps) {a : M.Atom} (ha : a ∈ e.2) :
    a ∉ fin.remaining := by
  induction hrun generalizing a with
  | nil => simp at he
  | @cons st st' fin A steps hstep hrest ih =>
      rcases List.mem_cons.mp he with rfl | h
      · intro hfin
        have hst' := hrest.remaining_subset M hfin
        rw [hstep.remaining_eq_sdiff, Finset.mem_sdiff] at hst'
        exact hst'.2 ha
      · exact ih h ha

/-! ## Ports along an intact segment in a piece -/

/-- On a full molecule, a port of a cut atom whose segment is intact in the
state is a bond or a free end of the piece. -/
theorem isLivePort_of_intact (M : RawIncidence) (hfull : M.IsFull) {S A : Finset M.Atom}
    {r : M.Port} (hint : M.SegmentIntact S (M.portEdge r)) (hr : M.portAtom r ∈ A) :
    ((CutComponent.remainderOf M S).piece A).IsLivePort r := by
  classical
  refine ⟨by rw [CutComponent.piece_atoms]; exact hr, ?_⟩
  show ((CutComponent.remainderOf M S).piece A).portForm r ≠ _
  have hdead : ¬ ((CutComponent.remainderOf M S).piece A).dead (M.portEdge r) := fun h => h hint
  by_cases hcont : ((CutComponent.remainderOf M S).piece A).Continues r
  · rw [((CutComponent.remainderOf M S).piece A).portForm_of_continues hdead hcont]
    exact fun h => EdgeForm.noConfusion h
  · rw [((CutComponent.remainderOf M S).piece A).portForm_of_outer hdead hcont]
    unfold CutComponent.outerForm
    cases hform : M.edgeForm (M.portEdge r) with
    | bond => exact fun h => EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj h)
    | nonemptyEnd status =>
        cases status with
        | free => exact fun h => EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj h)
        | fixed => exact absurd hform ((M.isFull_iff_no_fixedEnd.mp hfull) _)
    | emptyEnd => exact fun h => EdgeForm.noConfusion h

/-- On a full molecule, a port of the single cut atom whose segment is intact
in the state is a free end of the one-atom piece. -/
theorem isFreePort_of_intact_singleton (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hfull : M.IsFull) {S : Finset M.Atom} {p : M.Atom}
    {r : M.Port} (hint : M.SegmentIntact S (M.portEdge r)) (hr : M.portAtom r = p) :
    ((CutComponent.remainderOf M S).piece {p}).IsFreePort r := by
  classical
  refine ⟨by rw [CutComponent.piece_atoms, hr]; simp, ?_⟩
  show ((CutComponent.remainderOf M S).piece {p}).portForm r = _
  have hdead : ¬ ((CutComponent.remainderOf M S).piece {p}).dead (M.portEdge r) :=
    fun h => h hint
  have hcont : ¬ ((CutComponent.remainderOf M S).piece {p}).Continues r := by
    rintro ⟨b, hb, hne, _⟩
    rw [CutComponent.piece_atoms, Finset.mem_singleton] at hb
    exact hne (hb.trans hr.symm)
  rw [((CutComponent.remainderOf M S).piece {p}).portForm_of_outer hdead hcont]
  unfold CutComponent.outerForm
  cases hform : M.edgeForm (M.portEdge r) with
  | bond => rfl
  | nonemptyEnd status =>
      cases status with
      | free => rfl
      | fixed => exact absurd hform ((M.isFull_iff_no_fixedEnd.mp hfull) _)
  | emptyEnd => exact absurd hform (M.edgeForm_portEdge_ne_emptyEnd hpath r)

/-- An atom of degree 3 in a piece cut off a full molecule carries exactly one
fixed end of the piece, on a broken segment. -/
theorem exists_fixedPort_of_degree_three (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull) {S : Finset M.Atom} {p : M.Atom}
    (h3 : M.degreeIn S p = 3) :
    ∃ g : M.Port, ((CutComponent.remainderOf M S).piece {p}).IsFixedPort g ∧
      M.portAtom g = p ∧ ¬ M.SegmentIntact S (M.portEdge g) := by
  classical
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S p
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp (by omega : (M.fixedPortsIn S p).card = 1)
  have hgmem : g ∈ M.fixedPortsIn S p := by rw [hg]; simp
  rw [M.mem_fixedPortsIn] at hgmem
  obtain ⟨hgatom, hgfix⟩ := hgmem
  have hgbroken : ¬ M.SegmentIntact S (M.portEdge g) := by
    intro hint
    rw [M.portForm_of_intact hint] at hgfix
    exact (M.isFull_iff_no_fixedEnd.mp hfull) _ hgfix
  refine ⟨g, ⟨by rw [CutComponent.piece_atoms, hgatom]; simp, ?_⟩, hgatom, hgbroken⟩
  rw [CutComponent.piece_remainderOf_portForm M hpath hacyclic hreg _ _
    (by rw [hgatom]; simp), M.piecePortForm_of_broken hgbroken]
  exact hgfix

end Boltzmann.Molecule.RawIncidence
