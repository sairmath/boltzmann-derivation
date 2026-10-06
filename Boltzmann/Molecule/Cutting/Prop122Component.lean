module

public import Boltzmann.Molecule.Cutting.UpSigmaComponent

/-!
# Proposition 12.2(3)–(4) on one cyclic component of a full molecule

Locked source: arXiv:2408.07818v3, Part 3 of the proof of Proposition 12.3,
printed page 131:

> "In the process of UP we may choose to first cut the components with
> cycles; by Proposition 12.2 (4), each of these components contributes at
> least one good molecule under UP (possibly after splitting into 2 sub-cases,
> but the total number of sub-cases caused by this is bounded by `2^|M|` and
> is acceptable in Proposition 9.7), so we get at least `Y` good molecules."

Here the two clauses of Proposition 12.2 are run inside one component `W` of
a full molecule along any complete execution of UP on the whole molecule:
equation (12.1) on `W` (`UpSigmaComponent`), the `{4}` count on `W`, and the
splitting argument of `Prop122Four` with the creators of the two fixed ends of
the first `{33A}` piece inside `W`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-! ## Bonds and components of a segment-closed set -/

/-- On a segment-closed set, the bonds with one port there are the bonds with
both endpoints there. -/
theorem bondCountIn_eq_bondNumberWithin (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {W : Finset M.Atom} (hW : M.SegmentClosed W) :
    M.bondCountIn W = M.bondNumberWithin hpath.bondOrientation W := by
  classical
  unfold bondCountIn bondNumberWithin
  refine Finset.card_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2.1⟩) ?_ ?_ ?_
  · intro e he
    obtain ⟨_, hbond, p, hpedge, hpW⟩ := Finset.mem_filter.mp he
    rw [M.mem_bondsWithin]
    have hp : M.portAtom p ∈ M.segmentAtoms e := hpedge ▸ M.portAtom_mem_segmentAtoms p
    constructor
    · show M.portAtom (hpath.bondOrientation.portOnSide ⟨e, hbond⟩ .bottom) ∈ W
      refine hW e _ hp hpW ?_
      have := M.portAtom_mem_segmentAtoms (hpath.bondOrientation.portOnSide ⟨e, hbond⟩ .bottom)
      rwa [hpath.bondOrientation.portEdge_portOnSide] at this
    · show M.portAtom (hpath.bondOrientation.portOnSide ⟨e, hbond⟩ .top) ∈ W
      refine hW e _ hp hpW ?_
      have := M.portAtom_mem_segmentAtoms (hpath.bondOrientation.portOnSide ⟨e, hbond⟩ .top)
      rwa [hpath.bondOrientation.portEdge_portOnSide] at this
  · intro e _ e' _ hEq
    exact congrArg Subtype.val hEq
  · intro bond hbond
    rw [M.mem_bondsWithin] at hbond
    refine ⟨bond.1, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, bond.2, hpath.bondOrientation.portOnSide bond .bottom,
      hpath.bondOrientation.portEdge_portOnSide bond .bottom, hbond.1⟩

/-- The atom set of a bond component of the whole molecule is bond-connected
within itself. -/
theorem sameBondComponentWithin_of_mem_component (M : RawIncidence)
    (anchor : M.AtomIn (Finset.univ : Finset M.Atom)) :
    ∀ x y : M.AtomIn (Finset.univ : Finset M.Atom),
      M.SameBondComponentWithin Finset.univ x y →
      (∀ hx : x.1 ∈ M.connectedComponentAtomsAt Finset.univ anchor,
        ∃ hy : y.1 ∈ M.connectedComponentAtomsAt Finset.univ anchor,
          M.SameBondComponentWithin (M.connectedComponentAtomsAt Finset.univ anchor)
            ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∧
      (∀ hy : y.1 ∈ M.connectedComponentAtomsAt Finset.univ anchor,
        ∃ hx : x.1 ∈ M.connectedComponentAtomsAt Finset.univ anchor,
          M.SameBondComponentWithin (M.connectedComponentAtomsAt Finset.univ anchor)
            ⟨y.1, hy⟩ ⟨x.1, hx⟩) := by
  intro x y hxy
  induction hxy with
  | rel x y hxy =>
      constructor
      · intro hx
        obtain ⟨_, hsame⟩ := (M.mem_connectedComponentAtomsAt _ _ _).mp hx
        have hy : y.1 ∈ M.connectedComponentAtomsAt Finset.univ anchor :=
          (M.mem_connectedComponentAtomsAt _ _ _).mpr
            ⟨Finset.mem_univ _, Relation.EqvGen.trans _ _ _ hsame (Relation.EqvGen.rel _ _ hxy)⟩
        exact ⟨hy, Relation.EqvGen.rel _ _ hxy⟩
      · intro hy
        obtain ⟨_, hsame⟩ := (M.mem_connectedComponentAtomsAt _ _ _).mp hy
        have hx : x.1 ∈ M.connectedComponentAtomsAt Finset.univ anchor :=
          (M.mem_connectedComponentAtomsAt _ _ _).mpr
            ⟨Finset.mem_univ _, Relation.EqvGen.trans _ _ _ hsame
              (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hxy))⟩
        exact ⟨hx, Relation.EqvGen.rel _ _ (M.bondAdjacent_symm hxy)⟩
  | refl x =>
      exact ⟨fun hx => ⟨hx, Relation.EqvGen.refl _⟩, fun hx => ⟨hx, Relation.EqvGen.refl _⟩⟩
  | symm x y _ ih => exact ⟨ih.2, ih.1⟩
  | trans x y z _ _ ih₁ ih₂ =>
      constructor
      · intro hx
        obtain ⟨hy, h₁⟩ := ih₁.1 hx
        obtain ⟨hz, h₂⟩ := ih₂.1 hy
        exact ⟨hz, Relation.EqvGen.trans _ _ _ h₁ h₂⟩
      · intro hz
        obtain ⟨hy, h₂⟩ := ih₂.2 hz
        obtain ⟨hx, h₁⟩ := ih₁.2 hy
        exact ⟨hx, Relation.EqvGen.trans _ _ _ h₂ h₁⟩

/-- A component of the whole molecule has exactly one component of its own.
-/
theorem bondComponentNumber_component (M : RawIncidence)
    (anchor : M.AtomIn (Finset.univ : Finset M.Atom)) :
    M.bondComponentNumber (M.connectedComponentAtomsAt Finset.univ anchor) = 1 := by
  classical
  unfold bondComponentNumber
  apply le_antisymm
  · refine Fintype.card_le_one_iff_subsingleton.mpr ⟨fun c d => ?_⟩
    induction c using Quotient.inductionOn with
    | _ a =>
        induction d using Quotient.inductionOn with
        | _ b =>
            apply Quotient.sound
            obtain ⟨_, hsa⟩ := (M.mem_connectedComponentAtomsAt _ _ _).mp a.2
            obtain ⟨_, hsb⟩ := (M.mem_connectedComponentAtomsAt _ _ _).mp b.2
            have hab : M.SameBondComponentWithin Finset.univ ⟨a.1, Finset.mem_univ _⟩
                ⟨b.1, Finset.mem_univ _⟩ :=
              Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsa) hsb
            obtain ⟨hb, h⟩ := (M.sameBondComponentWithin_of_mem_component anchor _ _ hab).1 a.2
            exact h
  · exact Fintype.card_pos_iff.mpr ⟨Quotient.mk _ ⟨anchor.1,
      M.anchor_mem_connectedComponentAtomsAt _ _⟩⟩

/-- **Definition 3.13 on a component.**  A component of the whole molecule is
cyclic exactly when it has at least as many bonds as atoms. -/
theorem isRecollisional_component_iff (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (anchor : M.AtomIn (Finset.univ : Finset M.Atom)) :
    M.IsRecollisional hpath.bondOrientation (M.connectedComponentAtomsAt Finset.univ anchor) ↔
      (M.connectedComponentAtomsAt Finset.univ anchor).card ≤
        M.bondCountIn (M.connectedComponentAtomsAt Finset.univ anchor) := by
  unfold IsRecollisional recollisionNumber
  rw [M.bondComponentNumber_component anchor,
    M.bondCountIn_eq_bondNumberWithin hpath (M.segmentClosed_connectedComponentAtomsAt hpath
      hacyclic anchor)]
  push_cast
  omega

/-! ## A cyclic component of a full molecule yields a `{33}` piece -/

/-- **Proposition 12.2(3) on a cyclic component of a full molecule.**  Along
any complete execution of UP, some `{33}` piece is cut inside it. -/
theorem exists_thirtyThreeIn_of_cyclic (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments) (hfull : M.IsFull)
    (hnoTop : M.NoCTopFixedEnd) (anchor : M.AtomIn (Finset.univ : Finset M.Atom))
    (hcyc : M.IsRecollisional hpath.bondOrientation
      (M.connectedComponentAtomsAt Finset.univ anchor))
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) (hfin : fin.remaining = ∅) :
    1 ≤ M.toyUpCount (fun S A => A ⊆ M.connectedComponentAtomsAt Finset.univ anchor ∧
      M.PieceIsThirtyThree S A) steps := by
  classical
  set W := M.connectedComponentAtomsAt Finset.univ anchor with hWdef
  have hW : M.SegmentClosed W := M.segmentClosed_connectedComponentAtomsAt hpath hacyclic anchor
  have hdeg4 : ∀ a : M.Atom, M.degreeIn Finset.univ a = 4 := by
    intro a
    rw [M.degreeIn_univ_eq_degree hpath hacyclic]
    exact (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr hfull a
  have hinv := M.toyUp_initial_invariant
  have hmono := M.monoProperty_initialUpState hnoTop
  by_contra hlt
  have h33 : M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsThirtyThree S A) steps = 0 := by omega
  have hno2₀ : ∀ a ∈ M.initialUpState.remaining, a ∈ W →
      M.degreeIn M.initialUpState.remaining a ≠ 2 := by
    intro a _ _ h
    change M.degreeIn Finset.univ a = 2 at h
    rw [hdeg4 a] at h
    exact absurd h (by decide)
  have h2 := hrun.countTwoIn_eq_zero_of_countThirtyThreeIn_eq_zero M hpath hacyclic hreg htop
    hbottom h104 hW hinv hmono hno2₀ h33
  have hid := M.toyUp_complete_equation_12_1_in hpath hacyclic hreg htop hbottom h104 hnoTop hW
    (fun a _ => Or.inr (hdeg4 a)) hrun hfin
  rw [h2, h33] at hid
  have hcyc' := (M.isRecollisional_component_iff hpath hacyclic anchor).mp hcyc
  change W.card ≤ M.bondCountIn W at hcyc'
  have hthree : M.degreeThreeCountIn W = 0 := by
    unfold degreeThreeCountIn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _ h
    rw [hdeg4 a] at h
    exact absurd h (by decide)
  have hone := hrun.one_le_countFourIn M hpath hreg hW hinv
    (fun a _ => ⟨Finset.mem_univ a, hdeg4 a⟩)
    ⟨anchor.1, M.anchor_mem_connectedComponentAtomsAt _ _⟩ hfin
  omega

/-! ## Creators of fixed ends inside a component -/

/-- A nonempty piece meeting a segment-closed set lies inside it. -/
theorem cut_subset_of_mem (M : RawIncidence) {W : Finset M.Atom} (hW : M.SegmentClosed W)
    {st st' : UpState M} {A : Finset M.Atom} (hstep : M.UpStep st A st')
    {c : M.Atom} (hc : c ∈ A) (hcW : c ∈ W) : A ⊆ W := by
  classical
  cases hstep with
  | degTwo _ _ _ =>
      rw [Finset.mem_singleton] at hc; subst hc; exact Finset.singleton_subset_iff.mpr hcW
  | chooseDegThree _ _ _ => exact absurd hc (Finset.notMem_empty c)
  | chooseAny _ _ _ _ => exact absurd hc (Finset.notMem_empty c)
  | cutSingle _ _ =>
      rw [Finset.mem_singleton] at hc; subst hc; exact Finset.singleton_subset_iff.mpr hcW
  | cutPair _ _ _ _ _ hov =>
      rcases M.cutPair_subset_or_disjoint hW hov with hin | hout
      · exact hin
      · exact absurd hcW (Finset.disjoint_left.mp hout hc)

/-- **Every fixed end of a surviving atom of `W` was created by cutting a
single atom of `W` of degree 3 or 4**, along an execution without `{33}`
pieces inside `W` on a full molecule. -/
theorem exists_fixingDataIn (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments) (hfull : M.IsFull)
    (hnoTop : M.NoCTopFixedEnd) {W : Finset M.Atom} (hW : M.SegmentClosed W)
    {stk : UpState M} {pre : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState pre stk)
    (hno33 : M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsThirtyThree S A) pre = 0) {f : M.Port}
    (hmem : M.portAtom f ∈ stk.remaining) (hfW : M.portAtom f ∈ W)
    (hfix : M.portForm stk.remaining f = .nonemptyEnd .fixed) :
    ∃ dt : FixingData M f pre, dt.p ∈ W := by
  classical
  have hinv₀ := M.toyUp_initial_invariant
  have hmono₀ := M.monoProperty_initialUpState hnoTop
  have hdeg4 : ∀ a : M.Atom, M.degreeIn Finset.univ a = 4 := by
    intro a
    rw [M.degreeIn_univ_eq_degree hpath hacyclic]
    exact (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr hfull a
  have hno2₀ : ∀ a ∈ M.initialUpState.remaining, a ∈ W →
      M.degreeIn M.initialUpState.remaining a ≠ 2 := by
    intro a _ _ h
    change M.degreeIn Finset.univ a = 2 at h
    rw [hdeg4 a] at h
    exact absurd h (by decide)
  have hstart : M.portForm M.initialUpState.remaining f ≠ .nonemptyEnd .fixed := by
    show M.portForm Finset.univ f ≠ _
    rw [M.portForm_univ]
    exact (M.isFull_iff_no_fixedEnd.mp hfull) _
  obtain ⟨pre₁, stj, A, post₁, hpre, h₁, h₂, h₃⟩ := hrun.exists_fixing_step M hmem hstart hfix
  obtain ⟨mid, hrun₁, hrun₂⟩ := (ToyUpRun.append_iff M pre₁ _).mp (hpre ▸ hrun)
  obtain ⟨hmid, stj', hstep, _⟩ := (ToyUpRun.cons_iff M _ _).mp hrun₂
  simp only at hmid
  subst hmid
  change M.UpStep stj A stj' at hstep
  have hinv := (hrun₁.final_invariant M hpath hacyclic hreg htop hbottom hinv₀ hmono₀).1
  have hmono := (hrun₁.final_invariant M hpath hacyclic hreg htop hbottom hinv₀ hmono₀).2
  -- no `{33}` inside `W` before the creating step, nor at it
  have happend : ∀ (P : Finset M.Atom → Finset M.Atom → Prop)
      (l₁ l₂ : List (UpState M × Finset M.Atom)),
      M.toyUpCount P (l₁ ++ l₂) = M.toyUpCount P l₁ + M.toyUpCount P l₂ := by
    intro P l₁ l₂
    unfold toyUpCount
    rw [List.filter_append, List.length_append]
  have hcount : M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsThirtyThree S A) pre₁ +
      (if A ⊆ W ∧ M.PieceIsThirtyThree stj.remaining A then 1 else 0) ≤
      M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsThirtyThree S A) pre := by
    rw [hpre, happend, toyUpCount_cons]
    split_ifs <;> omega
  have hno33₁ : M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsThirtyThree S A) pre₁ = 0 := by
    omega
  have hnot33 : ¬ (A ⊆ W ∧ M.PieceIsThirtyThree stj.remaining A) := by
    intro h
    rw [ite_eq_left h] at hcount
    omega
  have hno2j := hrun₁.noDegreeTwoIn_final M hpath hacyclic hreg htop hbottom h104 hW hinv₀ hmono₀
    hno2₀ hno33₁
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hA
    rw [hA, Finset.sdiff_empty] at h₂
    exact h₁ h₂
  -- the piece meets `f`'s segment, hence lies in `W`
  have hnew : f ∈ M.newlyFixedPortsAt stj.remaining (stj.remaining \ A) (M.portAtom f) :=
    (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨rfl, h₁, h₂⟩
  obtain ⟨hint, _, c, hc, hcS, hcT⟩ := M.exists_cut_atom_of_mem_newlyFixedPortsAt
    Finset.sdiff_subset hnew
  have hcA : c ∈ A := by
    by_contra h
    exact hcT (Finset.mem_sdiff.mpr ⟨hcS, h⟩)
  have hcW : c ∈ W := hW _ _ (M.portAtom_mem_segmentAtoms f) hfW hc
  have hAW : A ⊆ W := M.cut_subset_of_mem hW hstep hcA hcW
  obtain ⟨p, hA, hdeg⟩ : ∃ p : M.Atom, A = {p} ∧
      (M.degreeIn stj.remaining p = 3 ∨ M.degreeIn stj.remaining p = 4) := by
    rcases M.upStep_pieceShape hpath hacyclic hreg htop hbottom h104 hstep hinv hmono hAne
      with ⟨n, hAn, htwo⟩ | ⟨n, hAn, hthree⟩ | ⟨n, hAn, hfour⟩ | h33A
    · exfalso
      have hn : n ∈ stj.remaining := hstep.cut_subset hinv (by rw [hAn]; simp)
      have hnW : n ∈ W := hAW (by rw [hAn]; simp)
      have hdeg : M.degreeIn stj.remaining n = 2 := by
        rw [← M.pieceDegree_singleton hpath hreg, ← hAn]; exact htwo.1
      exact hno2j n hn hnW hdeg
    · refine ⟨n, hAn, Or.inl ?_⟩
      rw [← M.pieceDegree_singleton hpath hreg, ← hAn]; exact hthree
    · refine ⟨n, hAn, Or.inr ?_⟩
      rw [← M.pieceDegree_singleton hpath hreg, ← hAn]; exact hfour
    · exact absurd ⟨hAW, h33A.1⟩ hnot33
  subst hA
  rw [Finset.sdiff_singleton_eq_erase] at h₂ h₃
  have hnew' : f ∈ M.newlyFixedPortsAt stj.remaining (stj.remaining.erase p) (M.portAtom f) :=
    (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨rfl, h₁, h₂⟩
  obtain ⟨hint', _, hpmem⟩ := M.mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase hnew'
  have hpne : p ≠ M.portAtom f := fun h => (Finset.mem_erase.mp h₃).1 h.symm
  obtain ⟨q, hqatom, hqsame, hqsees⟩ :=
    M.exists_port_seesAtom_of_mem_segmentAtoms hpath hacyclic hpmem hpne
  exact ⟨⟨pre₁, stj, p, post₁, q, hpre, hqatom, hqsame, hqsees, hint', hpne, hdeg⟩,
    hAW (Finset.mem_singleton_self p)⟩

/-- The first `{33}` piece inside `W` of a complete execution on a full
molecule is a `{33A}` piece whose two fixed ends were created by earlier
single-atom cuts inside `W`. -/
theorem exists_first_thirtyThreeIn (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments) (hfull : M.IsFull)
    (hnoTop : M.NoCTopFixedEnd) {W : Finset M.Atom} (hW : M.SegmentClosed W)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin)
    (h33 : 1 ≤ M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsThirtyThree S A) steps) :
    ∃ (pre : List (UpState M × Finset M.Atom)) (stk : UpState M)
      (post : List (UpState M × Finset M.Atom)) (n1 n2 : M.Atom) (f1 f2 : M.Port),
      steps = pre ++ (stk, {n1, n2}) :: post ∧ n1 ≠ n2 ∧ ({n1, n2} : Finset M.Atom) ⊆ W ∧
      M.PieceIsThirtyThreeA stk.remaining {n1, n2} ∧
      M.ToyUpRun M.initialUpState pre stk ∧
      M.portAtom f1 = n1 ∧ M.portForm stk.remaining f1 = .nonemptyEnd .fixed ∧
      M.portAtom f2 = n2 ∧ M.portForm stk.remaining f2 = .nonemptyEnd .fixed ∧
      (∃ d₁ : FixingData M f1 pre, d₁.p ∈ W) ∧ (∃ d₂ : FixingData M f2 pre, d₂.p ∈ W) := by
  classical
  obtain ⟨pre, ⟨stk, Ak⟩, post, hsteps, h33k, hpre⟩ :=
    M.exists_first_of_count_pos (fun S A => A ⊆ W ∧ M.PieceIsThirtyThree S A) steps h33
  simp only at h33k hpre
  obtain ⟨mid, hrun₁, hrun₂⟩ := (ToyUpRun.append_iff M pre _).mp (hsteps ▸ hrun)
  obtain ⟨hmid, stk', hstep, _⟩ := (ToyUpRun.cons_iff M _ _).mp hrun₂
  simp only at hmid
  subst hmid
  change M.UpStep stk Ak stk' at hstep
  have hinv₀ := M.toyUp_initial_invariant
  have hmono₀ := M.monoProperty_initialUpState hnoTop
  have hinv := (hrun₁.final_invariant M hpath hacyclic hreg htop hbottom hinv₀ hmono₀).1
  have hmono := (hrun₁.final_invariant M hpath hacyclic hreg htop hbottom hinv₀ hmono₀).2
  have hno33pre : M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsThirtyThree S A) pre = 0 := by
    rw [toyUpCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro e he
    simpa using hpre e he
  have h33A : M.PieceIsThirtyThreeA stk.remaining Ak := by
    have hcard := M.card_eq_two_of_pieceIsThirtyThree h33k.2
    have hAne : Ak.Nonempty := Finset.card_pos.mp (by omega)
    rcases M.upStep_pieceShape hpath hacyclic hreg htop hbottom h104 hstep hinv hmono hAne
      with h | h | h | h
    · exfalso; have h1 := M.card_eq_one_of_pieceIsTwo h; rw [hcard] at h1
      exact absurd h1 (by decide)
    · exfalso; have h1 := M.card_eq_one_of_pieceIsThree h; rw [hcard] at h1
      exact absurd h1 (by decide)
    · exfalso; have h1 := M.card_eq_one_of_pieceIsFour h; rw [hcard] at h1
      exact absurd h1 (by decide)
    · exact h
  obtain ⟨hAW, n1, n2, hne, hAk, _, hdeg1, hdeg2⟩ := h33k
  subst hAk
  have hfixed : ∀ n ∈ ({n1, n2} : Finset M.Atom), ∃ f : M.Port, M.portAtom f = n ∧
      M.portForm stk.remaining f = .nonemptyEnd .fixed := by
    intro n hn
    have hdeg : M.degreeIn stk.remaining n = 3 := by
      rw [← M.pieceDegree_eq_degreeIn hpath hreg hn]
      exact M.pieceDegree_eq_three_of_pieceIsThirtyThree h33A.1 n hn
    have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom stk.remaining n
    obtain ⟨f, hf⟩ := Finset.card_eq_one.mp (by omega :
      (M.fixedPortsIn stk.remaining n).card = 1)
    have hfmem : f ∈ M.fixedPortsIn stk.remaining n := by rw [hf]; simp
    rw [M.mem_fixedPortsIn] at hfmem
    exact ⟨f, hfmem.1, hfmem.2⟩
  obtain ⟨f1, hf1atom, hf1fix⟩ := hfixed n1 (by simp)
  obtain ⟨f2, hf2atom, hf2fix⟩ := hfixed n2 (by simp)
  have hsub := hstep.cut_subset hinv
  refine ⟨pre, stk, post, n1, n2, f1, f2, hsteps, hne, hAW, h33A, hrun₁, hf1atom, hf1fix,
    hf2atom, hf2fix, ?_, ?_⟩
  · exact M.exists_fixingDataIn hpath hacyclic hreg htop hbottom h104 hfull hnoTop hW hrun₁
      hno33pre (by rw [hf1atom]; exact hsub (by simp)) (by rw [hf1atom]; exact hAW (by simp))
      hf1fix
  · exact M.exists_fixingDataIn hpath hacyclic hreg htop hbottom h104 hfull hnoTop hW hrun₁
      hno33pre (by rw [hf2atom]; exact hsub (by simp)) (by rw [hf2atom]; exact hAW (by simp))
      hf2fix

/-- A good piece inside `W` exists among the pieces of an execution. -/
def GoodPieceExistsIn {d : ℕ} (ctx : GoodnessContext d M) (W : Finset M.Atom)
    (steps : List (UpState M × Finset M.Atom)) : Prop :=
  ∃ (l₁ : M.CutMolecule) (X : M.CutComponent) (l₂ : M.CutMolecule),
    M.upRunPieces steps = l₁ ++ X :: l₂ ∧ X.atoms ⊆ W ∧ ctx.IsGood l₁ X

/-- **Proposition 12.2(4) on a component.**  If a `{33}` piece is cut inside
`W` along a complete execution of UP on a full molecule, two original edges
determine a dichotomy of the support on whose either side a good piece is
cut inside `W`. -/
theorem prop122_four_split_in (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments) (hfull : M.IsFull)
    (hnoTop : M.NoCTopFixedEnd) {W : Finset M.Atom} (hW : M.SegmentClosed W)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin)
    (h33 : 1 ≤ M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsThirtyThree S A) steps) :
    ∃ e1 e2 : M.Edge, ∀ {d : ℕ} (ctx : GoodnessContext d M),
      SegmentConstant M ctx.restriction →
        (ctx.PositionsNear e1 e2 → GoodPieceExistsIn ctx W steps) ∧
        (ctx.PositionsFar e1 e2 → GoodPieceExistsIn ctx W steps) := by
  classical
  obtain ⟨pre, stk, post, n1, n2, f1, f2, hsteps, hne, hAW, h33A, hrun₁, hf1, hf1fix, hf2,
    hf2fix, ⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩ :=
    M.exists_first_thirtyThreeIn hpath hacyclic hreg htop hbottom h104 hfull hnoTop hW hrun h33
  refine ⟨M.portEdge d₁.q, M.portEdge d₂.q, fun {d} ctx hconst => ⟨?_, ?_⟩⟩
  · intro hnear
    have hpiece : ∀ (f : M.Port) (dt : FixingData M f pre), dt.p ∈ W → dt.piece.atoms ⊆ W := by
      intro f dt hp
      rw [FixingData.piece, CutComponent.piece_atoms]
      simpa using hp
    rcases lt_trichotomy d₁.pre.length d₂.pre.length with hlt | heq | hgt
    · obtain ⟨l₁, l₂, hmol, hgood⟩ := M.goodPieceExists_of_earlier hpath hacyclic hreg htop
        hbottom hfull ctx hsteps d₁ d₂ hlt hnear.symm
      exact ⟨l₁, _, l₂, hmol, hpiece f2 d₂ hd₂, hgood⟩
    · obtain ⟨hst, hp⟩ := d₁.eq_of_length_eq d₂ heq
      obtain ⟨l₁, l₂, hmol, hgood⟩ := M.goodPieceExists_of_common hpath hacyclic hreg htop
        hbottom hfull ctx hsteps d₁ d₂ hst hp
        (M.not_same_of_common_creator h104 hrun₁ hne h33A.1 hf1 hf2 d₁ d₂) hnear
      exact ⟨l₁, _, l₂, hmol, hpiece f1 d₁ hd₁, hgood⟩
    · obtain ⟨l₁, l₂, hmol, hgood⟩ := M.goodPieceExists_of_earlier hpath hacyclic hreg htop
        hbottom hfull ctx hsteps d₂ d₁ hgt hnear
      exact ⟨l₁, _, l₂, hmol, hpiece f1 d₁ hd₁, hgood⟩
  · intro hfar
    obtain ⟨l₁, l₂, hmol, hgood⟩ := M.goodPieceExists_of_far hpath hacyclic hreg hfull ctx hconst
      hsteps hne h33A hf1 hf1fix hf2 hf2fix d₁ d₂ hfar
    refine ⟨l₁, _, l₂, hmol, ?_, hgood⟩
    rw [CutComponent.piece_atoms]
    exact hAW

end Boltzmann.Molecule.RawIncidence
