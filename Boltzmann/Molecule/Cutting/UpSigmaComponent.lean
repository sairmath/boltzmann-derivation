module

public import Boltzmann.Molecule.Cutting.Prop123Components
public import Boltzmann.Molecule.Cutting.Prop122Four

/-!
# Equation (12.1) and Proposition 12.2(2)–(3) on one component of a
disconnected molecule

Locked source: arXiv:2408.07818v3, Proposition 12.2 ("We may assume `M` is
connected, otherwise consider each component of `M`"), printed page 127, and
its use in Part 3 of the proof of Proposition 12.3, printed page 131:

> "In the process of UP we may choose to first cut the components with
> cycles; by Proposition 12.2 (4), each of these components contributes at
> least one good molecule under UP."

A union of components is closed under maximal ov-segments, so no cut outside
it changes the edge form of any of its ports.  The potential of `UpSigma`,
evaluated on the surviving atoms of one component, is therefore unchanged by
cuts elsewhere and obeys the single-atom law inside; equation (12.1) holds
for the pieces cut inside the component, along the global execution of UP.
Combined with the degree-2 exclusion argument of Proposition 12.2(3) and the
`{4}` count of Proposition 12.2(2), both run inside the component, a cyclic
component yields a `{33A}` piece cut inside it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-! ## Segment-closed sets -/

/-- A set of atoms containing every maximal ov-segment it meets. -/
def SegmentClosed (M : RawIncidence) (W : Finset M.Atom) : Prop :=
  ∀ e : M.Edge, ∀ a ∈ M.segmentAtoms e, a ∈ W → M.segmentAtoms e ⊆ W

/-- Two atoms of one maximal ov-segment are ov-adjacent. -/
theorem ovAdjacent_of_mem_segmentAtoms (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) {f : M.Port} {b : M.Atom}
    (hb : b ∈ M.segmentAtoms (M.portEdge f)) (hne : b ≠ M.portAtom f) :
    M.OvAdjacent b (M.portAtom f) := by
  obtain ⟨q, hqatom, _, hqsees⟩ :=
    M.exists_port_seesAtom_of_mem_segmentAtoms hpath hacyclic hb hne
  cases hside : M.portSide q with
  | bottom =>
      left
      rw [← hqatom]
      exact M.ovParent_of_seesAtom_bottom hside hqsees
  | top =>
      right
      rw [← hqatom]
      exact M.ovParent_of_seesAtom_top hside hqsees

/-- The atom set of a bond component of the whole molecule is segment-closed.
-/
theorem segmentClosed_connectedComponentAtomsAt (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (anchor : M.AtomIn (Finset.univ : Finset M.Atom)) :
    M.SegmentClosed (M.connectedComponentAtomsAt Finset.univ anchor) := by
  intro e a ha haW b hb
  obtain ⟨_, hsame⟩ := (M.mem_connectedComponentAtomsAt _ _ a).mp haW
  rw [M.mem_connectedComponentAtomsAt]
  refine ⟨Finset.mem_univ b, Relation.EqvGen.trans _ _ _ hsame ?_⟩
  by_cases hab : b = a
  · subst hab; exact Relation.EqvGen.refl _
  · obtain ⟨f, hfatom, hfsame⟩ := (M.mem_segmentAtoms e a).mp ha
    have hb' : b ∈ M.segmentAtoms (M.portEdge f) := by
      rwa [← M.segmentAtoms_congr hfsame]
    have hadj := M.ovAdjacent_of_mem_segmentAtoms hpath hacyclic hb' (hfatom ▸ hab)
    have := M.sameBondComponent_univ_of_ovAdjacent hpath hadj
    rw [hfatom] at this
    exact Relation.EqvGen.symm _ _ this

/-! ## Port forms only depend on the component -/

theorem segmentIntact_inter_iff (M : RawIncidence) {W : Finset M.Atom}
    (hW : M.SegmentClosed W) (S : Finset M.Atom) {e : M.Edge} {a : M.Atom}
    (ha : a ∈ M.segmentAtoms e) (haW : a ∈ W) :
    M.SegmentIntact (S ∩ W) e ↔ M.SegmentIntact S e := by
  constructor
  · intro h
    exact h.trans Finset.inter_subset_left
  · intro h b hb
    exact Finset.mem_inter.mpr ⟨h hb, hW e a ha haW hb⟩

theorem portForm_inter (M : RawIncidence) {W : Finset M.Atom} (hW : M.SegmentClosed W)
    (S : Finset M.Atom) {p : M.Port} (hp : M.portAtom p ∈ W) :
    M.portForm (S ∩ W) p = M.portForm S p := by
  classical
  have hiff := M.segmentIntact_inter_iff hW S (M.portAtom_mem_segmentAtoms p) hp
  unfold portForm
  by_cases h : M.SegmentIntact S (M.portEdge p)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

theorem degreeIn_inter (M : RawIncidence) {W : Finset M.Atom} (hW : M.SegmentClosed W)
    (S : Finset M.Atom) {a : M.Atom} (ha : a ∈ W) :
    M.degreeIn (S ∩ W) a = M.degreeIn S a := by
  classical
  unfold degreeIn nonFixedPortsIn
  refine congrArg Finset.card (Finset.filter_congr fun p hp => ?_)
  rw [M.mem_portsAtAtom] at hp
  rw [M.portForm_inter hW S (hp ▸ ha)]

/-! ## The potential of a component -/

theorem sigmaTwo_inter_erase_of_mem (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (h104 : M.NoTwoOvSegments)
    {W : Finset M.Atom} (hW : M.SegmentClosed W) {S : Finset M.Atom} {n : M.Atom}
    (hn : n ∈ S) (hnW : n ∈ W) :
    M.sigmaTwo ((S.erase n) ∩ W) = M.sigmaTwo (S ∩ W) + 6 - 2 * M.degreeIn S n := by
  have hset : (S.erase n) ∩ W = (S ∩ W).erase n := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_erase]
    tauto
  rw [hset, M.sigmaTwo_erase hpath hacyclic hreg h104 (Finset.mem_inter.mpr ⟨hn, hnW⟩),
    M.degreeIn_inter hW S hnW]

theorem sigmaTwo_inter_erase_of_not_mem (M : RawIncidence) {W : Finset M.Atom}
    (S : Finset M.Atom) {n : M.Atom} (hnW : n ∉ W) :
    M.sigmaTwo ((S.erase n) ∩ W) = M.sigmaTwo (S ∩ W) := by
  have hset : (S.erase n) ∩ W = S ∩ W := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hx⟩, hxW⟩; exact ⟨hx, hxW⟩
    · rintro ⟨hx, hxW⟩
      exact ⟨⟨fun h => hnW (h ▸ hxW), hx⟩, hxW⟩
  rw [hset]

/-! ## Pieces lie inside one component -/

/-- A `{33}` piece of a legal step lies inside or outside a segment-closed
set. -/
theorem cutPair_subset_or_disjoint (M : RawIncidence) {W : Finset M.Atom}
    (hW : M.SegmentClosed W) {S : Finset M.Atom} {m k : M.Atom}
    (hov : M.OvParentIn S k m ∨ M.OvParentIn S m k) :
    ({m, k} : Finset M.Atom) ⊆ W ∨ Disjoint ({m, k} : Finset M.Atom) W := by
  classical
  have hsame : ∀ {x y : M.Atom}, M.OvParentIn S x y → (x ∈ W ↔ y ∈ W) := by
    intro x y hxy
    obtain ⟨q, hqatom, _, _, hsees, _⟩ := M.exists_bottom_port_of_ovParentIn hxy
    have hx : x ∈ M.segmentAtoms (M.portEdge q) := hqatom ▸ M.portAtom_mem_segmentAtoms q
    constructor
    · intro hxW; exact hW _ x hx hxW hsees
    · intro hyW; exact hW _ y hsees hyW hx
  have hmk : m ∈ W ↔ k ∈ W := by
    rcases hov with h | h
    · exact (hsame h).symm
    · exact hsame h
  by_cases hm : m ∈ W
  · left
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hm
    · rw [Finset.mem_singleton] at hx; exact hx ▸ hmk.mp hm
  · right
    rw [Finset.disjoint_left]
    intro x hx hxW
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hm hxW
    · rw [Finset.mem_singleton] at hx; exact hm (hmk.mpr (hx ▸ hxW))

/-- **The increments of page 128, inside one component.**  A legal step
changes the component's potential by the increment of its piece when the
piece lies inside the component, and not at all otherwise. -/
theorem upStep_sigmaTwo_inter (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) {W : Finset M.Atom} (hW : M.SegmentClosed W)
    {st st' : UpState M} {A : Finset M.Atom}
    (hstep : M.UpStep st A st') (hinv : M.UpInvariant st) (hmono : M.MonoProperty st) :
    M.sigmaTwo (st'.remaining ∩ W) - M.sigmaTwo (st.remaining ∩ W) =
      2 * ((if A ⊆ W ∧ M.PieceIsTwo st.remaining A then 1 else 0 : ℤ) +
        (if A ⊆ W ∧ M.PieceIsThirtyThree st.remaining A then 1 else 0 : ℤ) -
        (if A ⊆ W ∧ M.PieceIsFour st.remaining A then 1 else 0 : ℤ)) := by
  classical
  have hsub := hstep.cut_subset hinv
  by_cases hA : A.Nonempty
  · -- the piece lies inside or outside `W`
    have hsingle : ∀ n : M.Atom, ({n} : Finset M.Atom) ⊆ W ∨ Disjoint ({n} : Finset M.Atom) W := by
      intro n
      by_cases h : n ∈ W
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h)
    have hcases : A ⊆ W ∨ Disjoint A W := by
      cases hstep with
      | degTwo _ _ _ => exact hsingle _
      | chooseDegThree _ _ _ => exact Or.inl (Finset.empty_subset _)
      | chooseAny _ _ _ _ => exact Or.inl (Finset.empty_subset _)
      | cutSingle _ _ => exact hsingle _
      | cutPair _ _ _ _ _ hov => exact M.cutPair_subset_or_disjoint hW hov
    rcases hcases with hin | hout
    · -- inside: the global law restricted to `W`
      have hglobal := M.upStep_sigmaTwo hpath hacyclic hreg htop hbottom h104 hstep hinv hmono
      have hrestrict : M.sigmaTwo (st'.remaining ∩ W) - M.sigmaTwo (st.remaining ∩ W) =
          M.sigmaTwo st'.remaining - M.sigmaTwo st.remaining := by
        rw [hstep.remaining_eq_sdiff]
        -- cut the atoms of `A` one at a time
        have key : ∀ (T : Finset M.Atom) (B : Finset M.Atom), B ⊆ T → B ⊆ W →
            M.sigmaTwo ((T \ B) ∩ W) - M.sigmaTwo (T ∩ W) =
              M.sigmaTwo (T \ B) - M.sigmaTwo T := by
          intro T B
          induction B using Finset.induction_on generalizing T with
          | empty => intro _ _; simp
          | insert b B hbB ih =>
              intro hBT hBW
              have hb : b ∈ T := hBT (Finset.mem_insert_self b B)
              have hbW : b ∈ W := hBW (Finset.mem_insert_self b B)
              have hset : T \ insert b B = (T.erase b) \ B := by
                ext x
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
                tauto
              rw [hset]
              have h1 := ih (T.erase b) (fun x hx => Finset.mem_erase.mpr
                ⟨fun h => hbB (h ▸ hx), hBT (Finset.mem_insert_of_mem hx)⟩)
                (fun x hx => hBW (Finset.mem_insert_of_mem hx))
              have h2 := M.sigmaTwo_inter_erase_of_mem hpath hacyclic hreg h104 hW hb hbW
              have h3 := M.sigmaTwo_erase hpath hacyclic hreg h104 hb
              omega
        exact key st.remaining A hsub hin
      rw [hrestrict, hglobal]
      simp only [hin, true_and]
    · -- outside: nothing at a port of `W` changes
      have hzero : M.sigmaTwo (st'.remaining ∩ W) = M.sigmaTwo (st.remaining ∩ W) := by
        rw [hstep.remaining_eq_sdiff]
        have hset : (st.remaining \ A) ∩ W = st.remaining ∩ W := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hx, _⟩, hxW⟩; exact ⟨hx, hxW⟩
          · rintro ⟨hx, hxW⟩
            exact ⟨⟨hx, fun hxA => Finset.disjoint_left.mp hout hxA hxW⟩, hxW⟩
        rw [hset]
      have hnotin : ¬ A ⊆ W := by
        intro h
        obtain ⟨a, ha⟩ := hA
        exact Finset.disjoint_left.mp hout ha (h ha)
      simp only [hnotin, false_and, ite_false]
      omega
  · have hAeq : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst hAeq
    have hrem : st'.remaining = st.remaining := by rw [hstep.remaining_eq_sdiff]; simp
    rw [hrem]
    have hnot2 : ¬ M.PieceIsTwo st.remaining ∅ := by
      intro h; have := M.card_eq_one_of_pieceIsTwo h; simp at this
    have hnot4 : ¬ M.PieceIsFour st.remaining ∅ := by
      intro h; have := M.card_eq_one_of_pieceIsFour h; simp at this
    have hnot33 : ¬ M.PieceIsThirtyThree st.remaining ∅ := by
      intro h; have := M.card_eq_two_of_pieceIsThirtyThree h; simp at this
    simp [hnot2, hnot4, hnot33]

/-- The potential of a component telescopes along any execution, counting
the pieces cut inside it. -/
theorem ToyUpRun.sigmaTwo_inter_conservation (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) {W : Finset M.Atom} (hW : M.SegmentClosed W)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st) (hmono : M.MonoProperty st) :
    M.sigmaTwo (fin.remaining ∩ W) - M.sigmaTwo (st.remaining ∩ W) =
      2 * ((M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsTwo S A) steps : ℤ) +
        (M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsThirtyThree S A) steps : ℤ) -
        (M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsFour S A) steps : ℤ)) := by
  classical
  induction hrun with
  | nil => simp [toyUpCount]
  | @cons st st' fin A steps hstep _ ih =>
      have hsingle := M.upStep_sigmaTwo_inter hpath hacyclic hreg htop hbottom h104 hW hstep
        hinv hmono
      have htail := ih (hstep.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)
      simp only [toyUpCount_cons]
      split_ifs at * <;> omega

/-! ## The initial value on a component -/

/-- The number of bonds inside a set of atoms, as bond ports over two. -/
theorem card_bondPortsIn_of_segmentClosed (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {W : Finset M.Atom} (hW : M.SegmentClosed W) :
    (M.bondPortsIn W).card = 2 * (M.edgeFinset.filter fun e =>
      M.edgeForm e = .bond ∧ ∃ p : M.Port, M.portEdge p = e ∧ M.portAtom p ∈ W).card := by
  classical
  have hEq : M.bondPortsIn W = M.classBondPorts (M.edgeFinset.filter fun e =>
      M.edgeForm e = .bond ∧ ∃ p : M.Port, M.portEdge p = e ∧ M.portAtom p ∈ W) := by
    ext p
    rw [mem_bondPortsIn, mem_classBondPorts, Finset.mem_filter]
    constructor
    · rintro ⟨hpW, hform⟩
      obtain ⟨hint, hbond⟩ := (M.portForm_eq_bond_iff W p).mp hform
      exact ⟨⟨Finset.mem_univ _, hbond, p, rfl, hpW⟩, hbond⟩
    · rintro ⟨⟨_, hbond, q, hqedge, hqW⟩, _⟩
      have hpW : M.portAtom p ∈ W := by
        have hq : M.portAtom q ∈ M.segmentAtoms (M.portEdge p) := by
          rw [← hqedge]; exact M.portAtom_mem_segmentAtoms q
        exact hW _ _ hq hqW (M.portAtom_mem_segmentAtoms p)
      refine ⟨hpW, (M.portForm_eq_bond_iff W p).mpr ⟨?_, hbond⟩⟩
      exact hW _ _ (M.portAtom_mem_segmentAtoms p) hpW
  rw [hEq, M.card_classBondPorts hpath, Finset.filter_filter]
  congr 2
  exact Finset.filter_congr fun e _ => ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩

/-- The number of bonds of the molecule inside a segment-closed set. -/
noncomputable def bondCountIn (M : RawIncidence) (W : Finset M.Atom) : ℕ := by
  classical
  exact (M.edgeFinset.filter fun e =>
    M.edgeForm e = .bond ∧ ∃ p : M.Port, M.portEdge p = e ∧ M.portAtom p ∈ W).card

/-- The number of degree-3 atoms inside a set. -/
noncomputable def degreeThreeCountIn (M : RawIncidence) (W : Finset M.Atom) : ℕ := by
  classical
  exact (W.filter fun a => M.degreeIn Finset.univ a = 3).card

theorem sigmaTwo_of_segmentClosed (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {W : Finset M.Atom} (hW : M.SegmentClosed W) :
    M.sigmaTwo (Finset.univ ∩ W) =
      2 * ((∑ a ∈ W, M.degreeIn Finset.univ a : ℕ) : ℤ) - 2 * (M.bondCountIn W : ℤ) -
        6 * (W.card : ℤ) := by
  classical
  rw [Finset.univ_inter]
  unfold sigmaTwo bondCountIn
  rw [M.card_livePortsIn, M.card_bondPortsIn_of_segmentClosed hpath hW]
  have hdeg : ∑ a ∈ W, M.degreeIn W a = ∑ a ∈ W, M.degreeIn Finset.univ a := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← M.degreeIn_inter hW Finset.univ ha, Finset.univ_inter]
  rw [hdeg]
  push_cast
  ring

theorem sum_degreeIn_of_three_or_four_in (M : RawIncidence) {W : Finset M.Atom}
    (hdeg : ∀ a ∈ W, M.degreeIn Finset.univ a = 3 ∨ M.degreeIn Finset.univ a = 4) :
    (∑ a ∈ W, M.degreeIn Finset.univ a) + M.degreeThreeCountIn W = 4 * W.card := by
  classical
  unfold degreeThreeCountIn
  rw [Finset.card_eq_sum_ones (W.filter fun a => M.degreeIn Finset.univ a = 3),
    Finset.sum_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones W, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rcases hdeg a ha with h | h <;> simp [h]

/-- **Equation (12.1) on a component.** -/
theorem toyUp_complete_equation_12_1_in (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hnoTop : M.NoCTopFixedEnd) {W : Finset M.Atom} (hW : M.SegmentClosed W)
    (hdeg : ∀ a ∈ W, M.degreeIn Finset.univ a = 3 ∨ M.degreeIn Finset.univ a = 4)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) (hfin : fin.remaining = ∅) :
    (M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsFour S A) steps : ℤ) -
      ((M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsTwo S A) steps : ℤ) +
        (M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsThirtyThree S A) steps : ℤ)) =
      (W.card : ℤ) - (M.degreeThreeCountIn W : ℤ) - (M.bondCountIn W : ℤ) := by
  classical
  have h := hrun.sigmaTwo_inter_conservation M hpath hacyclic hreg htop hbottom h104 hW
    (M.toyUp_initial_invariant) (M.monoProperty_initialUpState hnoTop)
  rw [hfin, Finset.empty_inter, M.sigmaTwo_empty] at h
  change 0 - M.sigmaTwo (Finset.univ ∩ W) = _ at h
  have hinit := M.sigmaTwo_of_segmentClosed hpath hW
  have hsum := M.sum_degreeIn_of_three_or_four_in hdeg
  have hsum' : ((∑ a ∈ W, M.degreeIn Finset.univ a : ℕ) : ℤ) + (M.degreeThreeCountIn W : ℤ) =
      4 * (W.card : ℤ) := by exact_mod_cast hsum
  omega

/-! ## Degree-2 exclusion inside a component -/

/-- From a state without degree-2 atoms in `W`, a legal step that does not cut
a `{33}` molecule inside `W` leads to a state without degree-2 atoms in `W`. -/
theorem noDegreeTwoIn_step (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {W : Finset M.Atom} (hW : M.SegmentClosed W) {st st' : UpState M} {A : Finset M.Atom}
    (hstep : M.UpStep st A st') (hinv : M.UpInvariant st) (hmono : M.MonoProperty st)
    (hnot33 : ¬ (A ⊆ W ∧ M.PieceIsThirtyThree st.remaining A))
    (hno2 : ∀ a ∈ st.remaining, a ∈ W → M.degreeIn st.remaining a ≠ 2) :
    ∀ a ∈ st'.remaining, a ∈ W → M.degreeIn st'.remaining a ≠ 2 := by
  classical
  cases hstep with
  | @degTwo n _ hn hdeg =>
      intro k hk hkW hk2
      change k ∈ st.remaining.erase n at hk
      change M.degreeIn (st.remaining.erase n) k = 2 at hk2
      obtain ⟨hkn, hkS⟩ := Finset.mem_erase.mp hk
      -- `n` has degree 2 and is not in `W`; it does not touch `W`
      have hnW : n ∉ W := fun h => hno2 n hn h hdeg
      have hbounds := M.degreeIn_erase_bounds hpath hacyclic hreg h104
        (S := st.remaining) (b := n) (n := k) hkn hk
      have hlaw := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
        (Finset.erase_subset n st.remaining) hk
      have hne : (M.newlyFixedPortsAt st.remaining (st.remaining.erase n) k).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro q hq
        obtain ⟨_, _, hnq⟩ := M.mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase hq
        rw [mem_newlyFixedPortsAt] at hq
        have hkq : k ∈ M.segmentAtoms (M.portEdge q) := hq.1 ▸ M.portAtom_mem_segmentAtoms q
        exact hnW (hW _ k hkq hkW hnq)
      have := hno2 k hkS hkW
      omega
  | chooseDegThree _ _ _ => exact hno2
  | chooseAny _ _ _ _ => exact hno2
  | @cutSingle m hhigh hpair =>
      intro k hk hkW hk2
      change k ∈ st.remaining.erase m at hk
      change M.degreeIn (st.remaining.erase m) k = 2 at hk2
      have hm : m ∈ st.remaining := hinv.focus_subset hhigh.1
      obtain ⟨hkm, hkS⟩ := Finset.mem_erase.mp hk
      have hbounds := M.degreeIn_erase_bounds hpath hacyclic hreg h104
        (S := st.remaining) (b := m) (n := k) hkm hk
      have hk3 : M.degreeIn st.remaining k = 3 := by
        have := hno2 k hkS hkW
        omega
      have hlaw := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
        (Finset.erase_subset m st.remaining) hk
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega :
        0 < (M.newlyFixedPortsAt st.remaining (st.remaining.erase m) k).card)
      obtain ⟨hqint, hqbroken, hmq⟩ := M.mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase hq
      rw [mem_newlyFixedPortsAt] at hq
      obtain ⟨hqatom, hqold, hqnew⟩ := hq
      have hkq : k ∈ M.segmentAtoms (M.portEdge q) := hqatom ▸ M.portAtom_mem_segmentAtoms q
      have hmW : m ∈ W := hW _ k hkq hkW hmq
      have hov : M.OvParentIn st.remaining k m ∨ M.OvParentIn st.remaining m k := by
        cases hqside : M.portSide q with
        | bottom =>
            have := M.ovParentIn_or_of_bottom_port hpath hqside hqint hmq
              (by rw [hqatom]; exact Ne.symm hkm)
            rwa [hqatom] at this
        | top =>
            have hC : M.atomKind (M.portAtom q) = .C := by
              by_contra hnotC
              have hO : M.atomKind (M.portAtom q) = .O := by
                cases h : M.atomKind (M.portAtom q) with
                | C => exact absurd h hnotC
                | O => rfl
              have := M.portForm_of_broken_oAtom_top hqbroken hO hqside
              rw [this] at hqnew
              exact EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj hqnew)
            obtain ⟨b, _, hbT, hbparent, _, _, _⟩ :=
              M.exists_cut_ovParent_of_newlyFixed_top hpath
                (Finset.erase_subset m st.remaining) hC hqside (hqatom ▸ hk) hqold hqnew
            have hbm : b = m := by
              by_contra hne
              exact hbT (Finset.mem_erase.mpr ⟨hne, (M.mem_of_ovParentIn hbparent).1⟩)
            rw [hbm, hqatom] at hbparent
            exact Or.inr hbparent
      have hm2 := M.two_le_degreeIn_of_monoProperty hpath hacyclic hreg htop hbottom hmono hm
      have hm4 := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining m
      have hmne := hno2 m hm hmW
      by_cases hm3 : M.degreeIn st.remaining m = 3
      · exact hpair ⟨hm3, k, hkS, hkm, hk3, hov⟩
      · have hmfour : M.degreeIn st.remaining m = 4 := by omega
        have hfour : M.PieceIsFour st.remaining {m} :=
          M.pieceIsFour_of_degreeIn_eq_four hpath hreg hmfour
        have hall := M.allDegreeFour_of_pieceIsFour hpath hacyclic hreg htop hbottom
          (UpStep.cutSingle hhigh hpair) hinv hmono hfour
        have := hall k hkS
        omega
  | @cutPair m k hhigh hdegm hk hkm hdegk hov =>
      intro x hx hxW hx2
      exfalso
      apply hnot33
      have hshape := M.upStep_pieceShape hpath hacyclic hreg htop hbottom h104
        (UpStep.cutPair hhigh hdegm hk hkm hdegk hov) hinv hmono ⟨m, by simp⟩
      have h33 : M.PieceIsThirtyThree st.remaining {m, k} := by
        have hcard : ({m, k} : Finset M.Atom).card = 2 := Finset.card_pair (Ne.symm hkm)
        rcases hshape with h | h | h | h
        · exfalso; have h1 := M.card_eq_one_of_pieceIsTwo h; rw [hcard] at h1
          exact absurd h1 (by decide)
        · exfalso; have h1 := M.card_eq_one_of_pieceIsThree h; rw [hcard] at h1
          exact absurd h1 (by decide)
        · exfalso; have h1 := M.card_eq_one_of_pieceIsFour h; rw [hcard] at h1
          exact absurd h1 (by decide)
        · exact h.1
      refine ⟨?_, h33⟩
      -- the pair lies in `W`: `x` received a new fixed end from it
      change x ∈ st.remaining \ {m, k} at hx
      change M.degreeIn (st.remaining \ {m, k}) x = 2 at hx2
      obtain ⟨hxS, hxmk⟩ := Finset.mem_sdiff.mp hx
      have hx3 := hno2 x hxS hxW
      have hlaw := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
        (Finset.sdiff_subset : st.remaining \ {m, k} ⊆ st.remaining) hx
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by
        by_contra hz
        have hz' : (M.newlyFixedPortsAt st.remaining (st.remaining \ {m, k}) x).card = 0 := by
          omega
        rw [hz'] at hlaw
        omega : 0 < (M.newlyFixedPortsAt st.remaining (st.remaining \ {m, k}) x).card)
      obtain ⟨_, _, c, hc, hcS, hcT⟩ := M.exists_cut_atom_of_mem_newlyFixedPortsAt
        (Finset.sdiff_subset : st.remaining \ {m, k} ⊆ st.remaining) hq
      rw [mem_newlyFixedPortsAt] at hq
      have hxq : x ∈ M.segmentAtoms (M.portEdge q) := hq.1 ▸ M.portAtom_mem_segmentAtoms q
      have hcW : c ∈ W := hW _ x hxq hxW hc
      have hcmk : c ∈ ({m, k} : Finset M.Atom) := by
        by_contra h
        exact hcT (Finset.mem_sdiff.mpr ⟨hcS, h⟩)
      rcases M.cutPair_subset_or_disjoint hW hov with hin | hout
      · exact hin
      · exact absurd hcW (Finset.disjoint_left.mp hout hcmk)

/-- Along an execution without `{33}` pieces inside `W`, no state has a
degree-2 atom in `W`. -/
theorem ToyUpRun.noDegreeTwoIn_of_no33 (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {W : Finset M.Atom} (hW : M.SegmentClosed W) {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun st steps fin)
    (hinv : M.UpInvariant st) (hmono : M.MonoProperty st)
    (hno2 : ∀ a ∈ st.remaining, a ∈ W → M.degreeIn st.remaining a ≠ 2)
    (hno33 : M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsThirtyThree S A) steps = 0) :
    ∀ e ∈ steps, ∀ a ∈ e.1.remaining, a ∈ W → M.degreeIn e.1.remaining a ≠ 2 := by
  classical
  induction hrun with
  | nil => simp
  | @cons st st' fin A steps hstep _ ih =>
      rw [toyUpCount_cons] at hno33
      have hhead : ¬ (A ⊆ W ∧ M.PieceIsThirtyThree st.remaining A) := by
        intro h
        rw [ite_eq_left h] at hno33
        omega
      have htail : M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsThirtyThree S A) steps = 0 := by
        rw [ite_eq_right hhead] at hno33
        omega
      have hno2' := M.noDegreeTwoIn_step hpath hacyclic hreg htop hbottom h104 hW hstep hinv
        hmono hhead hno2
      have ih' := ih (hstep.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono) hno2' htail
      intro e he
      rcases List.mem_cons.mp he with rfl | h
      · exact hno2
      · exact ih' e h

/-- The final state of an execution without `{33}` pieces inside `W` has no
degree-2 atom in `W`. -/
theorem ToyUpRun.noDegreeTwoIn_final (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {W : Finset M.Atom} (hW : M.SegmentClosed W) {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun st steps fin)
    (hinv : M.UpInvariant st) (hmono : M.MonoProperty st)
    (hno2 : ∀ a ∈ st.remaining, a ∈ W → M.degreeIn st.remaining a ≠ 2)
    (hno33 : M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsThirtyThree S A) steps = 0) :
    ∀ a ∈ fin.remaining, a ∈ W → M.degreeIn fin.remaining a ≠ 2 := by
  classical
  induction hrun with
  | nil => exact hno2
  | @cons st st' fin A steps hstep _ ih =>
      rw [toyUpCount_cons] at hno33
      have hhead : ¬ (A ⊆ W ∧ M.PieceIsThirtyThree st.remaining A) := by
        intro h
        rw [ite_eq_left h] at hno33
        omega
      have htail : M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsThirtyThree S A) steps = 0 := by
        rw [ite_eq_right hhead] at hno33
        omega
      exact ih (hstep.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)
        (M.noDegreeTwoIn_step hpath hacyclic hreg htop hbottom h104 hW hstep hinv hmono hhead
          hno2) htail

/-- No `{2}` piece is cut inside `W` when no `{33}` piece is. -/
theorem ToyUpRun.countTwoIn_eq_zero_of_countThirtyThreeIn_eq_zero (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) {W : Finset M.Atom} (hW : M.SegmentClosed W)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st) (hmono : M.MonoProperty st)
    (hno2 : ∀ a ∈ st.remaining, a ∈ W → M.degreeIn st.remaining a ≠ 2)
    (hno33 : M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsThirtyThree S A) steps = 0) :
    M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsTwo S A) steps = 0 := by
  classical
  have hstates := hrun.noDegreeTwoIn_of_no33 M hpath hacyclic hreg htop hbottom h104 hW hinv
    hmono hno2 hno33
  induction hrun with
  | nil => simp [toyUpCount]
  | @cons st st' fin A steps hstep _ ih =>
      rw [toyUpCount_cons] at hno33 ⊢
      have hhead : ¬ (A ⊆ W ∧ M.PieceIsThirtyThree st.remaining A) := by
        intro h
        rw [ite_eq_left h] at hno33
        omega
      have htail : M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsThirtyThree S A) steps = 0 := by
        rw [ite_eq_right hhead] at hno33
        omega
      have hnot2 : ¬ (A ⊆ W ∧ M.PieceIsTwo st.remaining A) := by
        rintro ⟨hAW, n, hAeq, hnTwo⟩
        have hn : n ∈ st.remaining := hstep.cut_subset hinv (by rw [hAeq]; simp)
        have hnW : n ∈ W := hAW (by rw [hAeq]; simp)
        have hdeg : M.degreeIn st.remaining n = 2 := by
          rw [← M.pieceDegree_singleton hpath hreg, ← hAeq]
          exact hnTwo.1
        exact hno2 n hn hnW hdeg
      rw [ite_eq_right hnot2, Nat.add_zero]
      exact ih (hstep.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)
        (M.noDegreeTwoIn_step hpath hacyclic hreg htop hbottom h104 hW hstep hinv hmono hhead
          hno2) htail (fun e he => hstates e (List.mem_cons_of_mem _ he))

/-! ## The `{4}` pieces inside a component -/

/-- At most one `{4}` piece is cut inside a segment-closed set that is a
single ov-component: a `{4}` cut requires every surviving atom to have degree
4, and afterwards the component is touched. -/
theorem ToyUpRun.countFourIn_le_one (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {W : Finset M.Atom}
    (hconnW : M.IsOvConnected W) {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun st steps fin)
    (hinv : M.UpInvariant st) (hmono : M.MonoProperty st) :
    M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsFour S A) steps ≤ 1 := by
  classical
  -- after a `{4}` cut inside `W`, some atom of `W` is missing, so `W` is never
  -- all-degree-4 again
  have key : ∀ {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)},
      M.ToyUpRun st steps fin → M.UpInvariant st → M.MonoProperty st →
      (∃ w ∈ W, w ∉ st.remaining) →
      M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsFour S A) steps = 0 := by
    intro st fin steps hrun
    induction hrun with
    | nil => intro _ _ _; simp [toyUpCount]
    | @cons st st' fin A steps hstep _ ih =>
        intro hinv hmono hmiss
        rw [toyUpCount_cons]
        have hnot : ¬ (A ⊆ W ∧ M.PieceIsFour st.remaining A) := by
          rintro ⟨hAW, hfour⟩
          have hall := M.allDegreeFour_of_pieceIsFour hpath hacyclic hreg htop hbottom hstep
            hinv hmono hfour
          obtain ⟨x, hAx, _⟩ := hfour
          have hx : x ∈ st.remaining := hstep.cut_subset hinv (by rw [hAx]; simp)
          obtain ⟨w, hwW, hwS⟩ := hmiss
          have hxW : x ∈ W := hAW (by rw [hAx]; simp)
          -- `W` is ov-connected, so a chain from `x` to `w` leaves the state
          obtain ⟨y, hy, z, hz, hadj⟩ := M.exists_boundary_of_ovConnected
            (hconnW x hxW w hwW) hx hwS
          obtain ⟨r, hratom, hzmem⟩ := M.exists_port_mem_segmentAtoms_of_ovAdjacent hadj
          have hle := M.degreeIn_le_three_of_broken hpath htop hbottom hratom
            (fun hint => hz (hint hzmem))
          have := hall y hy
          omega
        rw [ite_eq_right hnot, Nat.add_zero]
        refine ih (hstep.upInvariant hinv)
          (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono) ?_
        obtain ⟨w, hwW, hwS⟩ := hmiss
        exact ⟨w, hwW, fun h => hwS (hstep.remaining_subset h)⟩
  induction hrun with
  | nil => simp [toyUpCount]
  | @cons st st' fin A steps hstep _ ih =>
      rw [toyUpCount_cons]
      by_cases hfour : A ⊆ W ∧ M.PieceIsFour st.remaining A
      · rw [ite_eq_left hfour]
        obtain ⟨x, hAx, _⟩ := hfour.2
        have hzero := key ‹M.ToyUpRun st' steps fin› (hstep.upInvariant hinv)
          (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)
          ⟨x, hfour.1 (by rw [hAx]; simp),
            hstep.notMem_remaining_of_mem_cut (by rw [hAx]; simp)⟩
        omega
      · rw [ite_eq_right hfour, Nat.add_zero]
        exact ih (hstep.upInvariant hinv)
          (M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv hmono)

/-- If every atom of a segment-closed set has degree 4 initially, a complete
execution cuts a `{4}` piece inside it: the first atom of the set to be cut is
an anchor of degree 4. -/
theorem ToyUpRun.one_le_countFourIn (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hreg : M.IsRegular) {W : Finset M.Atom} (hW : M.SegmentClosed W)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st)
    (hall : ∀ a ∈ W, a ∈ st.remaining ∧ M.degreeIn st.remaining a = 4)
    (hne : W.Nonempty) (hfin : fin.remaining = ∅) :
    1 ≤ M.toyUpCount (fun S A => A ⊆ W ∧ M.PieceIsFour S A) steps := by
  classical
  induction hrun with
  | nil st =>
      obtain ⟨w, hw⟩ := hne
      have := (hall w hw).1
      rw [hfin] at this
      exact absurd this (Finset.notMem_empty w)
  | @cons st st' fin A steps hstep _ ih =>
      rw [toyUpCount_cons]
      by_cases hfour : A ⊆ W ∧ M.PieceIsFour st.remaining A
      · rw [ite_eq_left hfour]; omega
      · rw [ite_eq_right hfour, Nat.add_zero]
        refine ih (hstep.upInvariant hinv) ?_ hfin
        -- the step does not touch `W`
        intro a ha
        obtain ⟨haS, hadeg⟩ := hall a ha
        have hnotcut : a ∉ A := by
          intro haA
          -- `a` is cut with degree 4 by a single cut, hence as a `{4}` inside `W`
          cases hstep with
          | @degTwo n _ hn hdeg2 =>
              rw [Finset.mem_singleton] at haA; subst haA; omega
          | chooseDegThree _ _ _ => exact absurd haA (Finset.notMem_empty a)
          | chooseAny _ _ _ _ => exact absurd haA (Finset.notMem_empty a)
          | @cutSingle m hhigh hpair =>
              rw [Finset.mem_singleton] at haA; subst haA
              exact hfour ⟨by simpa using ha, M.pieceIsFour_of_degreeIn_eq_four hpath hreg hadeg⟩
          | @cutPair m k hhigh hdegm hk hkm hdegk hov =>
              rcases Finset.mem_insert.mp haA with rfl | h
              · omega
              · rw [Finset.mem_singleton] at h; subst h; omega
        have haS' : a ∈ st'.remaining := by
          rw [hstep.remaining_eq_sdiff]; exact Finset.mem_sdiff.mpr ⟨haS, hnotcut⟩
        refine ⟨haS', ?_⟩
        -- no atom of the segments through `a` was cut
        rw [hstep.remaining_eq_sdiff]
        have hlaw := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
          (Finset.sdiff_subset : st.remaining \ A ⊆ st.remaining)
          (Finset.mem_sdiff.mpr ⟨haS, hnotcut⟩)
        have hzero : (M.newlyFixedPortsAt st.remaining (st.remaining \ A) a).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro q hq
          obtain ⟨_, _, c, hc, hcS, hcT⟩ := M.exists_cut_atom_of_mem_newlyFixedPortsAt
            Finset.sdiff_subset hq
          rw [mem_newlyFixedPortsAt] at hq
          have hcA : c ∈ A := by
            by_contra h
            exact hcT (Finset.mem_sdiff.mpr ⟨hcS, h⟩)
          have haq : a ∈ M.segmentAtoms (M.portEdge q) := hq.1 ▸ M.portAtom_mem_segmentAtoms q
          have hcW : c ∈ W := hW _ a haq ha hc
          -- `c ∈ W ∩ A` has degree 4 and is cut: the same contradiction
          have hcdeg := (hall c hcW).2
          cases hstep with
          | @degTwo n _ hn hdeg2 =>
              rw [Finset.mem_singleton] at hcA; subst hcA; omega
          | chooseDegThree _ _ _ => exact absurd hcA (Finset.notMem_empty c)
          | chooseAny _ _ _ _ => exact absurd hcA (Finset.notMem_empty c)
          | @cutSingle m hhigh hpair =>
              rw [Finset.mem_singleton] at hcA; subst hcA
              exact hfour ⟨by simpa using hcW,
                M.pieceIsFour_of_degreeIn_eq_four hpath hreg hcdeg⟩
          | @cutPair m k hhigh hdegm hk hkm hdegk hov =>
              rcases Finset.mem_insert.mp hcA with rfl | h
              · omega
              · rw [Finset.mem_singleton] at h; subst h; omega
        omega

end Boltzmann.Molecule.RawIncidence
