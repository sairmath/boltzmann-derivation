module

public import Boltzmann.Molecule.Cutting.Cut

/-!
# Remark 8.6(2), Lemma 8.5, and the degree law of cutting

Locked source: arXiv:2408.07818v3, printed pages 68--70.

> Remark 8.6(2): "In particular, if we cut `A` as free, then this cutting
> generates (one or more) fixed end at every atom `n ∈ M\A` that is ov-adjacent
> to an atom in `A`, and not at any other atom.  When `n` is C-atom, this fixed
> end is bottom (resp. top) if `n` is ov-parent (resp. ov-child) of an atom in
> `A`."

> Lemma 8.5: "Regularity is preserved after deleting an O-atom or cutting a
> subset `A` as fixed or free."

> Remark 8.7: "any simple pair formed by fixed end at O-atom and the serial
> free end is completely unrelated to the rest of the molecule (and this
> O-atom gets detached from both its neighbors)."

The last remark is proved here in its exact structural form: in a regular
molecule the maximal ov-segment through a fixed end contains only one atom
(`segmentAtoms_subset_singleton_of_fixed`).  Everything else in this module
follows from it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Nonempty ends carry a single port -/

/-- A nonempty end carries exactly one port, so its incidences are unique. -/
theorem nonemptyEnd_unique_port (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {e : M.Edge} {status : EndStatus}
    (he : M.edgeForm e = .nonemptyEnd status) {p q : M.Port}
    (hp : M.portEdge p = e) (hq : M.portEdge q = e) : p = q := by
  classical
  have hone := hpath.nonemptyEndArity e status he
  have hpmem : p ∈ M.portsOfEdge e := (M.mem_portsOfEdge e p).mpr hp
  have hqmem : q ∈ M.portsOfEdge e := (M.mem_portsOfEdge e q).mpr hq
  obtain ⟨u, huniq⟩ := Finset.card_eq_one.mp hone
  rw [huniq, Finset.mem_singleton] at hpmem hqmem
  exact hpmem.trans hqmem.symm

/-- Every local incidence of a nonempty end is its single port. -/
theorem eq_of_edgeAtAtomOnSide_nonemptyEnd (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {e : M.Edge} {status : EndStatus}
    (he : M.edgeForm e = .nonemptyEnd status) {p₀ : M.Port}
    (hp₀ : M.portEdge p₀ = e) {o : M.Atom} {side : Side}
    (hincidence : M.EdgeAtAtomOnSide o side e) :
    o = M.portAtom p₀ ∧ side = M.portSide p₀ := by
  obtain ⟨q, hqatom, hqside, hqedge⟩ :=
    (M.edgeAtAtomOnSide_iff o side e).mp hincidence
  have hq : q = p₀ := M.nonemptyEnd_unique_port hpath he hqedge hp₀
  subst hq
  exact ⟨hqatom.symm, hqside.symm⟩

/-! ## Remark 8.7: a fixed end spans a single atom -/

/-- **Remark 8.7.**  In a regular molecule the maximal ov-segment through a
fixed end meets exactly one atom.  At a C-atom the segment is the fixed end
alone; at an O-atom it is the simple pair of Definition 8.2. -/
theorem segmentAtoms_subset_singleton_of_fixed (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    {e : M.Edge} (he : M.edgeForm e = .nonemptyEnd .fixed) {p₀ : M.Port}
    (hp₀ : M.portEdge p₀ = e) :
    M.segmentAtoms e ⊆ {M.portAtom p₀} := by
  classical
  have hlocal : ∀ (o : M.Atom) (side : Side), M.EdgeAtAtomOnSide o side e →
      o = M.portAtom p₀ ∧ side = M.portSide p₀ :=
    fun _ _ h => M.eq_of_edgeAtAtomOnSide_nonemptyEnd hpath he hp₀ h
  -- the edges of the class, together with the fact that all their ports sit
  -- at `M.portAtom p₀`
  have key : ∀ g : M.Edge, M.SameMaximalOvSegment e g →
      ∀ q : M.Port, M.portEdge q = g → M.portAtom q = M.portAtom p₀ := by
    by_cases hC : M.atomKind (M.portAtom p₀) = .C
    · -- the class is the fixed end alone
      have hclass : ∀ g : M.Edge, M.SameMaximalOvSegment e g → g = e := by
        intro g hg
        induction hg with
        | refl => rfl
        | tail _ hstep ih =>
            rename_i b c _
            subst ih
            exfalso
            rcases hstep with ⟨o, hO, hs⟩ | ⟨o, hO, hs⟩
            · have := (hlocal _ _ hs.1).1
              rw [← this] at hC
              rw [hO] at hC
              exact AtomKind.noConfusion hC
            · have := (hlocal _ _ hs.2.1).1
              rw [← this] at hC
              rw [hO] at hC
              exact AtomKind.noConfusion hC
      intro g hg q hq
      rw [hclass g hg] at hq
      exact congrArg M.portAtom (M.nonemptyEnd_unique_port hpath he hq hp₀)
    · -- the class is the simple pair at an O-atom
      have hO : M.atomKind (M.portAtom p₀) = .O := by
        cases hkind : M.atomKind (M.portAtom p₀) with
        | C => exact absurd hkind hC
        | O => rfl
      have hfixedAt : M.IsFixedEndAt (M.portAtom p₀) e :=
        ⟨(M.mem_edgesAtAtom _ e).mpr ⟨p₀, rfl, hp₀⟩, he⟩
      obtain ⟨f, hfixed, hfree, hpair⟩ := hreg (M.portAtom p₀) hO e hfixedAt
      -- the free partner also has a single port, and it sits at the same atom
      obtain ⟨q₀, hq₀⟩ : ∃ q₀ : M.Port, M.portEdge q₀ = f := by
        rcases hpair with hs | hs
        · obtain ⟨q, _, _, hqedge⟩ :=
            (M.edgeAtAtomOnSide_iff _ _ f).mp hs.2.1
          exact ⟨q, hqedge⟩
        · obtain ⟨q, _, _, hqedge⟩ :=
            (M.edgeAtAtomOnSide_iff _ _ f).mp hs.1
          exact ⟨q, hqedge⟩
      have hlocalF : ∀ (o : M.Atom) (side : Side), M.EdgeAtAtomOnSide o side f →
          o = M.portAtom q₀ ∧ side = M.portSide q₀ :=
        fun _ _ h => M.eq_of_edgeAtAtomOnSide_nonemptyEnd hpath hfree hq₀ h
      have hq₀atom : M.portAtom q₀ = M.portAtom p₀ := by
        rcases hpair with hs | hs
        · exact ((hlocalF _ _ hs.2.1).1).symm
        · exact ((hlocalF _ _ hs.1).1).symm
      -- the serial step in the direction dictated by the side of `p₀`
      have hclass : ∀ g : M.Edge, M.SameMaximalOvSegment e g →
          g = e ∨ g = f := by
        intro g hg
        induction hg with
        | refl => exact Or.inl rfl
        | tail _ hstep ih =>
            rename_i b c _
            rcases hpair with hs | hs
            · -- `e` is below `f` at the O-atom
              have hnext : M.OSerialNext e f := ⟨M.portAtom p₀, hO, hs⟩
              have hsideE : M.portSide p₀ = .bottom := ((hlocal _ _ hs.1).2).symm
              have hsideF : M.portSide q₀ = .top := ((hlocalF _ _ hs.2.1).2).symm
              rcases ih with rfl | rfl
              · rcases hstep with hstep | hstep
                · exact Or.inr (hpath.oSerialNext_right_unique hstep hnext)
                · exfalso
                  rcases hstep with ⟨o, _, hs'⟩
                  have := (hlocal _ _ hs'.2.1).2
                  rw [hsideE] at this
                  exact Side.noConfusion this
              · rcases hstep with hstep | hstep
                · exfalso
                  rcases hstep with ⟨o, _, hs'⟩
                  have := (hlocalF _ _ hs'.1).2
                  rw [hsideF] at this
                  exact Side.noConfusion this
                · exact Or.inl (hpath.oSerialNext_left_unique hstep hnext)
            · -- `f` is below `e` at the O-atom
              have hnext : M.OSerialNext f e := ⟨M.portAtom p₀, hO, hs⟩
              have hsideE : M.portSide p₀ = .top := ((hlocal _ _ hs.2.1).2).symm
              have hsideF : M.portSide q₀ = .bottom := ((hlocalF _ _ hs.1).2).symm
              rcases ih with rfl | rfl
              · rcases hstep with hstep | hstep
                · exfalso
                  rcases hstep with ⟨o, _, hs'⟩
                  have := (hlocal _ _ hs'.1).2
                  rw [hsideE] at this
                  exact Side.noConfusion this
                · exact Or.inr (hpath.oSerialNext_left_unique hstep hnext)
              · rcases hstep with hstep | hstep
                · exact Or.inl (hpath.oSerialNext_right_unique hstep hnext)
                · exfalso
                  rcases hstep with ⟨o, _, hs'⟩
                  have := (hlocalF _ _ hs'.2.1).2
                  rw [hsideF] at this
                  exact Side.noConfusion this
      intro g hg q hq
      rcases hclass g hg with rfl | rfl
      · exact congrArg M.portAtom (M.nonemptyEnd_unique_port hpath he hq hp₀)
      · rw [congrArg M.portAtom
          (M.nonemptyEnd_unique_port hpath hfree hq hq₀)]
        exact hq₀atom
  intro b hb
  obtain ⟨q, hq, hseg⟩ := (M.mem_segmentAtoms e b).mp hb
  rw [Finset.mem_singleton, ← hq]
  exact key _ hseg q rfl

/-- **Remark 8.7, contrapositive form.**  A maximal ov-segment meeting two
distinct atoms contains no fixed end. -/
theorem edgeForm_ne_fixed_of_two_atoms (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular) {e : M.Edge}
    {a b : M.Atom} (ha : a ∈ M.segmentAtoms e) (hb : b ∈ M.segmentAtoms e)
    (hab : a ≠ b) {f : M.Edge} (hf : M.SameMaximalOvSegment e f) :
    M.edgeForm f ≠ .nonemptyEnd .fixed := by
  classical
  intro hfixed
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : M.Port, M.portEdge p₀ = f := by
    have hone := hpath.nonemptyEndArity f .fixed hfixed
    obtain ⟨u, huniq⟩ := Finset.card_eq_one.mp hone
    refine ⟨u, ?_⟩
    have : u ∈ M.portsOfEdge f := by rw [huniq]; exact Finset.mem_singleton_self u
    exact (M.mem_portsOfEdge f u).mp this
  have hsub := M.segmentAtoms_subset_singleton_of_fixed hpath hreg hfixed hp₀
  rw [← M.segmentAtoms_congr hf] at hsub
  have ha' := Finset.mem_singleton.mp (hsub ha)
  have hb' := Finset.mem_singleton.mp (hsub hb)
  exact hab (ha'.trans hb'.symm)

/-- A broken segment meets an atom that has been cut away, hence meets at least
two atoms once a surviving atom sits on it. -/
theorem exists_removed_atom_of_not_segmentIntact (M : RawIncidence)
    {S : Finset M.Atom} {e : M.Edge} (h : ¬ M.SegmentIntact S e) :
    ∃ b ∈ M.segmentAtoms e, b ∉ S := by
  classical
  unfold SegmentIntact at h
  rw [Finset.not_subset] at h
  exact h

/-! ## Monotonicity of fixed ends -/

/-- On a segment that is broken in both states the decoration agrees: it
depends only on the atom kind and the port side. -/
theorem portForm_eq_of_both_broken (M : RawIncidence) {S T : Finset M.Atom}
    {p : M.Port} (hS : ¬ M.SegmentIntact S (M.portEdge p))
    (hT : ¬ M.SegmentIntact T (M.portEdge p)) :
    M.portForm S p = M.portForm T p := by
  classical
  unfold portForm
  simp only [hS, hT, ite_false]

/-- Cutting never turns a fixed end into a non-fixed edge at a surviving atom.
This is the half of Definition 8.3 that Definition 12.1's monotonicity argument
uses. -/
theorem portForm_fixed_mono (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hreg : M.IsRegular) {S T : Finset M.Atom} (hsub : T ⊆ S) {p : M.Port}
    (hmem : M.portAtom p ∈ T)
    (hfix : M.portForm S p = .nonemptyEnd .fixed) :
    M.portForm T p = .nonemptyEnd .fixed := by
  classical
  by_cases hT : M.SegmentIntact T (M.portEdge p)
  · have hS : M.SegmentIntact S (M.portEdge p) := hT.mono hsub
    rw [M.portForm_of_intact hT, ← M.portForm_of_intact hS]
    exact hfix
  · by_cases hS : M.SegmentIntact S (M.portEdge p)
    · -- the segment was intact and carried a fixed end, so it had one atom
      exfalso
      rw [M.portForm_of_intact hS] at hfix
      obtain ⟨b, hb, hbT⟩ := M.exists_removed_atom_of_not_segmentIntact hT
      have hsingle :=
        M.segmentAtoms_subset_singleton_of_fixed hpath hreg hfix (p₀ := p) rfl
      have : b = M.portAtom p := Finset.mem_singleton.mp (hsingle hb)
      exact hbT (this ▸ hmem)
    · -- both broken: the decoration only depends on the atom kind and side
      rw [← M.portForm_eq_of_both_broken hS hT]
      exact hfix

/-! ## The degree law -/

/-- The ports of an atom at which a cut creates a new fixed end. -/
noncomputable def newlyFixedPortsAt (M : RawIncidence) (S T : Finset M.Atom)
    (a : M.Atom) : Finset M.Port := by
  classical
  exact (M.portsAtAtom a).filter fun p =>
    M.portForm S p ≠ .nonemptyEnd .fixed ∧
      M.portForm T p = .nonemptyEnd .fixed

theorem mem_newlyFixedPortsAt (M : RawIncidence) (S T : Finset M.Atom)
    (a : M.Atom) (p : M.Port) :
    p ∈ M.newlyFixedPortsAt S T a ↔
      M.portAtom p = a ∧ M.portForm S p ≠ .nonemptyEnd .fixed ∧
        M.portForm T p = .nonemptyEnd .fixed := by
  classical
  simp [newlyFixedPortsAt]

/-- **The degree law of Definition 8.3.**  Cutting the atoms of `S \ T` away as
free lowers the degree of a surviving atom by exactly the number of new fixed
ends it receives. -/
theorem degreeIn_add_card_newlyFixedPortsAt (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular) {S T : Finset M.Atom}
    (hsub : T ⊆ S) {a : M.Atom} (ha : a ∈ T) :
    M.degreeIn T a + (M.newlyFixedPortsAt S T a).card = M.degreeIn S a := by
  classical
  have hunion :
      M.nonFixedPortsIn S a =
        M.nonFixedPortsIn T a ∪ M.newlyFixedPortsAt S T a := by
    ext p
    simp only [mem_nonFixedPortsIn, mem_newlyFixedPortsAt, Finset.mem_union]
    constructor
    · rintro ⟨hatom, hS⟩
      by_cases hT : M.portForm T p = .nonemptyEnd .fixed
      · exact Or.inr ⟨hatom, hS, hT⟩
      · exact Or.inl ⟨hatom, hT⟩
    · rintro (⟨hatom, hT⟩ | ⟨hatom, hS, _⟩)
      · refine ⟨hatom, ?_⟩
        intro hS
        exact hT (M.portForm_fixed_mono hpath hreg hsub (hatom ▸ ha) hS)
      · exact ⟨hatom, hS⟩
  have hdisj :
      Disjoint (M.nonFixedPortsIn T a) (M.newlyFixedPortsAt S T a) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    rw [mem_nonFixedPortsIn] at hp
    rw [mem_newlyFixedPortsAt] at hq
    exact hp.2 hq.2.2
  unfold degreeIn
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- **Remark 8.6(2).**  A cut creates a new fixed end at a surviving atom only
along a maximal ov-segment that was intact and also meets a cut atom: the atom
is ov-adjacent to an atom of the cut set in the sense of Definition 8.4(1), and
no other atom receives a new fixed end. -/
theorem exists_cut_atom_of_mem_newlyFixedPortsAt (M : RawIncidence)
    {S T : Finset M.Atom} (hsub : T ⊆ S) {a : M.Atom} {p : M.Port}
    (hp : p ∈ M.newlyFixedPortsAt S T a) :
    M.SegmentIntact S (M.portEdge p) ∧
      ¬ M.SegmentIntact T (M.portEdge p) ∧
      ∃ b ∈ M.segmentAtoms (M.portEdge p), b ∈ S ∧ b ∉ T := by
  classical
  rw [mem_newlyFixedPortsAt] at hp
  obtain ⟨_, hS, hT⟩ := hp
  have hTbroken : ¬ M.SegmentIntact T (M.portEdge p) := by
    intro hintact
    apply hS
    rw [M.portForm_of_intact (hintact.mono hsub),
      ← M.portForm_of_intact hintact]
    exact hT
  have hSintact : M.SegmentIntact S (M.portEdge p) := by
    by_contra hSbroken
    exact hS ((M.portForm_eq_of_both_broken hSbroken hTbroken).trans hT)
  obtain ⟨b, hb, hbT⟩ := M.exists_removed_atom_of_not_segmentIntact hTbroken
  exact ⟨hSintact, hTbroken, b, hb, hSintact hb, hbT⟩

/-- The converse half of Remark 8.6(2): a surviving atom on a segment that the
cut destroys does receive a new fixed end on every one of its ports along that
segment, except for the free half of the simple pair created at an O-atom. -/
theorem portForm_eq_fixed_of_broken_of_cAtom (M : RawIncidence)
    {T : Finset M.Atom} {p : M.Port}
    (hT : ¬ M.SegmentIntact T (M.portEdge p))
    (hC : M.atomKind (M.portAtom p) = .C) :
    M.portForm T p = .nonemptyEnd .fixed :=
  M.portForm_of_broken_cAtom hT hC

/-! ## Intact segments with two atoms carry no fixed end -/

/-- On an intact maximal ov-segment carrying two distinct atoms, no port carries
a fixed end. -/
theorem portForm_ne_fixed_on_segment (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular) {S : Finset M.Atom}
    {e : M.Edge} (hintact : M.SegmentIntact S e) {x y : M.Atom}
    (hx : x ∈ M.segmentAtoms e) (hy : y ∈ M.segmentAtoms e) (hxy : x ≠ y)
    {r : M.Port} (hr : M.SameMaximalOvSegment e (M.portEdge r)) :
    M.portForm S r ≠ .nonemptyEnd .fixed := by
  rw [M.portForm_of_intact ((M.segmentIntact_congr S hr).mp hintact)]
  exact M.edgeForm_ne_fixed_of_two_atoms hpath hreg hx hy hxy hr


end RawIncidence

end Boltzmann.Molecule
