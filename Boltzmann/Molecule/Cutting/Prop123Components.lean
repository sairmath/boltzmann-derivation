module

public import Boltzmann.Molecule.Cutting.UpComponents
public import Boltzmann.Molecule.Cutting.Definition94
public import Boltzmann.Molecule.Cutting.ToyLayerPaths
public import Boltzmann.Molecule.Definition320
public import Boltzmann.Molecule.AllParticleLineLifespanCoverage

/-!
# The (PL) argument: `#comp + #ee ≤ |H|`

Locked source: arXiv:2408.07818v3, proof of Proposition 12.3, Part 1,
printed page 130:

> "We first prove `ν ≥ 0`.  By Proposition 12.2 (2) we have `#{4} ≤ #comp`,
> where `#comp` is the number of components of `M`, so it suffices to show
> `#comp + #ee ≤ |H|`.  Here we present an argument which will be used many
> times later in different variants, which we refer to as the (PL) argument
> below (see Figure 43).  Start from any component `W` of `M`; by Proposition
> 10.4 (5), this `W` must intersect a particle line `p ∈ p(Mℓ′)` for some
> `ℓ′`.  By Proposition 10.4 (7), this `p` is equal to or connected to some
> `p′ ∈ r(Mℓ′+1)` via `Mℓ′+1`; in either case `p′` also intersects `W` (note
> that each particle line can intersect at most one component of `M`, see
> Remark 10.5).  We then replace `p` by `p′` and repeat the same argument to
> get `p′′ ∈ r(Mℓ′+2)` and so on, in the end we see that `W` must intersect a
> particle line `q ∈ r(Mℓ) = H` (in particular this `q ∈ H` is not an empty
> end).  Since each `q` intersects at most one component of `M`, this shows
> that `#comp` is bounded by the number of particle lines in `H` that are not
> empty ends.  On the other hand, if `p` is any particle line which is an
> empty end, then `p ∈ p(Mℓ′)` for some `ℓ′`, and contains no atom; by
> repeating Proposition 10.4 (7) we know that `p` must also belong to `H`.
> This means that `#ee` is equal to the number of particle lines in `H` that
> are empty ends, so putting together we obtain that `#comp + #ee ≤ |H|`, as
> desired."

Proposition 10.4(7) is Definition 3.20(1b), carried as the clause-B
hypothesis at every layer; Proposition 10.4(5)'s first sentence, that every
line occurs in some layer, is the all-line lifespan boundary carried by the
exact `F` predicate.  Remark 10.5 for the whole molecule is the connectivity
of the atoms of one particle line along its bonds.  Components are the bond
components of the whole molecule; the ov-components of `UpComponents` inject
into them.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-! ## Bond components of the whole molecule and ov-components -/

/-- Bond connectivity inside a subset lifts to the whole molecule. -/
theorem sameBondComponentWithin_univ_of_subset (M : RawIncidence) {A : Finset M.Atom}
    {a b : M.AtomIn A} (h : M.SameBondComponentWithin A a b) :
    M.SameBondComponentWithin Finset.univ ⟨a.1, Finset.mem_univ _⟩
      ⟨b.1, Finset.mem_univ _⟩ := by
  induction h with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ hxy
  | refl x => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Bond-connected atoms are ov-connected. -/
theorem ovConnected_of_sameBondComponent_univ (M : RawIncidence) {a b : M.Atom}
    (h : M.SameBondComponentWithin Finset.univ ⟨a, Finset.mem_univ a⟩
      ⟨b, Finset.mem_univ b⟩) : M.OvConnected a b := by
  have key : ∀ x y : M.AtomIn (Finset.univ : Finset M.Atom),
      M.SameBondComponentWithin Finset.univ x y → M.OvConnected x.1 y.1 := by
    intro x y hxy
    induction hxy with
    | rel x y hxy => exact M.ovConnected_of_ovAdjacent (M.ovAdjacent_of_bondAdjacent hxy)
    | refl x => exact M.ovConnected_refl _
    | symm _ _ _ ih => exact M.ovConnected_symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact M.ovConnected_trans ih₁ ih₂
  exact key _ _ h

/-- The ov-components of the molecule inject into its bond components. -/
theorem ovComponentCount_le_bondComponentNumber_univ (M : RawIncidence) :
    M.ovComponentCount ≤ M.bondComponentNumber Finset.univ := by
  classical
  unfold ovComponentCount bondComponentNumber
  have hanchor : ∀ C ∈ M.ovComponents Finset.univ, ∃ a : M.Atom,
      M.ovComponentOf Finset.univ a = C := by
    intro C hC
    obtain ⟨a, _, ha⟩ := (M.mem_ovComponents _ C).mp hC
    exact ⟨a, ha⟩
  let f : ↥(M.ovComponents Finset.univ) → M.BondComponent Finset.univ := fun C =>
    M.atomBondComponent Finset.univ ⟨Classical.choose (hanchor C.1 C.2), Finset.mem_univ _⟩
  have hf : Function.Injective f := by
    intro C D hCD
    have hC := Classical.choose_spec (hanchor C.1 C.2)
    have hD := Classical.choose_spec (hanchor D.1 D.2)
    have hsame := (M.bondComponentMk_eq_iff Finset.univ _ _).mp hCD
    have hov := M.ovConnected_of_sameBondComponent_univ hsame
    apply Subtype.ext
    rw [← hC, ← hD]
    ext x
    rw [M.mem_ovComponentOf, M.mem_ovComponentOf]
    constructor
    · rintro ⟨hx, hconn⟩
      exact ⟨hx, M.ovConnected_trans (M.ovConnected_symm hov) hconn⟩
    · rintro ⟨hx, hconn⟩
      exact ⟨hx, M.ovConnected_trans hov hconn⟩
  have := Fintype.card_le_of_injective f hf
  rwa [Fintype.card_coe] at this

end RawIncidence

namespace MoleculeData

variable (data : MoleculeData)

attribute [local instance] Classical.propDecidable

/-! ## Remark 10.5 for the whole molecule -/

/-- Two atoms of one particle line lie in one bond component of the whole
molecule. -/
theorem sameBondComponent_univ_of_atomOnLine (h : data.WellFormed) {line : data.incidence.Line}
    {a b : data.incidence.Atom} (ha : data.incidence.AtomOnLine a line)
    (hb : data.incidence.AtomOnLine b line) :
    data.incidence.SameBondComponentWithin Finset.univ ⟨a, Finset.mem_univ a⟩
      ⟨b, Finset.mem_univ b⟩ :=
  data.layers.toy_sameLine_connected_of_layer_convex h.layerWellFormed h.linePathWellFormed
    Finset.univ (fun _ _ _ _ _ _ _ => Finset.mem_univ _) line
    ⟨a, Finset.mem_univ a⟩ ⟨b, Finset.mem_univ b⟩ ha hb

/-- A particle line meets a bond component of the whole molecule. -/
def LineMeetsUnivComponent (W : data.incidence.BondComponent Finset.univ)
    (line : data.incidence.Line) : Prop :=
  ∃ atom : data.incidence.Atom,
    data.incidence.atomBondComponent Finset.univ ⟨atom, Finset.mem_univ atom⟩ = W ∧
      data.incidence.AtomOnLine atom line

/-- A line meets at most one component of the whole molecule. -/
theorem lineMeetsUnivComponent_unique (h : data.WellFormed)
    {W W' : data.incidence.BondComponent Finset.univ} {line : data.incidence.Line}
    (hW : data.LineMeetsUnivComponent W line) (hW' : data.LineMeetsUnivComponent W' line) :
    W = W' := by
  obtain ⟨a, ha, haline⟩ := hW
  obtain ⟨b, hb, hbline⟩ := hW'
  rw [← ha, ← hb]
  exact (data.incidence.bondComponentMk_eq_iff Finset.univ _ _).mpr
    (data.sameBondComponent_univ_of_atomOnLine h haline hbline)

/-- A connection via a layer transports meeting a whole-molecule component.
-/
theorem lineMeetsUnivComponent_of_connected (h : data.WellFormed)
    {W : data.incidence.BondComponent Finset.univ} {line other : data.incidence.Line}
    (A : Finset data.incidence.Atom)
    (hconn : data.incidence.LinesConnectedVia A line other)
    (hmeets : data.LineMeetsUnivComponent W line) : data.LineMeetsUnivComponent W other := by
  obtain ⟨a, ha, haline⟩ := hmeets
  obtain ⟨x, y, hx, hy, hxline, hyother, hxy⟩ := hconn
  refine ⟨y, ?_, hyother⟩
  rw [← ha]
  apply (data.incidence.bondComponentMk_eq_iff Finset.univ _ _).mpr
  exact Relation.EqvGen.symm _ _
    (Relation.EqvGen.trans _ _ _ (data.sameBondComponent_univ_of_atomOnLine h haline hxline)
      (data.incidence.sameBondComponentWithin_univ_of_subset hxy))

/-! ## Crossing lines occur one layer higher -/

/-- The physical layer above a non-top layer. -/
def AtomLayer.succ {bounds : LayerBounds} (k : AtomLayer bounds) (hk : k.1 < bounds.ellHi) :
    AtomLayer bounds :=
  ⟨k.1 + 1, by
    rw [Finset.mem_Icc]
    exact ⟨(AtomLayer.lower_le k).trans (Nat.le_succ _), hk⟩⟩

theorem lineOccursAt_succ_of_lineCrossesAt {line : data.incidence.Line}
    {k : AtomLayer data.layers.bounds} (hk : k.1 < data.layers.bounds.ellHi)
    (hcross : data.layers.LineCrossesAt line k) :
    data.layers.LineOccursAt line (AtomLayer.succ k hk) := by
  obtain ⟨hstart, hafter⟩ := hcross
  refine ⟨hstart.trans (Nat.le_succ _), ?_⟩
  rw [FinishLayer.contains_iff_le_endpointIndex]
  rw [FinishLayer.strictlyAfter_iff_succ_le_endpointIndex] at hafter
  exact hafter

/-! ## The (PL) iteration -/

/-- **The (PL) argument.**  A property of lines transported along
clause-B connections, and held by a line crossing some layer, is held by a
root line. -/
theorem exists_isRootLine_of_lineCrossesAt (h : data.WellFormed)
    (hB : ∀ layer, data.Definition320ClauseBAt h layer)
    (Q : data.incidence.Line → Prop)
    (htransport : ∀ (k : AtomLayer data.layers.bounds) (line other : data.incidence.Line),
      data.incidence.LinesConnectedVia (data.layers.atomsAt k) line other → Q line → Q other) :
    ∀ (n : ℕ) (k : AtomLayer data.layers.bounds), data.layers.bounds.ellHi = k.1 + n →
      ∀ line : data.incidence.Line, data.layers.LineCrossesAt line k → Q line →
        ∃ root : data.incidence.Line, data.layers.IsRootLine root ∧ Q root := by
  intro n
  induction n with
  | zero =>
      intro k hk line hcross hQ
      have hktop : k = data.layers.bounds.top := Subtype.ext (by simp [LayerBounds.top]; omega)
      rw [hktop] at hcross
      exact ⟨line, (data.layers.lineCrossesAt_top_iff_isRootLine line).mp hcross, hQ⟩
  | succ n ih =>
      intro k hk line hcross hQ
      have hlt : k.1 < data.layers.bounds.ellHi := by omega
      set k' := AtomLayer.succ k hlt with hk'
      have hk'n : data.layers.bounds.ellHi = k'.1 + n := by
        show data.layers.bounds.ellHi = k.1 + 1 + n
        omega
      have hoccurs : line ∈ data.layers.linesOccurringAt k' :=
        (data.layers.mem_linesOccurringAt k' line).mpr
          (data.lineOccursAt_succ_of_lineCrossesAt hlt hcross)
      rcases (hB k').1 line hoccurs with ⟨root, hroot, hconn⟩ | hcross'
      · exact ih k' hk'n root ((data.layers.mem_linesCrossingAt k' root).mp hroot)
          (htransport k' line root hconn hQ)
      · exact ih k' hk'n line ((data.layers.mem_linesCrossingAt k' line).mp hcross') hQ

/-- A line occurring in some layer that has a transported property reaches
a root line with that property. -/
theorem exists_isRootLine_of_lineOccursAt (h : data.WellFormed)
    (hB : ∀ layer, data.Definition320ClauseBAt h layer)
    (Q : data.incidence.Line → Prop)
    (htransport : ∀ (k : AtomLayer data.layers.bounds) (line other : data.incidence.Line),
      data.incidence.LinesConnectedVia (data.layers.atomsAt k) line other → Q line → Q other)
    {line : data.incidence.Line} {k : AtomLayer data.layers.bounds}
    (hoccurs : data.layers.LineOccursAt line k) (hQ : Q line) :
    ∃ root : data.incidence.Line, data.layers.IsRootLine root ∧ Q root := by
  have hmem : line ∈ data.layers.linesOccurringAt k :=
    (data.layers.mem_linesOccurringAt k line).mpr hoccurs
  have hn : data.layers.bounds.ellHi = k.1 + (data.layers.bounds.ellHi - k.1) := by
    have := AtomLayer.le_upper k
    omega
  rcases (hB k).1 line hmem with ⟨root, hroot, hconn⟩ | hcross
  · exact data.exists_isRootLine_of_lineCrossesAt h hB Q htransport _ k hn root
      ((data.layers.mem_linesCrossingAt k root).mp hroot) (htransport k line root hconn hQ)
  · exact data.exists_isRootLine_of_lineCrossesAt h hB Q htransport _ k hn line
      ((data.layers.mem_linesCrossingAt k line).mp hcross) hQ

/-- Every atom lies on a particle line. -/
theorem exists_atomOnLine (h : data.WellFormed) (a : data.incidence.Atom) :
    ∃ line : data.incidence.Line, data.incidence.AtomOnLine a line := by
  classical
  have hcard := data.incidence.card_topPortsAt h.atomsHaveTwoTopPorts a
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (data.incidence.topPortsAt a).card)
  have hpatom : data.incidence.portAtom p = a := by
    have := hp
    simp only [RawIncidence.topPortsAt, RawIncidence.portsAtAtomOnSide, Finset.mem_filter] at this
    exact this.2.1
  exact ⟨data.incidence.lineOfEdge (data.incidence.portEdge p), p, hpatom, rfl⟩

/-- **Every component of the molecule meets a root line.** -/
theorem exists_isRootLine_meets (h : data.WellFormed)
    (hB : ∀ layer, data.Definition320ClauseBAt h layer)
    (W : data.incidence.BondComponent Finset.univ) :
    ∃ root : data.incidence.Line, data.layers.IsRootLine root ∧
      data.LineMeetsUnivComponent W root := by
  classical
  set a := (data.incidence.bondComponentRepresentative Finset.univ W).1 with ha
  obtain ⟨line, hline⟩ := data.exists_atomOnLine h a
  have hmeets : data.LineMeetsUnivComponent W line := by
    refine ⟨a, ?_, hline⟩
    show Quotient.mk _ (data.incidence.bondComponentRepresentative Finset.univ W) = W
    exact Quotient.out_eq W
  have hoccurs : data.layers.LineOccursAt line (data.layers.atomLayer a) :=
    h.layerWellFormed.atomsWithinLifespans hline
  exact data.exists_isRootLine_of_lineOccursAt h hB (data.LineMeetsUnivComponent W)
    (fun k _ _ hconn hQ => data.lineMeetsUnivComponent_of_connected h _ hconn hQ) hoccurs hmeets

/-- **Every atom-free line is a root line.** -/
theorem isRootLine_of_atomsOnLine_eq_empty (h : data.WellFormed)
    (hB : ∀ layer, data.Definition320ClauseBAt h layer)
    (hspan : data.layers.AllParticleLinesHaveNonemptyLifespan) {line : data.incidence.Line}
    (hempty : data.incidence.atomsOnLine line = ∅) : data.layers.IsRootLine line := by
  obtain ⟨k, hk⟩ := (data.layers.allParticleLinesHaveNonemptyLifespan_iff.mp hspan) line
  obtain ⟨root, hroot, hQ⟩ := data.exists_isRootLine_of_lineOccursAt h hB
    (fun l => l = line)
    (fun _ l _ hconn hQ => by
      subst hQ
      obtain ⟨atom, _, hatom⟩ := hconn.first_intersects
      have := (data.incidence.mem_atomsOnLine l atom).mpr hatom
      rw [hempty] at this
      exact absurd this (Finset.notMem_empty _)) hk rfl
  rw [← hQ]
  exact hroot

/-! ## `#comp + #ee ≤ |H|` -/

/-- The line of an empty end has no atom. -/
theorem atomsOnLine_lineOfEdge_eq_empty_of_emptyEnd (h : data.WellFormed)
    {e : data.incidence.Edge} (he : data.incidence.edgeForm e = .emptyEnd) :
    data.incidence.atomsOnLine (data.incidence.lineOfEdge e) = ∅ := by
  have hbottom : data.incidence.IsBottomEnd e := data.incidence.emptyEnd_mem_bottomEndEdges he
  have hkey : (h.linePathWellFormed.lineEnds.bottomEndOf (data.incidence.lineOfEdge e)).1 = e :=
    congrArg Subtype.val (h.linePathWellFormed.lineEnds.bottomEndOf_lineOfEdge
      (⟨e, hbottom⟩ : data.incidence.BottomEnd))
  exact data.incidence.atomsOnLine_eq_empty_of_bottom_emptyEnd h.linePathWellFormed _
    (by rw [hkey]; exact he)

/-- Distinct empty ends lie on distinct lines. -/
theorem lineOfEdge_injOn_emptyEnds (h : data.WellFormed) {e e' : data.incidence.Edge}
    (he : data.incidence.edgeForm e = .emptyEnd) (he' : data.incidence.edgeForm e' = .emptyEnd)
    (hline : data.incidence.lineOfEdge e = data.incidence.lineOfEdge e') : e = e' := by
  have hb : data.incidence.IsBottomEnd e := data.incidence.emptyEnd_mem_bottomEndEdges he
  have hb' : data.incidence.IsBottomEnd e' := data.incidence.emptyEnd_mem_bottomEndEdges he'
  have h₁ := h.linePathWellFormed.lineEnds.bottomEndOf_lineOfEdge
    (⟨e, hb⟩ : data.incidence.BottomEnd)
  have h₂ := h.linePathWellFormed.lineEnds.bottomEndOf_lineOfEdge
    (⟨e', hb'⟩ : data.incidence.BottomEnd)
  rw [hline] at h₁
  exact congrArg Subtype.val (h₁.symm.trans h₂)

/-- **Proposition 12.3, Part 1.**  The number of components of the molecule
plus the number of empty ends is at most the number of root lines. -/
theorem bondComponentNumber_univ_add_emptyEndCount_le_rootLineNumber (h : data.WellFormed)
    (hB : ∀ layer, data.Definition320ClauseBAt h layer)
    (hspan : data.layers.AllParticleLinesHaveNonemptyLifespan) :
    data.incidence.bondComponentNumber Finset.univ + RawIncidence.GoodnessContext.emptyEndCount data.incidence ≤
      data.layers.rootLineNumber := by
  classical
  let rootOf : data.incidence.BondComponent Finset.univ → data.incidence.Line := fun W =>
    Classical.choose (data.exists_isRootLine_meets h hB W)
  have hrootOf : ∀ W, data.layers.IsRootLine (rootOf W) ∧
      data.LineMeetsUnivComponent W (rootOf W) := fun W =>
    Classical.choose_spec (data.exists_isRootLine_meets h hB W)
  let emptyEdges := data.incidence.edgeFinset.filter fun e => data.incidence.edgeForm e = .emptyEnd
  let f : data.incidence.BondComponent Finset.univ ⊕ ↥emptyEdges → ↥data.layers.rootLines :=
    fun x => match x with
      | Sum.inl W => ⟨rootOf W, (data.layers.mem_rootLines _).mpr (hrootOf W).1⟩
      | Sum.inr e => ⟨data.incidence.lineOfEdge e.1, (data.layers.mem_rootLines _).mpr
          (data.isRootLine_of_atomsOnLine_eq_empty h hB hspan
            (data.atomsOnLine_lineOfEdge_eq_empty_of_emptyEnd h (Finset.mem_filter.mp e.2).2))⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hxy' := congrArg Subtype.val hxy
    match x, y, hxy' with
    | Sum.inl W, Sum.inl W', hxy' =>
        have hW := (hrootOf W).2
        have hW' := (hrootOf W').2
        change rootOf W = rootOf W' at hxy'
        rw [hxy'] at hW
        rw [data.lineMeetsUnivComponent_unique h hW hW']
    | Sum.inl W, Sum.inr e, hxy' =>
        exfalso
        obtain ⟨atom, _, hatom⟩ := (hrootOf W).2
        change rootOf W = data.incidence.lineOfEdge e.1 at hxy'
        rw [hxy'] at hatom
        have := (data.incidence.mem_atomsOnLine _ atom).mpr hatom
        rw [data.atomsOnLine_lineOfEdge_eq_empty_of_emptyEnd h (Finset.mem_filter.mp e.2).2] at this
        exact Finset.notMem_empty _ this
    | Sum.inr e, Sum.inl W, hxy' =>
        exfalso
        obtain ⟨atom, _, hatom⟩ := (hrootOf W).2
        change data.incidence.lineOfEdge e.1 = rootOf W at hxy'
        rw [← hxy'] at hatom
        have := (data.incidence.mem_atomsOnLine _ atom).mpr hatom
        rw [data.atomsOnLine_lineOfEdge_eq_empty_of_emptyEnd h (Finset.mem_filter.mp e.2).2] at this
        exact Finset.notMem_empty _ this
    | Sum.inr e, Sum.inr e', hxy' =>
        change data.incidence.lineOfEdge e.1 = data.incidence.lineOfEdge e'.1 at hxy'
        exact congrArg Sum.inr (Subtype.ext (data.lineOfEdge_injOn_emptyEnds h
          (Finset.mem_filter.mp e.2).2 (Finset.mem_filter.mp e'.2).2 hxy'))
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hcard
  exact hcard

end MoleculeData

end Boltzmann.Molecule
