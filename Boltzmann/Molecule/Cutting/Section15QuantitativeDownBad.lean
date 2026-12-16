module

public import Boltzmann.Molecule.Cutting.Prop123Components
public import Boltzmann.Molecule.ExactDefinition320

/-!
# The (PL) argument below the top layer: `#full(M<ℓ) + #ee ≤ s − κ`

Locked source: arXiv:2408.07818v3, proof of Proposition 6.3 assuming
Proposition 15.1, Case 2, printed page 178:

> "Alternatively, we can also perform the following cutting sequence: first
> cut `Mℓ` as free, then cut it using Proposition 15.1, then cut `M<ℓ` using
> DOWN. In this case, note that after cutting `Mℓ` as free, the number of
> empty ends plus full components of `M<ℓ` does not exceed `s − κ` (this is
> because, by the (PL) argument in Part 1 of the proof of Proposition 12.3,
> each such component must intersect a particle line in `r(M) = [s]`, and this
> particle line must not have an atom `Mℓ′` if this component is to be full;
> same for empty ends). By Proposition 12.2, we know that the number of bad
> molecules produced in cutting `M<ℓ` using DOWN, is at most `s − κ`."

with, on the same page, "Define also `κ` to be the number of root particle
lines that have an atom in `Mℓ′` (the other root particle lines occur as empty
ends in `Mℓ`)".  The parenthetical fixes the printed `Mℓ′` in both places as
the top layer `Mℓ`: only a bond to `Mℓ` turns into an end of `M<ℓ` when `Mℓ`
is cut, and `κ` complements the root lines that are empty in `Mℓ`.

The (PL) argument, proof of Proposition 12.3, Part 1, printed page 130:

> "Start from any component `W` of `M`; by Proposition 10.4 (5), this `W` must
> intersect a particle line `p ∈ p(Mℓ′)` for some `ℓ′`.  By Proposition 10.4
> (7), this `p` is equal to or connected to some `p′ ∈ r(Mℓ′+1)` via `Mℓ′+1`;
> in either case `p′` also intersects `W` (note that each particle line can
> intersect at most one component of `M`, see Remark 10.5).  We then replace
> `p` by `p′` and repeat the same argument to get `p′′ ∈ r(Mℓ′+2)` and so on,
> in the end we see that `W` must intersect a particle line `q ∈ r(Mℓ) = H`
> ... On the other hand, if `p` is any particle line which is an empty end,
> then `p ∈ p(Mℓ′)` for some `ℓ′`, and contains no atom; by repeating
> Proposition 10.4 (7) we know that `p` must also belong to `H`."

## What is proved

The top layer is `ℓ = ellHi`, and `M<ℓ` is `belowTopAtoms`, the atoms in
layers `< ℓ`.  The hypotheses are exactly what the truncation-error carrier
`F^trc.err` of Definition 3.20(4) provides: clause (1b) at every layer below
`ℓ` only, the all-line lifespan boundary (Proposition 10.4(5)), and the top
clause that every line occurring in `Mℓ` without an atom there is a root line.

* `noBondToTopComponentNumber_add_emptyEndCount_le`: the number of bond
  components of `M<ℓ` having no bond to an atom of `Mℓ`, plus the number of
  empty ends of `M`, is at most the number of root lines with no atom in `Mℓ`.
* `noBondToTopComponentNumber_add_emptyEndCount_add_kappa_le`: the same with
  `κ = #{root lines with an atom in Mℓ}` moved to the left, `≤ s = |r(M)|`.
* Corollaries reading the hypotheses from `Definition320TruncationTopClause`
  and from the actual carrier `ExactIsFTruncationErrorRepresentative`.

The climb is the (PL) iteration run only through layers `< ℓ`: it ends at a
line `q` occurring in `Mℓ` and meeting the component `W`.  If `q` had an atom
in `Mℓ`, that atom and the atom of `W` on `q` are bond-connected in the whole
molecule (Remark 10.5), and any such bond path leaves `M<ℓ` through a bond
from `W` to `Mℓ`; so for `W` without such a bond, `q` is empty in `Mℓ`, hence
a root line by the top clause.  The atoms of one line
below `ℓ` form one component of `M<ℓ` (the layer interval below `ℓ` is convex
along lines), so distinct components give distinct lines; an empty end gives
its own atom-free line.

A bond from a component of `M<ℓ` to `Mℓ` becomes a fixed end of that
component when `Mℓ` is cut as free (Definition 3.2: full means no fixed end),
so components full after that cut have no bond to `Mℓ`; that cut and its
fixed ends are not constructed here.

## Nonclaims

This is not (15.5) and not Proposition 6.3.  It does not construct the cut of
`Mℓ` as free, any DOWN execution on `M<ℓ`, or the bound
`#{4} ≤ #full components` of Proposition 12.2 for `M<ℓ`; the `{4}` count of
DOWN is not mentioned.  No root line is removed from `M`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

/-- Bond connectivity inside a subset lifts to any superset. -/
private theorem s15DownBad_sameBondComponentWithin_mono (M : RawIncidence)
    {A B : Finset M.Atom} (hAB : A ⊆ B) {a b : M.AtomIn A}
    (h : M.SameBondComponentWithin A a b) :
    M.SameBondComponentWithin B ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩ := by
  induction h with
  | rel _ _ hxy => exact Relation.EqvGen.rel _ _ hxy
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **A whole-molecule path out of an atom set leaves through a bond of the
component.**  If `a ∈ A` is bond-connected in the whole molecule to an atom
outside `A`, then some atom of the `A`-component of `a` is bond-adjacent to an
atom outside `A`. -/
theorem exists_bondAdjacent_notMem_of_sameBondComponent_univ (M : RawIncidence)
    (A : Finset M.Atom) (a : M.AtomIn A) {b : M.Atom} (hb : b ∉ A)
    (hab : M.SameBondComponentWithin Finset.univ ⟨a.1, Finset.mem_univ _⟩
      ⟨b, Finset.mem_univ _⟩) :
    ∃ x : M.AtomIn A, M.SameBondComponentWithin A a x ∧
      ∃ y : M.Atom, y ∉ A ∧ M.BondAdjacent x.1 y := by
  by_contra hnone
  have hclosed : ∀ x : M.AtomIn A, M.SameBondComponentWithin A a x →
      ∀ y : M.Atom, y ∉ A → ¬ M.BondAdjacent x.1 y := by
    intro x hx y hy hxy
    exact hnone ⟨x, hx, y, hy, hxy⟩
  have key : ∀ u v : M.AtomIn (Finset.univ : Finset M.Atom),
      M.SameBondComponentWithin Finset.univ u v →
        ((∃ hu : u.1 ∈ A, M.SameBondComponentWithin A a ⟨u.1, hu⟩) ↔
          (∃ hv : v.1 ∈ A, M.SameBondComponentWithin A a ⟨v.1, hv⟩)) := by
    intro u v huv
    induction huv with
    | rel x y hxy =>
        constructor
        · rintro ⟨hx, hax⟩
          by_cases hy : y.1 ∈ A
          · exact ⟨hy, Relation.EqvGen.trans _ _ _ hax (Relation.EqvGen.rel _ _ hxy)⟩
          · exact absurd hxy (hclosed ⟨x.1, hx⟩ hax y.1 hy)
        · rintro ⟨hy, hay⟩
          by_cases hx : x.1 ∈ A
          · exact ⟨hx, Relation.EqvGen.trans _ _ _ hay
              (Relation.EqvGen.rel _ _ (M.bondAdjacent_symm hxy))⟩
          · exact absurd (M.bondAdjacent_symm hxy) (hclosed ⟨y.1, hy⟩ hay x.1 hx)
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨hbA, _⟩ := (key _ _ hab).mp ⟨a.2, Relation.EqvGen.refl _⟩
  exact hb hbA

end RawIncidence

namespace MoleculeData

variable (data : MoleculeData)

/-! ## The atom set `M<ℓ` below the top layer -/

/-- The atoms strictly below the top layer `ℓ = ellHi`, the set `M<ℓ`. -/
def belowTopAtoms : Finset data.incidence.Atom :=
  data.incidence.atomFinset.filter fun atom =>
    (data.layers.atomLayer atom).1 < data.layers.bounds.ellHi

@[simp] theorem mem_belowTopAtoms (atom : data.incidence.Atom) :
    atom ∈ data.belowTopAtoms ↔
      (data.layers.atomLayer atom).1 < data.layers.bounds.ellHi := by
  simp [belowTopAtoms, RawIncidence.atomFinset]

/-- An atom lies outside `M<ℓ` exactly when it lies in the top layer `Mℓ`. -/
theorem notMem_belowTopAtoms_iff (atom : data.incidence.Atom) :
    atom ∉ data.belowTopAtoms ↔ atom ∈ data.layers.atomsAt data.layers.bounds.top := by
  rw [data.mem_belowTopAtoms, data.layers.mem_atomsAt]
  have hle := AtomLayer.le_upper (data.layers.atomLayer atom)
  have htop : (data.layers.bounds.top).1 = data.layers.bounds.ellHi := rfl
  constructor
  · intro hnot
    apply Subtype.ext
    rw [htop]
    omega
  · intro hat hlt
    rw [hat, htop] at hlt
    exact lt_irrefl _ hlt

/-- Every layer below the top lies in `M<ℓ`. -/
theorem atomsAt_subset_belowTopAtoms {k : AtomLayer data.layers.bounds}
    (hk : k.1 < data.layers.bounds.ellHi) :
    data.layers.atomsAt k ⊆ data.belowTopAtoms := by
  intro atom hatom
  rw [data.mem_belowTopAtoms, (data.layers.mem_atomsAt k atom).mp hatom]
  exact hk

/-- **Remark 10.5 for `M<ℓ`.**  Two atoms of one particle line below the top
layer lie in one bond component of `M<ℓ`. -/
theorem sameBondComponent_belowTop_of_atomOnLine (h : data.WellFormed)
    {line : data.incidence.Line} (a b : data.incidence.AtomIn data.belowTopAtoms)
    (ha : data.incidence.AtomOnLine a.1 line) (hb : data.incidence.AtomOnLine b.1 line) :
    data.incidence.SameBondComponentWithin data.belowTopAtoms a b :=
  data.layers.toy_sameLine_connected_of_layer_convex h.layerWellFormed
    h.linePathWellFormed data.belowTopAtoms
    (fun _ last middle _ hlast _ hhi =>
      (data.mem_belowTopAtoms middle).mpr
        (lt_of_le_of_lt hhi ((data.mem_belowTopAtoms last).mp hlast)))
    line a b ha hb

/-! ## Lines meeting a component of `M<ℓ` -/

/-- A particle line meets a bond component of `M<ℓ`. -/
def LineMeetsBelowTopComponent (W : data.incidence.BondComponent data.belowTopAtoms)
    (line : data.incidence.Line) : Prop :=
  ∃ atom : data.incidence.AtomIn data.belowTopAtoms,
    data.incidence.atomBondComponent data.belowTopAtoms atom = W ∧
      data.incidence.AtomOnLine atom.1 line

/-- A line meets at most one component of `M<ℓ`. -/
theorem lineMeetsBelowTopComponent_unique (h : data.WellFormed)
    {W W' : data.incidence.BondComponent data.belowTopAtoms} {line : data.incidence.Line}
    (hW : data.LineMeetsBelowTopComponent W line)
    (hW' : data.LineMeetsBelowTopComponent W' line) : W = W' := by
  obtain ⟨a, ha, haline⟩ := hW
  obtain ⟨b, hb, hbline⟩ := hW'
  rw [← ha, ← hb]
  exact (data.incidence.bondComponentMk_eq_iff data.belowTopAtoms _ _).mpr
    (data.sameBondComponent_belowTop_of_atomOnLine h a b haline hbline)

/-- A connection via a layer below the top transports meeting a component of
`M<ℓ`. -/
theorem lineMeetsBelowTopComponent_of_connected (h : data.WellFormed)
    {W : data.incidence.BondComponent data.belowTopAtoms} {line other : data.incidence.Line}
    {k : AtomLayer data.layers.bounds} (hk : k.1 < data.layers.bounds.ellHi)
    (hconn : data.incidence.LinesConnectedVia (data.layers.atomsAt k) line other)
    (hmeets : data.LineMeetsBelowTopComponent W line) :
    data.LineMeetsBelowTopComponent W other := by
  obtain ⟨a, ha, haline⟩ := hmeets
  obtain ⟨x, y, hx, hy, hxline, hyother, hxy⟩ := hconn
  have hsub := data.atomsAt_subset_belowTopAtoms hk
  refine ⟨⟨y, hsub hy⟩, ?_, hyother⟩
  rw [← ha]
  apply (data.incidence.bondComponentMk_eq_iff data.belowTopAtoms _ _).mpr
  exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _
    (data.sameBondComponent_belowTop_of_atomOnLine h a ⟨x, hsub hx⟩ haline hxline)
    (RawIncidence.s15DownBad_sameBondComponentWithin_mono data.incidence hsub hxy))

/-! ## The (PL) climb through the layers below the top -/

/-- **The (PL) climb below the top layer.**  A property of lines transported
along clause-(1b) connections at every layer below the top, and held by a line
occurring in some layer, is held by a line occurring in the top layer.  Only
clause (1b) below the top is used. -/
theorem exists_lineOccursAt_top_of_lineOccursAt (h : data.WellFormed)
    (hB : ∀ layer : AtomLayer data.layers.bounds, layer.1 < data.layers.bounds.ellHi →
      data.Definition320ClauseBAt h layer)
    (Q : data.incidence.Line → Prop)
    (htransport : ∀ k : AtomLayer data.layers.bounds, k.1 < data.layers.bounds.ellHi →
      ∀ line other : data.incidence.Line,
        data.incidence.LinesConnectedVia (data.layers.atomsAt k) line other →
          Q line → Q other)
    {line : data.incidence.Line} {k : AtomLayer data.layers.bounds}
    (hoccurs : data.layers.LineOccursAt line k) (hQ : Q line) :
    ∃ q : data.incidence.Line, data.layers.LineOccursAt q data.layers.bounds.top ∧ Q q := by
  have climb : ∀ (n : ℕ) (k : AtomLayer data.layers.bounds),
      data.layers.bounds.ellHi = k.1 + n → ∀ line : data.incidence.Line,
        data.layers.LineOccursAt line k → Q line →
          ∃ q : data.incidence.Line,
            data.layers.LineOccursAt q data.layers.bounds.top ∧ Q q := by
    intro n
    induction n with
    | zero =>
        intro k hk line hocc hQ
        have hktop : k = data.layers.bounds.top :=
          Subtype.ext (by simp [LayerBounds.top]; omega)
        subst hktop
        exact ⟨line, hocc, hQ⟩
    | succ n ih =>
        intro k hk line hocc hQ
        have hlt : k.1 < data.layers.bounds.ellHi := by omega
        have hk' : data.layers.bounds.ellHi = (AtomLayer.succ k hlt).1 + n := by
          show data.layers.bounds.ellHi = k.1 + 1 + n
          omega
        have hmem : line ∈ data.layers.linesOccurringAt k :=
          (data.layers.mem_linesOccurringAt k line).mpr hocc
        rcases (hB k hlt).1 line hmem with ⟨root, hroot, hconn⟩ | hcross
        · exact ih _ hk' root
            (data.lineOccursAt_succ_of_lineCrossesAt hlt
              ((data.layers.mem_linesCrossingAt k root).mp hroot))
            (htransport k hlt line root hconn hQ)
        · exact ih _ hk' line
            (data.lineOccursAt_succ_of_lineCrossesAt hlt
              ((data.layers.mem_linesCrossingAt k line).mp hcross)) hQ
  exact climb (data.layers.bounds.ellHi - k.1) k
    (by have := AtomLayer.le_upper k; omega) line hoccurs hQ

/-! ## Root lines with and without an atom in the top layer -/

/-- The root lines with no atom in the top layer `Mℓ`; there are `s − κ` of
them. -/
noncomputable def rootLinesAvoidingTop : Finset data.incidence.Line := by
  classical
  exact data.layers.rootLines.filter fun line =>
    ¬ data.incidence.LineIntersectsAtomSet (data.layers.atomsAt data.layers.bounds.top) line

/-- The `κ` root lines having an atom in the top layer `Mℓ`. -/
noncomputable def rootLinesMeetingTop : Finset data.incidence.Line := by
  classical
  exact data.layers.rootLines.filter fun line =>
    data.incidence.LineIntersectsAtomSet (data.layers.atomsAt data.layers.bounds.top) line

theorem mem_rootLinesAvoidingTop (line : data.incidence.Line) :
    line ∈ data.rootLinesAvoidingTop ↔
      data.layers.IsRootLine line ∧
        ¬ data.incidence.LineIntersectsAtomSet
          (data.layers.atomsAt data.layers.bounds.top) line := by
  classical
  unfold rootLinesAvoidingTop
  rw [Finset.mem_filter, LayerData.mem_rootLines]

theorem mem_rootLinesMeetingTop (line : data.incidence.Line) :
    line ∈ data.rootLinesMeetingTop ↔
      data.layers.IsRootLine line ∧
        data.incidence.LineIntersectsAtomSet
          (data.layers.atomsAt data.layers.bounds.top) line := by
  classical
  unfold rootLinesMeetingTop
  rw [Finset.mem_filter, LayerData.mem_rootLines]

/-- `(s − κ) + κ = s`. -/
theorem card_rootLinesAvoidingTop_add_card_rootLinesMeetingTop :
    data.rootLinesAvoidingTop.card + data.rootLinesMeetingTop.card =
      data.layers.rootLineNumber := by
  classical
  unfold rootLinesAvoidingTop rootLinesMeetingTop LayerData.rootLineNumber
  rw [add_comm]
  exact Finset.card_filter_add_card_filter_not _

/-! ## Components of `M<ℓ` without a bond to the top layer -/

/-- A bond component of `M<ℓ` none of whose atoms is bond-adjacent to an atom
of the top layer `Mℓ`.  A bond from `M<ℓ` to `Mℓ` becomes a fixed end of
`M<ℓ` when `Mℓ` is cut as free, so this is the condition the paper uses for a
component to be full after that cut. -/
def BelowTopComponentNoBondToTop (W : data.incidence.BondComponent data.belowTopAtoms) :
    Prop :=
  ∀ atom : data.incidence.AtomIn data.belowTopAtoms,
    data.incidence.atomBondComponent data.belowTopAtoms atom = W →
      ∀ other ∈ data.layers.atomsAt data.layers.bounds.top,
        ¬ data.incidence.BondAdjacent atom.1 other

/-- The number of bond components of `M<ℓ` with no bond to `Mℓ`. -/
noncomputable def noBondToTopComponentNumber : ℕ := by
  classical
  exact Fintype.card {W : data.incidence.BondComponent data.belowTopAtoms //
    data.BelowTopComponentNoBondToTop W}

/-- **(PL) for a component of `M<ℓ` without a bond to `Mℓ`.**  It meets a
root line having no atom in `Mℓ`. -/
theorem exists_mem_rootLinesAvoidingTop_meets (h : data.WellFormed)
    (hB : ∀ layer : AtomLayer data.layers.bounds, layer.1 < data.layers.bounds.ellHi →
      data.Definition320ClauseBAt h layer)
    (htop : ∀ line : data.incidence.Line,
      data.IsInducedEmptyLineAt data.layers.bounds.top line → data.layers.IsRootLine line)
    {W : data.incidence.BondComponent data.belowTopAtoms}
    (hW : data.BelowTopComponentNoBondToTop W) :
    ∃ root : data.incidence.Line, root ∈ data.rootLinesAvoidingTop ∧
      data.LineMeetsBelowTopComponent W root := by
  obtain ⟨a, haW⟩ := Quotient.exists_rep W
  obtain ⟨line, hline⟩ := data.exists_atomOnLine h a.1
  have hoccurs : data.layers.LineOccursAt line (data.layers.atomLayer a.1) :=
    h.layerWellFormed.atomsWithinLifespans hline
  obtain ⟨q, hqtop, hqW⟩ := data.exists_lineOccursAt_top_of_lineOccursAt h hB
    (data.LineMeetsBelowTopComponent W)
    (fun _ hk _ _ hconn hmeets => data.lineMeetsBelowTopComponent_of_connected h hk hconn hmeets)
    hoccurs ⟨a, haW, hline⟩
  have hnot : ¬ data.incidence.LineIntersectsAtomSet
      (data.layers.atomsAt data.layers.bounds.top) q := by
    rintro ⟨t, ht, htq⟩
    obtain ⟨x, hxW, hxq⟩ := hqW
    obtain ⟨x', hxx', y, hy, hxy⟩ :=
      data.incidence.exists_bondAdjacent_notMem_of_sameBondComponent_univ data.belowTopAtoms x
        ((data.notMem_belowTopAtoms_iff t).mpr ht)
        (data.sameBondComponent_univ_of_atomOnLine h hxq htq)
    have hx'W : data.incidence.atomBondComponent data.belowTopAtoms x' = W := by
      rw [← hxW]
      exact ((data.incidence.bondComponentMk_eq_iff data.belowTopAtoms _ _).mpr hxx').symm
    exact hW x' hx'W y ((data.notMem_belowTopAtoms_iff y).mp hy) hxy
  refine ⟨q, (data.mem_rootLinesAvoidingTop q).mpr ⟨htop q ?_, hnot⟩, hqW⟩
  exact (data.isInducedEmptyLineAt_iff _ q).mpr
    ⟨(data.layers.mem_linesOccurringAt _ q).mpr hqtop, hnot⟩

/-- **(PL) for an empty end, using clause (1b) below the top only.**  The line
of an empty end is a root line with no atom in `Mℓ`. -/
theorem lineOfEdge_mem_rootLinesAvoidingTop_of_emptyEnd (h : data.WellFormed)
    (hB : ∀ layer : AtomLayer data.layers.bounds, layer.1 < data.layers.bounds.ellHi →
      data.Definition320ClauseBAt h layer)
    (hspan : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (htop : ∀ line : data.incidence.Line,
      data.IsInducedEmptyLineAt data.layers.bounds.top line → data.layers.IsRootLine line)
    {e : data.incidence.Edge} (he : data.incidence.edgeForm e = .emptyEnd) :
    data.incidence.lineOfEdge e ∈ data.rootLinesAvoidingTop := by
  have hempty := data.atomsOnLine_lineOfEdge_eq_empty_of_emptyEnd h he
  have hnone : ∀ atom : data.incidence.Atom,
      ¬ data.incidence.AtomOnLine atom (data.incidence.lineOfEdge e) := by
    intro atom hatom
    have hmem := (data.incidence.mem_atomsOnLine _ atom).mpr hatom
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  obtain ⟨k, hk⟩ :=
    (data.layers.allParticleLinesHaveNonemptyLifespan_iff.mp hspan) (data.incidence.lineOfEdge e)
  obtain ⟨q, hqtop, hq⟩ := data.exists_lineOccursAt_top_of_lineOccursAt h hB
    (fun l => l = data.incidence.lineOfEdge e)
    (fun _ _ l _ hconn hQ => by
      subst hQ
      obtain ⟨atom, _, hatom⟩ := hconn.first_intersects
      exact absurd hatom (hnone atom))
    hk rfl
  rw [hq] at hqtop
  have hnot : ¬ data.incidence.LineIntersectsAtomSet
      (data.layers.atomsAt data.layers.bounds.top) (data.incidence.lineOfEdge e) := by
    rintro ⟨atom, _, hatom⟩
    exact hnone atom hatom
  refine (data.mem_rootLinesAvoidingTop _).mpr ⟨htop _ ?_, hnot⟩
  exact (data.isInducedEmptyLineAt_iff _ _).mpr
    ⟨(data.layers.mem_linesOccurringAt _ _).mpr hqtop, hnot⟩

/-! ## `#full(M<ℓ) + #ee ≤ s − κ` -/

/-- **The (PL) count of p.178.**  With clause (1b) below the top layer, the
all-line lifespan boundary, and the top clause that atom-free lines of `Mℓ`
are root lines, the number of components of `M<ℓ` with no bond to `Mℓ` plus
the number of empty ends is at most the number of root lines with no atom in
`Mℓ`. -/
theorem noBondToTopComponentNumber_add_emptyEndCount_le (h : data.WellFormed)
    (hB : ∀ layer : AtomLayer data.layers.bounds, layer.1 < data.layers.bounds.ellHi →
      data.Definition320ClauseBAt h layer)
    (hspan : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (htop : ∀ line : data.incidence.Line,
      data.IsInducedEmptyLineAt data.layers.bounds.top line → data.layers.IsRootLine line) :
    data.noBondToTopComponentNumber +
        RawIncidence.GoodnessContext.emptyEndCount data.incidence ≤
      data.rootLinesAvoidingTop.card := by
  classical
  let rootOf : {W : data.incidence.BondComponent data.belowTopAtoms //
      data.BelowTopComponentNoBondToTop W} → data.incidence.Line := fun W =>
    Classical.choose (data.exists_mem_rootLinesAvoidingTop_meets h hB htop W.2)
  have hrootOf : ∀ W : {W : data.incidence.BondComponent data.belowTopAtoms //
      data.BelowTopComponentNoBondToTop W},
      rootOf W ∈ data.rootLinesAvoidingTop ∧ data.LineMeetsBelowTopComponent W.1 (rootOf W) :=
    fun W => Classical.choose_spec (data.exists_mem_rootLinesAvoidingTop_meets h hB htop W.2)
  let emptyEdges := data.incidence.edgeFinset.filter fun e =>
    data.incidence.edgeForm e = .emptyEnd
  let f : {W : data.incidence.BondComponent data.belowTopAtoms //
      data.BelowTopComponentNoBondToTop W} ⊕ ↥emptyEdges → ↥data.rootLinesAvoidingTop :=
    fun x => match x with
      | Sum.inl W => ⟨rootOf W, (hrootOf W).1⟩
      | Sum.inr e => ⟨data.incidence.lineOfEdge e.1,
          data.lineOfEdge_mem_rootLinesAvoidingTop_of_emptyEnd h hB hspan htop
            (Finset.mem_filter.mp e.2).2⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hxy' := congrArg Subtype.val hxy
    match x, y, hxy' with
    | Sum.inl W, Sum.inl W', hxy' =>
        have hW := (hrootOf W).2
        have hW' := (hrootOf W').2
        change rootOf W = rootOf W' at hxy'
        rw [hxy'] at hW
        exact congrArg Sum.inl (Subtype.ext (data.lineMeetsBelowTopComponent_unique h hW hW'))
    | Sum.inl W, Sum.inr e, hxy' =>
        exfalso
        obtain ⟨atom, _, hatom⟩ := (hrootOf W).2
        change rootOf W = data.incidence.lineOfEdge e.1 at hxy'
        rw [hxy'] at hatom
        have hmem := (data.incidence.mem_atomsOnLine _ atom.1).mpr hatom
        rw [data.atomsOnLine_lineOfEdge_eq_empty_of_emptyEnd h
          (Finset.mem_filter.mp e.2).2] at hmem
        exact Finset.notMem_empty _ hmem
    | Sum.inr e, Sum.inl W, hxy' =>
        exfalso
        obtain ⟨atom, _, hatom⟩ := (hrootOf W).2
        change data.incidence.lineOfEdge e.1 = rootOf W at hxy'
        rw [← hxy'] at hatom
        have hmem := (data.incidence.mem_atomsOnLine _ atom.1).mpr hatom
        rw [data.atomsOnLine_lineOfEdge_eq_empty_of_emptyEnd h
          (Finset.mem_filter.mp e.2).2] at hmem
        exact Finset.notMem_empty _ hmem
    | Sum.inr e, Sum.inr e', hxy' =>
        change data.incidence.lineOfEdge e.1 = data.incidence.lineOfEdge e'.1 at hxy'
        exact congrArg Sum.inr (Subtype.ext (data.lineOfEdge_injOn_emptyEnds h
          (Finset.mem_filter.mp e.2).2 (Finset.mem_filter.mp e'.2).2 hxy'))
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hcard
  exact hcard

/-- **The form consumed by the (15.5) ledger.**  With `κ` the number of root
lines having an atom in `Mℓ` and `s = |r(M)|`:
`#(components of M<ℓ with no bond to Mℓ) + #ee + κ ≤ s`. -/
theorem noBondToTopComponentNumber_add_emptyEndCount_add_kappa_le (h : data.WellFormed)
    (hB : ∀ layer : AtomLayer data.layers.bounds, layer.1 < data.layers.bounds.ellHi →
      data.Definition320ClauseBAt h layer)
    (hspan : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (htop : ∀ line : data.incidence.Line,
      data.IsInducedEmptyLineAt data.layers.bounds.top line → data.layers.IsRootLine line) :
    data.noBondToTopComponentNumber +
        RawIncidence.GoodnessContext.emptyEndCount data.incidence +
        data.rootLinesMeetingTop.card ≤
      data.layers.rootLineNumber := by
  have hle := data.noBondToTopComponentNumber_add_emptyEndCount_le h hB hspan htop
  have hsum := data.card_rootLinesAvoidingTop_add_card_rootLinesMeetingTop
  omega

/-- The count with the top hypothesis read from the truncation top clause of
Definition 3.20(4). -/
theorem noBondToTopComponentNumber_add_emptyEndCount_add_kappa_le_of_truncationTopClause
    (parameters : Definition320Parameters) (h : data.WellFormed)
    (hB : ∀ layer : AtomLayer data.layers.bounds, layer.1 < data.layers.bounds.ellHi →
      data.Definition320ClauseBAt h layer)
    (hspan : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (htopClause : Definition320TruncationTopClause parameters data h) :
    data.noBondToTopComponentNumber +
        RawIncidence.GoodnessContext.emptyEndCount data.incidence +
        data.rootLinesMeetingTop.card ≤
      data.layers.rootLineNumber :=
  data.noBondToTopComponentNumber_add_emptyEndCount_add_kappa_le h hB hspan htopClause.1.2

/-- **The count on the actual carrier `F^trc.err`.**  Every hypothesis is read
from `ExactIsFTruncationErrorRepresentative`: the top layer is `ℓ`, clause
(1b) holds below it, the lifespan boundary is carried, and the top clause
makes atom-free lines of `Mℓ` root lines. -/
theorem ExactIsFTruncationErrorRepresentative.noBondToTopComponentNumber_add_emptyEndCount_add_kappa_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentative parameters M) :
    M.data.noBondToTopComponentNumber +
        RawIncidence.GoodnessContext.emptyEndCount M.data.incidence +
        M.data.rootLinesMeetingTop.card ≤
      M.data.layers.rootLineNumber := by
  obtain ⟨_, hell, hspan, _, hB, _, _, _, htopClause⟩ := hF
  exact M.data.noBondToTopComponentNumber_add_emptyEndCount_add_kappa_le_of_truncationTopClause
    parameters M.wellFormed (fun layer hlayer => hB layer (hlayer.trans_eq hell)) hspan
    htopClause

end MoleculeData

end Boltzmann.Molecule
