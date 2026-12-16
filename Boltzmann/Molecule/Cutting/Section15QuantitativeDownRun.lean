module

public import Boltzmann.Molecule.Cutting.Section15QuantitativeDownBad
public import Boltzmann.Molecule.Cutting.Prop1218DownFullComponents
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFullBudget
public import Boltzmann.Molecule.Cutting.Prop1218SelectPartStandaloneTally
public import Boltzmann.Molecule.Cutting.Prop1218GoodConnections

/-!
# DOWN on `M<ℓ` after cutting `Mℓ` as free: `#{4} + #ee + κ ≤ s`

Locked source: arXiv:2408.07818v3, proof of Proposition 6.3 assuming
Proposition 15.1, Case 2, printed page 178:

> "Alternatively, we can also perform the following cutting sequence: first
> cut `Mℓ` as free, then cut it using Proposition 15.1, then cut `M<ℓ` using
> DOWN. In this case, note that after cutting `Mℓ` as free, the number of
> empty ends plus full components of `M<ℓ` does not exceed `s − κ` (...). By
> Proposition 12.2, we know that the number of bad molecules produced in
> cutting `M<ℓ` using DOWN, is at most `s − κ`."

Definition 12.1, printed page 127: "We also define the dual algorithm DOWN,
by reversing the notions of parent/child, lowest/highest, top/bottom etc. It
applies to any molecule that has no C-bottom fixed end."

Proposition 12.2, printed page 127: "Let M be any molecule as in Definition
12.1. We may assume M is connected (otherwise consider each component of M).
Then after applying algorithm UP to M (and same for DOWN): (1) ... In
particular, the molecule M is cut into elementary molecules, and
`#{33B} = #{44} = 0`. (2) We have `#{4} ≤ 1`, and `#{4} = 1` if and only if M
is full."

## Representation

This uses the native DOWN of `Down.lean` on the original incidence.  A
configuration `⟨remaining, focus, anchor⟩` carries the port forms
`portForm remaining` of Definition 8.3, so the state left by cutting `Mℓ` as
free out of `M` is its surviving set `M \ Mℓ = M<ℓ`
(`belowTopAtoms_eq_univ_sdiff_atomsAt_top`), and DOWN on `M<ℓ` starts from
the between-phases configuration `⟨M<ℓ, ∅, ∅⟩`.  The cutting of the free
piece `Mℓ` by Proposition 15.1 does not touch this configuration.  The
disconnected input is handled by the existing charge of every `{4}` of one
trace to a distinct original full component, so no per-component
composition is used.

## What is proved

* M1, `noCBottomFixedEndIn_belowTopAtoms`: in a full molecule no C-atom of
  `M<ℓ` carries a bottom fixed end in the state `M<ℓ`.  The ov-segment
  through a bottom port of a C-atom consists of that atom and its strict
  descendants (`eq_or_precedes_of_mem_segmentAtoms_of_bottom_cAtom`), which
  lie in layers `< ℓ` by parent-layer monotonicity; so the segment is intact
  and keeps its original, non-fixed form.  Hence (MONO) holds at
  `⟨M<ℓ, ∅, ∅⟩` (`monoDownProperty_belowTop`), as Definition 12.1 requires.
* M2, `belowTopComponentNoBondToTop_of_degreeIn_eq_four`: a component of
  `M<ℓ` all of whose atoms have degree 4 in the state `M<ℓ` (full after the
  cut) has no bond to `Mℓ`; `natCard_fullBelowTopComponents_le` bounds their
  number by `noBondToTopComponentNumber`.
* M3, `exists_belowTop_downRun_fourCount_le`: a complete counted DOWN
  execution from `⟨M<ℓ, ∅, ∅⟩` exists, and its number `f` of `{4}` cuts is
  at most `noBondToTopComponentNumber`.  With the (PL) count of
  `Section15QuantitativeDownBad`: `f + #ee + κ ≤ s`, on general data and on
  the actual carrier `ExactIsFTruncationErrorRepresentative`.
* `exists_belowTop_downRun_elementaryReplay`: with `NoTwoOvSegments` as an
  explicit hypothesis, the same execution is serialized as a
  `proposition1217Run` from `M<ℓ` to `∅` with `fourCount = f` and no `{44}`
  or `{33B}` piece.

## Nonclaims

This is not (15.5) and not Proposition 6.3.  Fullness of `M` and
`NoTwoOvSegments` are explicit hypotheses, as actual consumers carry them.
The cut of `Mℓ` as free and its Proposition 15.1 cutting are not
constructed, no standalone output molecule is built, and no
`CutMolecule`/`badCount` ledger, subcase count, or good/normal
classification is produced.  The empty ends are counted by `emptyEndCount`
of the whole molecule and are not attached to any output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

/-- **The ov-segment below a C-atom.**  Every atom of the maximal ov-segment
through a bottom port of a C-atom is that atom or one of its strict
descendants: no serial passage continues upward through a C-atom, and below
it every atom is reached by a serial chain of bonds. -/
theorem eq_or_precedes_of_mem_segmentAtoms_of_bottom_cAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {p : M.Port}
    (hC : M.atomKind (M.portAtom p) = .C) (hside : M.portSide p = .bottom)
    {x : M.Atom} (hx : x ∈ M.segmentAtoms (M.portEdge p)) :
    x = M.portAtom p ∨ M.Precedes x (M.portAtom p) := by
  obtain ⟨q, hqx, hseg⟩ := (M.mem_segmentAtoms _ x).mp hx
  have ha : M.EdgeAtAtomOnSide (M.portAtom p) .bottom (M.portEdge p) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hside, rfl⟩
  have hnoUp : ∀ g : M.Edge, ¬ M.OSerialNext (M.portEdge p) g := by
    rintro g ⟨o, hO, hs⟩
    have hoa : o = M.portAtom p := hpath.eq_atom_of_edgeAtAtomOnSide hs.1 ha
    rw [hoa, hC] at hO
    exact AtomKind.noConfusion hO
  rcases M.reflTransGen_oSerialNext_total hpath hseg with hup | hdown
  · rcases Relation.ReflTransGen.cases_head hup with heq | ⟨g, hstep, _⟩
    · cases hqs : M.portSide q with
      | bottom =>
          left
          have hxq : M.EdgeAtAtomOnSide x .bottom (M.portEdge p) :=
            (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hqx, hqs, heq.symm⟩
          exact hpath.eq_atom_of_edgeAtAtomOnSide hxq ha
      | top =>
          right
          have hxq : M.EdgeAtAtomOnSide x .top (M.portEdge p) :=
            (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hqx, hqs, heq.symm⟩
          exact M.precedes_of_chain hpath hxq Relation.ReflTransGen.refl ha
    · exact absurd hstep (hnoUp g)
  · cases hqs : M.portSide q with
    | top =>
        right
        have hxq : M.EdgeAtAtomOnSide x .top (M.portEdge q) :=
          (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hqx, hqs, rfl⟩
        exact M.precedes_of_chain hpath hxq hdown ha
    | bottom =>
        have hxq : M.EdgeAtAtomOnSide x .bottom (M.portEdge q) :=
          (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hqx, hqs, rfl⟩
        rcases Relation.ReflTransGen.cases_head hdown with heq | ⟨g, hstep, hrest⟩
        · left
          rw [heq] at hxq
          exact hpath.eq_atom_of_edgeAtAtomOnSide hxq ha
        · right
          obtain ⟨o, _, hs⟩ := hstep
          have hox : o = x := hpath.eq_atom_of_edgeAtAtomOnSide hs.1 hxq
          rw [hox] at hs
          exact M.precedes_of_chain hpath hs.2.1 hrest ha

end RawIncidence

namespace MoleculeData

variable (data : MoleculeData)

/-- The state left by cutting `Mℓ` as free out of `M` is `M<ℓ`. -/
theorem belowTopAtoms_eq_univ_sdiff_atomsAt_top :
    data.belowTopAtoms = Finset.univ \ data.layers.atomsAt data.layers.bounds.top := by
  ext atom
  rw [Finset.mem_sdiff, ← data.notMem_belowTopAtoms_iff]
  simp

/-! ## M1: DOWN applies to `M<ℓ` -/

/-- **No C-bottom fixed end in `M<ℓ`.**  In a full molecule, in the state
`M<ℓ` no C-atom of `M<ℓ` carries a bottom fixed end: the ov-segment below it
lies in layers `< ℓ`, so it is intact and keeps its original edge form. -/
theorem noCBottomFixedEndIn_belowTopAtoms (h : data.WellFormed) (hfull : data.IsFull) :
    data.incidence.NoCBottomFixedEndIn data.belowTopAtoms data.belowTopAtoms := by
  intro p hp hC hside hfix
  have hlt := (data.mem_belowTopAtoms _).mp hp
  have hint : data.incidence.SegmentIntact data.belowTopAtoms (data.incidence.portEdge p) := by
    intro x hx
    rcases data.incidence.eq_or_precedes_of_mem_segmentAtoms_of_bottom_cAtom
        h.linePathWellFormed hC hside hx with hxa | hprec
    · rw [hxa]
      exact hp
    · exact (data.mem_belowTopAtoms x).mpr
        (lt_of_le_of_lt (h.layerWellFormed.atomLayer_le_of_precedes hprec) hlt)
  rw [data.incidence.portForm_of_intact hint] at hfix
  exact data.incidence.isFull_iff_no_fixedEnd.mp hfull _ hfix

/-- The DOWN configuration right after `Mℓ` is cut as free satisfies the
structural invariant: nothing is chosen yet. -/
theorem downInvariant_belowTop :
    data.incidence.DownInvariant
      (⟨data.belowTopAtoms, ∅, ∅⟩ : RawIncidence.DownState data.incidence) :=
  ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
    fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩

/-- **(MONO) holds at the start of DOWN on `M<ℓ`.** -/
theorem monoDownProperty_belowTop (h : data.WellFormed) (hfull : data.IsFull) :
    data.incidence.MonoDownProperty
      (⟨data.belowTopAtoms, ∅, ∅⟩ : RawIncidence.DownState data.incidence) := by
  constructor
  · intro p hp
    simp at hp
  · simpa only [Finset.empty_sdiff, Finset.sdiff_empty] using
      data.noCBottomFixedEndIn_belowTopAtoms h hfull

/-- The invariant and (MONO) hold at every configuration DOWN reaches from
`⟨M<ℓ, ∅, ∅⟩`. -/
theorem downInvariant_and_mono_of_reaches_belowTop (h : data.WellFormed)
    (hfull : data.IsFull) {st : RawIncidence.DownState data.incidence}
    (hreach : data.incidence.DownReaches ⟨data.belowTopAtoms, ∅, ∅⟩ st) :
    data.incidence.DownInvariant st ∧ data.incidence.MonoDownProperty st :=
  data.incidence.monoDownProperty_downReaches h.linePathWellFormed h.parentAcyclic
    (data.incidence.isRegular_of_isFull hfull) h.atomsHaveTwoTopPorts
    h.atomsHaveTwoBottomPorts hreach data.downInvariant_belowTop
    (data.monoDownProperty_belowTop h hfull)

/-! ## M2: components full after the cut have no bond to `Mℓ` -/

/-- **A component of `M<ℓ` that is full after `Mℓ` is cut has no bond to
`Mℓ`.**  If all atoms of a component have degree 4 in the state `M<ℓ`, every
maximal ov-segment at them is intact in `M<ℓ`; a bond to an atom of `Mℓ` would
put that atom on such a segment. -/
theorem belowTopComponentNoBondToTop_of_degreeIn_eq_four (h : data.WellFormed)
    {W : data.incidence.BondComponent data.belowTopAtoms}
    (hW : ∀ a ∈ data.incidence.componentOfClass data.belowTopAtoms W,
      data.incidence.degreeIn data.belowTopAtoms a = 4) :
    data.BelowTopComponentNoBondToTop W := by
  intro atom hatom other hother hadj
  have hdeg : data.incidence.degreeIn data.belowTopAtoms atom.1 = 4 :=
    hW atom.1 ((data.incidence.mem_componentOfClass _ _ _).mpr ⟨atom.2, hatom⟩)
  obtain ⟨e, he⟩ : ∃ e : data.incidence.Edge, data.incidence.ParentVia e atom.1 other ∨
      data.incidence.ParentVia e other atom.1 := by
    rcases hadj with ⟨e, he⟩ | ⟨e, he⟩
    · exact ⟨e, Or.inl he⟩
    · exact ⟨e, Or.inr he⟩
  obtain ⟨side, hat⟩ : ∃ side : Side, data.incidence.EdgeAtAtomOnSide atom.1 side e := by
    rcases he with he | he
    · exact ⟨.bottom, he.2.1⟩
    · exact ⟨.top, he.2.2⟩
  obtain ⟨r, hratom, _, hredge⟩ := data.incidence.exists_port_of_edgeAtAtomOnSide hat
  have hint := data.incidence.segmentIntact_of_degreeIn_eq_four h.linePathWellFormed
    h.atomsHaveTwoTopPorts h.atomsHaveTwoBottomPorts hdeg hratom
  rw [hredge] at hint
  exact (data.notMem_belowTopAtoms_iff other).mpr hother
    (hint (RawIncidence.p1218_endpoints_mem_segmentAtoms he).2)

/-- The components of `M<ℓ` that are full in the state `M<ℓ` are counted by
`noBondToTopComponentNumber`. -/
theorem natCard_fullBelowTopComponents_le (h : data.WellFormed) :
    Nat.card {c : data.incidence.BondComponent data.belowTopAtoms //
      ∀ a ∈ data.incidence.componentOfClass data.belowTopAtoms c,
        data.incidence.degreeIn data.belowTopAtoms a = 4} ≤
      data.noBondToTopComponentNumber := by
  classical
  have hle := Nat.card_le_card_of_injective
    (fun c : {c : data.incidence.BondComponent data.belowTopAtoms //
        ∀ a ∈ data.incidence.componentOfClass data.belowTopAtoms c,
          data.incidence.degreeIn data.belowTopAtoms a = 4} =>
      (⟨c.1, data.belowTopComponentNoBondToTop_of_degreeIn_eq_four h c.2⟩ :
        {W : data.incidence.BondComponent data.belowTopAtoms //
          data.BelowTopComponentNoBondToTop W}))
    (by
      intro x y hxy
      have hval := congrArg Subtype.val hxy
      exact Subtype.ext hval)
  rw [Nat.card_eq_fintype_card (α := {W : data.incidence.BondComponent data.belowTopAtoms //
    data.BelowTopComponentNoBondToTop W})] at hle
  exact hle

/-! ## M3: a complete DOWN execution on `M<ℓ` -/

/-- **DOWN on `M<ℓ` after `Mℓ` is cut as free.**  A complete counted DOWN
execution starts from `⟨M<ℓ, ∅, ∅⟩` and cuts all of `M<ℓ`; its number `f` of
`{4}` cuts is at most the number of components of `M<ℓ` with no bond to
`Mℓ`. -/
theorem exists_belowTop_downRun_fourCount_le (h : data.WellFormed) (hfull : data.IsFull) :
    ∃ (fin : RawIncidence.DownState data.incidence) (t f p : ℕ),
      data.incidence.DownCountedRun ⟨data.belowTopAtoms, ∅, ∅⟩ fin t f p ∧
        fin.remaining = ∅ ∧ f ≤ data.noBondToTopComponentNumber := by
  have regular := data.incidence.isRegular_of_isFull hfull
  have invariant := data.downInvariant_belowTop
  have mono := data.monoDownProperty_belowTop h hfull
  obtain ⟨fin, t, f, p, run, empty⟩ := data.incidence.downExists_countedRun
    h.linePathWellFormed h.parentAcyclic regular h.atomsHaveTwoTopPorts
    h.atomsHaveTwoBottomPorts _ invariant mono
  have trace := data.incidence.downTrace_of_countedRun h.linePathWellFormed regular run
  have bound := data.incidence.p1218_downTrace_count_le_full_components h.linePathWellFormed
    h.parentAcyclic regular h.atomsHaveTwoTopPorts h.atomsHaveTwoBottomPorts trace invariant mono
  have layerBound := RawIncidence.p1218_global_full_components_in_layer_count_le
    (M := data.incidence) h.linePathWellFormed (Finset.Subset.refl data.belowTopAtoms)
  exact ⟨fin, t, f, p, run, empty,
    (bound.trans layerBound).trans (data.natCard_fullBelowTopComponents_le h)⟩

/-- **`#{4} + #ee + κ ≤ s` for DOWN on `M<ℓ`**, from clause (1b) below the
top, the lifespan boundary and the top clause. -/
theorem exists_belowTop_downRun_fourCount_add_emptyEndCount_add_kappa_le
    (h : data.WellFormed) (hfull : data.IsFull)
    (hB : ∀ layer : AtomLayer data.layers.bounds, layer.1 < data.layers.bounds.ellHi →
      data.Definition320ClauseBAt h layer)
    (hspan : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (htop : ∀ line : data.incidence.Line,
      data.IsInducedEmptyLineAt data.layers.bounds.top line → data.layers.IsRootLine line) :
    ∃ (fin : RawIncidence.DownState data.incidence) (t f p : ℕ),
      data.incidence.DownCountedRun ⟨data.belowTopAtoms, ∅, ∅⟩ fin t f p ∧
        fin.remaining = ∅ ∧
        f + RawIncidence.GoodnessContext.emptyEndCount data.incidence +
            data.rootLinesMeetingTop.card ≤
          data.layers.rootLineNumber := by
  obtain ⟨fin, t, f, p, run, empty, hf⟩ := data.exists_belowTop_downRun_fourCount_le h hfull
  have hcount := data.noBondToTopComponentNumber_add_emptyEndCount_add_kappa_le h hB hspan htop
  exact ⟨fin, t, f, p, run, empty, by omega⟩

/-- **`#{4} + #ee + κ ≤ s` on the actual carrier `F^trc.err`.**  Fullness is
the only hypothesis beyond `ExactIsFTruncationErrorRepresentative`. -/
theorem ExactIsFTruncationErrorRepresentative.exists_belowTop_downRun_fourCount_add_emptyEndCount_add_kappa_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentative parameters M) (hfull : M.data.IsFull) :
    ∃ (fin : RawIncidence.DownState M.data.incidence) (t f p : ℕ),
      M.data.incidence.DownCountedRun ⟨M.data.belowTopAtoms, ∅, ∅⟩ fin t f p ∧
        fin.remaining = ∅ ∧
        f + RawIncidence.GoodnessContext.emptyEndCount M.data.incidence +
            M.data.rootLinesMeetingTop.card ≤
          M.data.layers.rootLineNumber := by
  obtain ⟨fin, t, f, p, run, empty, hf⟩ :=
    M.data.exists_belowTop_downRun_fourCount_le M.wellFormed hfull
  have hcount := hF.noBondToTopComponentNumber_add_emptyEndCount_add_kappa_le
  exact ⟨fin, t, f, p, run, empty, by omega⟩

/-! ## The elementary replay -/

/-- **The same execution as a run of elementary cuttings.**  With
`NoTwoOvSegments` as an explicit hypothesis, the complete DOWN execution on
`M<ℓ` is serialized (empty bookkeeping steps omitted) as a run of cuttings of
`M<ℓ` into elementary molecules: it starts at `M<ℓ`, leaves nothing, its
`#{4}` is the execution's `f`, and no piece is a `{44}` or a `{33B}`. -/
theorem exists_belowTop_downRun_elementaryReplay (h : data.WellFormed) (hfull : data.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments) :
    ∃ (fin : RawIncidence.DownState data.incidence) (t f p : ℕ)
      (R : data.incidence.proposition1217Run),
      data.incidence.DownCountedRun ⟨data.belowTopAtoms, ∅, ∅⟩ fin t f p ∧
        fin.remaining = ∅ ∧ f ≤ data.noBondToTopComponentNumber ∧
        R.start = data.belowTopAtoms ∧ R.remaining = ∅ ∧ R.fourCount = f ∧
        ∀ sa ∈ R.steps, ¬ data.incidence.PieceIsFortyFour sa.1 sa.2 ∧
          ¬ data.incidence.PieceIsThirtyThreeB sa.1 sa.2 := by
  have regular := data.incidence.isRegular_of_isFull hfull
  have invariant := data.downInvariant_belowTop
  have mono := data.monoDownProperty_belowTop h hfull
  obtain ⟨fin, t, f, p, run, empty⟩ := data.incidence.downExists_countedRun
    h.linePathWellFormed h.parentAcyclic regular h.atomsHaveTwoTopPorts
    h.atomsHaveTwoBottomPorts _ invariant mono
  have trace := data.incidence.downTrace_of_countedRun h.linePathWellFormed regular run
  have bound := data.incidence.p1218_downTrace_count_le_full_components h.linePathWellFormed
    h.parentAcyclic regular h.atomsHaveTwoTopPorts h.atomsHaveTwoBottomPorts trace invariant mono
  have layerBound := RawIncidence.p1218_global_full_components_in_layer_count_le
    (M := data.incidence) h.linePathWellFormed (Finset.Subset.refl data.belowTopAtoms)
  obtain ⟨R, start, remaining, count, excluded⟩ := RawIncidence.p1218_downTrace_elementary_run
    (⟨data.belowTopAtoms, ∅, ∅⟩ : RawIncidence.DownState data.incidence)
    (fun st reach => (data.downInvariant_and_mono_of_reaches_belowTop h hfull reach).1)
    (by
      intro st next B reach step nonempty
      obtain ⟨inv, mon⟩ := data.downInvariant_and_mono_of_reaches_belowTop h hfull reach
      exact ⟨data.incidence.d122a_downStep_pieceIsElementary h.linePathWellFormed
          h.parentAcyclic regular h.atomsHaveTwoTopPorts h.atomsHaveTwoBottomPorts noTwo
          step inv mon nonempty,
        data.incidence.d122a_downStep_not_pieceIsFortyFour h.linePathWellFormed
          h.parentAcyclic regular h.atomsHaveTwoTopPorts h.atomsHaveTwoBottomPorts noTwo
          step inv mon nonempty,
        data.incidence.d122a_downStep_not_pieceIsThirtyThreeB h.linePathWellFormed
          h.parentAcyclic regular h.atomsHaveTwoTopPorts h.atomsHaveTwoBottomPorts noTwo
          step inv mon nonempty⟩)
    trace Relation.ReflTransGen.refl
  exact ⟨fin, t, f, p, R, run, empty,
    (bound.trans layerBound).trans (data.natCard_fullBelowTopComponents_le h),
    start, remaining.trans empty, count, excluded⟩

end MoleculeData

end Boltzmann.Molecule
