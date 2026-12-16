module

public import Boltzmann.Estimates.Section15QuantitativeTreeNativeRun
public import Boltzmann.Molecule.Cutting.Section15NativeCounts

/-!
# Section 15 trees: native goodness is legacy goodness

Source: arXiv:2408.07818v3, Definition 9.4 and Remark 9.5 (printed pages
83--84), read on the components produced by Proposition 15.1 (printed page
177) inside the Chapter 15 word (page 178).

Proposition 15.1 classifies the native outputs of its cutting tree
(`Section15NativeOutput.Good`), with the native support of the source `N`.
The Chapter 15 word reads the same component as the legacy state
`base.legacyState S B` of the class molecule `M`, in a legacy goodness
context `ctx` whose restriction is read on `N` by the coordinate copy
`base.reader` (`hsupp : ∀ z ∈ ctx.restriction, base.reader z ∈ support`).
This module proves that every native good case is a good case of
Definition 9.4 for the legacy component:

* the forms, shapes and fixed ends agree (`legacyMatch`, the piece
  correspondence output → legacy state, and `legacy_portForm`);
* `{33A}` and `{33B}`: through the toy clauses of `Definition94Toy`, the
  layer alternative of `{33A}` through a constant layer shift
  (`legacy_isGoodThirtyThreeA`, `legacy_isGoodThirtyThreeB`);
* `{3}` and `{4}`: the time, velocity and position alternatives, the
  earlier components read through `PriorMatch`; the initial-link
  alternatives cannot occur since the native source carries no initial link
  (`legacy_isGoodThree`, `legacy_isGoodFour`);
* `{44}`: the literal fixing of the two free ends is the legacy
  `BecomesThirtyThreeA` (`legacy_isGoodFortyFour`).

Nonclaims: no word, classification of a whole leaf, count or estimate is
assembled here, and nothing about Proposition 15.1 or 6.3 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.RawIncidence.CutComponent

noncomputable section
attribute [local instance] Classical.propDecidable

variable {N : MoleculeData} {M : RawIncidence} {T : Finset M.Atom} {d : ℕ}

/-- The legacy variables read on the native source by copying coordinates. -/
def BaseCorrespondence.reader (base : BaseCorrespondence N M T)
    (z : Definition73AllEdgeRealAssociatedVariables d M) :
    Definition73AllEdgeRealAssociatedVariables d N.incidence :=
  (fun e => z.1 (base.edgeOf e), fun a => z.2 (base.atomOf a))

variable (base : BaseCorrespondence N M T) (hN : N.WellFormed) (hC : N.IsCMolecule)
  {S B : Finset N.incidence.Atom} {O : ToyCutReadOutput N.incidence d}
  (R : NativeRealizes N d S B O)

/-- **The piece correspondence of a native output with its legacy state.** -/
def legacyMatch :
    PieceMatch O.1.incidence M Finset.univ Finset.univ (base.survivors S) (base.image B) :=
  (outputLegacyMatch base hN hC R).congrRight (survivors_output base R) (image_output base R)

theorem legacyMatch_atom (a : O.1.incidence.Atom) :
    (legacyMatch base hN hC R).atom a = base.atomOf (R.atomOf a) := by
  unfold legacyMatch
  rw [PieceMatch.congrRight_atom]
  rfl

theorem legacyMatch_port (q : O.1.incidence.Port) :
    (legacyMatch base hN hC R).port q = base.portOf (R.portOf q) := by
  unfold legacyMatch
  rw [PieceMatch.congrRight_port]
  rfl

theorem legacyMatch_erase {m n : O.1.incidence.Atom} (hmn : m ≠ n) :
    M.PieceIsTwoAt ((base.survivors S).erase ((legacyMatch base hN hC R).atom m))
        {(legacyMatch base hN hC R).atom n} ((legacyMatch base hN hC R).atom n) ↔
      O.1.incidence.PieceIsTwoAt (Finset.univ.erase m) {n} n := by
  rw [legacyMatch_atom, legacyMatch_atom]
  exact (base.pieceIsTwoAt_erase_iff hN hC S _ _).trans (R.pieceIsTwoAt_erase_iff hN hC hmn)

/-- The phase map output ← legacy variables. -/
theorem legacyMatch_phase (support : Set (Definition73AllEdgeRealAssociatedVariables d N.incidence))
    (restriction : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (hsupp : ∀ z ∈ restriction, base.reader z ∈ support) :
    (legacyMatch base hN hC R).PhaseMatch (O.2 '' support) restriction
      (fun z => O.2 (base.reader z)) where
  maps z hz := ⟨base.reader z, hsupp z hz, rfl⟩
  phase z q _ := by
    rw [R.phase_eq, legacyMatch_port, ← base.portEdge_eq]
    rfl
  time z a _ := by
    rw [R.time_eq, legacyMatch_atom]
    rfl

variable (hM : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)

include hN hC hM hacyclic hreg in
/-- The legacy state carries the native forms at corresponding ports. -/
theorem legacy_portForm (q : O.1.incidence.Port) :
    (base.legacyState S B).portForm (base.portOf (R.portOf q)) =
      O.1.incidence.edgeForm (O.1.incidence.portEdge q) := by
  have hq : M.portAtom ((legacyMatch base hN hC R).port q) ∈ base.image B :=
    (legacyMatch base hN hC R).portAtom_mem (Finset.mem_univ _)
  rw [legacyMatch_port] at hq
  unfold BaseCorrespondence.legacyState
  rw [piece_remainderOf_portForm M hM hacyclic hreg _ _ hq, ← legacyMatch_port base hN hC R,
    (legacyMatch base hN hC R).form_eq q (Finset.mem_univ _),
    O.1.incidence.piecePortForm_of_inside (O.1.incidence.segmentIntact_univ _)
      (O.1.incidence.segmentIntact_univ _)]

theorem legacyState_atoms_eq : (base.legacyState S B).atoms = base.image B := rfl

/-- The atoms of the legacy state are the images of the output atoms. -/
theorem mem_legacyState_atoms (a : O.1.incidence.Atom) :
    base.atomOf (R.atomOf a) ∈ (base.legacyState S B).atoms :=
  (base.mem_image_iff B _).mpr (R.atomOf_mem a)

theorem portAtom_legacy (q : O.1.incidence.Port) :
    M.portAtom (base.portOf (R.portOf q)) = base.atomOf (R.atomOf (O.1.incidence.portAtom q)) := by
  rw [← base.portAtom_eq, ← R.portAtom_eq]

include hN hC in
/-- Every port of an atom of the legacy state is the image of an output port. -/
theorem exists_output_port {p : M.Port} (hp : M.portAtom p ∈ (base.legacyState S B).atoms) :
    ∃ q, base.portOf (R.portOf q) = p := by
  obtain ⟨q, hqX, hq⟩ := (legacyMatch base hN hC R).port_surj p hp
  exact ⟨q, by rw [← legacyMatch_port base hN hC R]; exact hq⟩

/-! ## `{33A}` and `{33B}` -/

section ThirtyThree

variable (ctx : GoodnessContext d M) (support : Set (Definition73AllEdgeRealAssociatedVariables d N.incidence))
  (hsupp : ∀ z ∈ ctx.restriction, base.reader z ∈ support)

include hN hC R hM hacyclic hreg hsupp in
/-- **A native good `{33A}` is a good `{33A}` of Definition 9.4(3b).**  The
layer alternative passes through a constant shift of the source layers into
the context layers. -/
theorem legacy_isGoodThirtyThreeA
    (hshift : ∃ c : ℕ, ∀ a, (ctx.layers.atomLayer (base.atomOf a)).1 = (N.layers.atomLayer a).1 + c)
    (good : O.1.incidence.ToyGoodThirtyThreeA O.1.layers d ctx.epsilon (O.2 '' support)
      Finset.univ Finset.univ) :
    ctx.IsGoodThirtyThreeA (base.legacyState S B) := by
  obtain ⟨c, hc⟩ := hshift
  have hlayer : ∀ m ∈ (Finset.univ : Finset O.1.incidence.Atom),
      ∀ n ∈ (Finset.univ : Finset O.1.incidence.Atom),
        O.1.layers.atomLayer m ≠ O.1.layers.atomLayer n →
          ctx.layers.atomLayer ((legacyMatch base hN hC R).atom m) ≠
            ctx.layers.atomLayer ((legacyMatch base hN hC R).atom n) := by
    intro m _ n _ hne heq
    apply hne
    apply Subtype.ext
    rw [R.atomLayer_eq, R.atomLayer_eq]
    have h := congrArg Subtype.val heq
    rw [legacyMatch_atom, legacyMatch_atom, hc, hc] at h
    omega
  have toy := (legacyMatch base hN hC R).toyGoodThirtyThreeA
    (legacyMatch_phase base hN hC R support ctx.restriction hsupp)
    (fun _ _ _ _ hmn => legacyMatch_erase base hN hC R hmn) ctx.epsilon O.1.layers ctx.layers
    hlayer good
  exact toyGoodThirtyThreeA_isGoodThirtyThreeA M hM hacyclic hreg ctx.layers d ctx.epsilon
    ctx.restriction ctx.links toy

include hN hC R hM hacyclic hreg hsupp in
/-- **A native good `{33B}` is a good `{33B}` of Definition 9.4(3c).** -/
theorem legacy_isGoodThirtyThreeB
    (good : O.1.incidence.ToyGoodThirtyThreeB d ctx.epsilon (O.2 '' support)
      Finset.univ Finset.univ) :
    ctx.IsGoodThirtyThreeB (base.legacyState S B) := by
  have toy := (legacyMatch base hN hC R).toyGoodThirtyThreeB
    (legacyMatch_phase base hN hC R support ctx.restriction hsupp)
    (fun _ _ _ _ hmn => legacyMatch_erase base hN hC R hmn) hM hacyclic ctx.epsilon good
  exact toyGoodThirtyThreeB_isGoodThirtyThreeB M hM hacyclic hreg ctx.layers d ctx.epsilon
    ctx.restriction ctx.links toy

end ThirtyThree

/-! ## `{3}` and `{4}` -/

/-- **The earlier native outputs are read by earlier legacy components**: every
free-end-or-bond port of an earlier native output is read, in phase and time,
by a live port of a legacy component listed before. -/
def PriorMatch (prior : List (Section15NativeOutput N d)) (earlier : M.CutMolecule) : Prop :=
  ∀ e ∈ prior, ∀ p : e.1.1.incidence.Port, e.IsFreeOrBond p →
    ∃ Y ∈ earlier, ∃ p' : M.Port, Y.IsLivePort p' ∧
      (∀ z : Definition73AllEdgeRealAssociatedVariables d M,
        (e.1.2 (base.reader z)).1 (e.1.1.incidence.portEdge p) = z.1 (M.portEdge p')) ∧
      (∀ z : Definition73AllEdgeRealAssociatedVariables d M,
        (e.1.2 (base.reader z)).2 (e.1.1.incidence.portAtom p) = z.2 (M.portAtom p'))

section ThreeFour

variable {out : Section15NativeOutput N d} (R' : NativeRealizes N d S B out.1)
  (ctx : GoodnessContext d M) (support : Set (Definition73AllEdgeRealAssociatedVariables d N.incidence))
  (hsupp : ∀ z ∈ ctx.restriction, base.reader z ∈ support)
  (prior : List (Section15NativeOutput N d)) (earlier : M.CutMolecule)
  (hprior : PriorMatch base prior earlier) (hlinks : IsEmpty N.incidence.Link)

/-- The native reader at an output port is the legacy phase of its port. -/
theorem output_phase (z : Definition73AllEdgeRealAssociatedVariables d M)
    (q : out.1.1.incidence.Port) :
    (out.1.2 (base.reader z)).1 (out.1.1.incidence.portEdge q) =
      z.1 (M.portEdge (base.portOf (R'.portOf q))) := by
  rw [R'.phase_eq, ← base.portEdge_eq]
  rfl

theorem output_time (z : Definition73AllEdgeRealAssociatedVariables d M)
    (a : out.1.1.incidence.Atom) :
    (out.1.2 (base.reader z)).2 a = z.2 (base.atomOf (R'.atomOf a)) := by
  rw [R'.time_eq]
  rfl

include hN hC R' hM hacyclic hreg hsupp hprior hlinks in
/-- **The near-end alternatives of (9.46) and (9.50)** pass to the legacy
state; the initial-link alternatives cannot occur. -/
theorem legacy_nearEnd {a : out.1.1.incidence.Atom}
    (h : Section15NativeOutput.NearEndCondition ctx.epsilon support prior out a) :
    (∃ n' e', GoodnessContext.EarlierLivePort earlier n' e' ∧
        ∃ e, (base.legacyState S B).IsFreePort e ∧ M.portAtom e = base.atomOf (R'.atomOf a) ∧
          ctx.PositionsNear (M.portEdge e) (M.portEdge e')) ∨
      ∃ ei ej, (base.legacyState S B).EndPairAt (base.atomOf (R'.atomOf a)) ei ej ∧
        (ctx.VelocitiesNear (M.portEdge ei) (M.portEdge ej) ∨
          ctx.PositionsNear (M.portEdge ei) (M.portEdge ej)) := by
  have hform := fun q => legacy_portForm base hN hC R' hM hacyclic hreg q
  have hmem : ∀ q : out.1.1.incidence.Port,
      M.portAtom (base.portOf (R'.portOf q)) ∈ (base.legacyState S B).atoms := fun q => by
    rw [portAtom_legacy base R']
    exact mem_legacyState_atoms base R' _
  have hkind : M.atomKind (base.atomOf (R'.atomOf a)) = .C := base.kind_C hC _
  have hinj : ∀ p q : out.1.1.incidence.Port,
      base.portOf (R'.portOf p) = base.portOf (R'.portOf q) → p = q :=
    fun p q h => R'.portOf_injective (base.portOf_injective h)
  -- two ends at the atom give an end pair
  have hpair : ∀ p q : out.1.1.incidence.Port, out.1.1.incidence.portAtom p = a →
      out.1.1.incidence.portAtom q = a →
      out.1.1.incidence.portEdge p ≠ out.1.1.incidence.portEdge q → out.IsEnd p → out.IsEnd q →
      (base.legacyState S B).EndPairAt (base.atomOf (R'.atomOf a))
        (base.portOf (R'.portOf p)) (base.portOf (R'.portOf q)) := by
    intro p q hpa hqa hpq hp hq
    obtain ⟨sp, hsp⟩ := hp
    obtain ⟨sq, hsq⟩ := hq
    refine ⟨by rw [portAtom_legacy base R', hpa], by rw [portAtom_legacy base R', hqa],
      fun h => hpq (by rw [hinj p q h]), ⟨hmem p, sp, by rw [hform]; exact hsp⟩,
      ⟨hmem q, sq, by rw [hform]; exact hsq⟩, fun hO => ?_⟩
    rw [hkind] at hO
    exact absurd hO (by decide)
  rcases h with ⟨p, q, hpa, hqa, hpq, hp, hq, hvel⟩ | ⟨e, he, p, q, hpa, hpfree, hqlive, hpos⟩ |
      ⟨p, q, hpa, hqa, hpq, hp, hq, hpos⟩ | ⟨_, _, _, _, _, _, _, ⟨_, _, link, _⟩⟩ |
      ⟨_, _, _, _, _, _, _, ⟨_, _, link, _⟩⟩
  · refine Or.inr ⟨_, _, hpair p q hpa hqa hpq hp hq, Or.inl fun z hz => ?_⟩
    have h := hvel (base.reader z) (hsupp z hz)
    rwa [output_phase base R' z p, output_phase base R' z q] at h
  · obtain ⟨Y, hY, p', hlive, hphase, _⟩ := hprior e he q hqlive
    refine Or.inl ⟨M.portAtom p', p', ⟨Y, hY, hlive.1, rfl, hlive⟩, base.portOf (R'.portOf p),
      ⟨hmem p, by rw [hform]; exact hpfree⟩, by rw [portAtom_legacy base R', hpa],
      fun z hz => ?_⟩
    have h := hpos (base.reader z) (hsupp z hz)
    rwa [output_phase base R' z p, hphase z] at h
  · refine Or.inr ⟨_, _, hpair p q hpa hqa hpq hp hq, Or.inr fun z hz => ?_⟩
    have h := hpos (base.reader z) (hsupp z hz)
    rwa [output_phase base R' z p, output_phase base R' z q] at h
  · exact (hlinks.false link).elim
  · exact (hlinks.false link).elim

include hN hC R' hM hacyclic hreg hsupp hprior hlinks in
/-- **A native good `{3}` is a good `{3}` of Definition 9.4(3a).** -/
theorem legacy_isGoodThree
    (good : Section15NativeOutput.GoodThree ctx.epsilon support prior out) :
    ctx.IsGoodThree earlier (base.legacyState S B) := by
  obtain ⟨shape, a, huniv, ⟨p, hpa, hpfixed⟩, hcond⟩ := good
  have hatoms : (base.legacyState S B).atoms = {base.atomOf (R'.atomOf a)} := by
    rw [legacyState_atoms_eq, (legacyMatch base hN hC R').image_singleton huniv,
      legacyMatch_atom]
  have hkind : M.atomKind (base.atomOf (R'.atomOf a)) = .C := base.kind_C hC _
  refine ⟨(legacyState_isThree_iff base hN hC R' hM hacyclic hreg).mpr shape,
    base.atomOf (R'.atomOf a), hatoms, base.portOf (R'.portOf p),
    ⟨by rw [portAtom_legacy base R', hpa, hatoms]; exact Finset.mem_singleton_self _,
      by rw [legacy_portForm base hN hC R' hM hacyclic hreg]; exact hpfixed⟩,
    by rw [portAtom_legacy base R', hpa], ?_⟩
  rcases hcond with ⟨e, he, b, q, hqb, hqlive, htime⟩ | hnear
  · obtain ⟨Y, hY, p', hlive, _, htime'⟩ := hprior e he q hqlive
    refine Or.inl ⟨M.portAtom p', p', ⟨Y, hY, hlive.1, rfl, hlive⟩, Or.inl fun z hz => ?_⟩
    have h := htime (base.reader z) (hsupp z hz)
    rw [output_time base R' z a, ← hqb, htime' z] at h
    exact h
  · rcases legacy_nearEnd base hN hC hM hacyclic hreg R' ctx support hsupp prior earlier hprior
      hlinks hnear with ⟨n', e', hlive, e, hfree, hea, hpos⟩ | ⟨ei, ej, hpairEnd, hvp⟩
    · refine Or.inl ⟨n', e', hlive, Or.inr ⟨e, hfree, hea, fun hO => ?_, Or.inl hpos⟩⟩
      rw [hkind] at hO
      exact absurd hO (by decide)
    · refine Or.inr ⟨ei, ej, hpairEnd, ?_⟩
      rcases hvp with hv | hp
      · exact Or.inl hv
      · exact Or.inr (Or.inl hp)

include hN hC R' hM hacyclic hreg hsupp hprior hlinks in
/-- **A native good `{4}` is a good `{4}` of Definition 9.4(3e).** -/
theorem legacy_isGoodFour
    (good : Section15NativeOutput.GoodFour ctx.epsilon support prior out) :
    ctx.IsGoodFour earlier (base.legacyState S B) := by
  obtain ⟨shape, a, huniv, hnear⟩ := good
  have hatoms : (base.legacyState S B).atoms = {base.atomOf (R'.atomOf a)} := by
    rw [legacyState_atoms_eq, (legacyMatch base hN hC R').image_singleton huniv,
      legacyMatch_atom]
  refine ⟨(legacyState_isFour_iff base hN hC R' hM hacyclic hreg).mpr shape,
    base.atomOf (R'.atomOf a), hatoms, ?_⟩
  rcases legacy_nearEnd base hN hC hM hacyclic hreg R' ctx support hsupp prior earlier hprior
      hlinks hnear with ⟨n', e', hlive, e, hfree, hea, hpos⟩ | ⟨ei, ej, hpairEnd, hvp⟩
  · exact Or.inl ⟨n', e', hlive, e, hfree, hea, Or.inl hpos⟩
  · refine Or.inr ⟨ei, ej, hpairEnd, ?_⟩
    rcases hvp with hv | hp
    · exact Or.inl hv
    · exact Or.inr (Or.inl hp)

end ThreeFour

/-! ## `{44}` -/

section FortyFour

variable {out : Section15NativeOutput N d} (R' : NativeRealizes N d S B out.1)

theorem portSide_legacy (q : out.1.1.incidence.Port) :
    M.portSide (base.portOf (R'.portOf q)) = out.1.1.incidence.portSide q := by
  rw [← base.portSide_eq, ← R'.portSide_eq]

include hN hC in
/-- The ports of an output atom correspond to the ports of its legacy atom. -/
theorem image_portsAt (k : out.1.1.incidence.Atom) (P : out.1.1.incidence.Port → Prop)
    (P' : M.Port → Prop) [DecidablePred P] [DecidablePred P']
    (hP : ∀ r, out.1.1.incidence.portAtom r = k → (P' (base.portOf (R'.portOf r)) ↔ P r)) :
    ((out.1.1.incidence.portsAtAtom k).filter P).image (fun r => base.portOf (R'.portOf r)) =
      (M.portsAtAtom (base.atomOf (R'.atomOf k))).filter P' := by
  ext p'
  simp only [Finset.mem_image, Finset.mem_filter, mem_portsAtAtom]
  constructor
  · rintro ⟨r, ⟨hrk, hPr⟩, rfl⟩
    exact ⟨by rw [portAtom_legacy base R', hrk], (hP r hrk).mpr hPr⟩
  · rintro ⟨hp'k, hP'⟩
    have hmem : M.portAtom p' ∈ (base.legacyState S B).atoms := by
      rw [hp'k]
      exact mem_legacyState_atoms base R' k
    obtain ⟨r, rfl⟩ := exists_output_port base hN hC R' hmem
    have hrk : out.1.1.incidence.portAtom r = k := by
      apply R'.atomOf_injective
      apply base.atomOf_injective
      rw [← portAtom_legacy base R']
      exact hp'k
    exact ⟨r, ⟨hrk, (hP r hrk).mp hP'⟩, rfl⟩

include hN hC in
theorem card_filter_portsAt (k : out.1.1.incidence.Atom) (P : out.1.1.incidence.Port → Prop)
    (P' : M.Port → Prop) [DecidablePred P] [DecidablePred P']
    (hP : ∀ r, out.1.1.incidence.portAtom r = k → (P' (base.portOf (R'.portOf r)) ↔ P r)) :
    ((M.portsAtAtom (base.atomOf (R'.atomOf k))).filter P').card =
      ((out.1.1.incidence.portsAtAtom k).filter P).card := by
  rw [← image_portsAt base hN hC R' k P P' hP, Finset.card_image_of_injective _
    (fun r s h => R'.portOf_injective (base.portOf_injective h))]

include hN hC in
theorem forall_portsAt_iff (k : out.1.1.incidence.Atom) (P : out.1.1.incidence.Port → Prop)
    (P' : M.Port → Prop) (Q : Side → Prop)
    (hP : ∀ r, out.1.1.incidence.portAtom r = k → (P' (base.portOf (R'.portOf r)) ↔ P r)) :
    (∀ p' ∈ M.portsAtAtom (base.atomOf (R'.atomOf k)), P' p' → Q (M.portSide p')) ↔
      ∀ r ∈ out.1.1.incidence.portsAtAtom k, P r → Q (out.1.1.incidence.portSide r) := by
  constructor
  · intro hall r hr hPr
    have hrk := (mem_portsAtAtom _ _ _).mp hr
    have h := hall (base.portOf (R'.portOf r))
      (by rw [mem_portsAtAtom, portAtom_legacy base R', hrk]) ((hP r hrk).mpr hPr)
    rwa [portSide_legacy base R'] at h
  · intro hall p' hp' hP'
    have hmem : (p' ∈ (M.portsAtAtom (base.atomOf (R'.atomOf k))).filter P') :=
      Finset.mem_filter.mpr ⟨hp', hP'⟩
    rw [← image_portsAt base hN hC R' k P P' hP] at hmem
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨hrk, hPr⟩ := Finset.mem_filter.mp hr
    rw [portSide_legacy base R']
    exact hall r hrk hPr

/-- **The fixed ends of the fixed two-atom piece.**  In a two-atom C-molecule
`{m, k}`, after the free ends at `f` (at `k`) and `g` (at `m`) are turned into
fixed ends, a port of `k` carries a fixed end in the state `(univ.erase m, {k})`
exactly when it is `f`, an original fixed end, or a bond (to `m`). -/
theorem fixFreeEnds_piecePortForm_fixed_iff (I : RawIncidence) (hIpath : I.LinePathWellFormed)
    (hIacyc : I.ParentAcyclic) (hIC : I.IsCMolecule) {k m : I.Atom} (hkm : k ≠ m)
    (hatoms : ∀ a : I.Atom, a = m ∨ a = k) {f g : I.Port} (hf : I.portAtom f = k)
    (hg : I.portAtom g = m) (hffree : I.edgeForm (I.portEdge f) = .nonemptyEnd .free)
    (r : I.Port) (hrk : I.portAtom r = k) :
    (I.section15FixFreeEnds {I.portEdge f, I.portEdge g}).piecePortForm
        (Finset.univ.erase m) {k} r = .nonemptyEnd .fixed ↔
      r = f ∨ I.edgeForm (I.portEdge r) = .nonemptyEnd .fixed ∨ I.edgeForm (I.portEdge r) = .bond := by
  have hports : ∀ {p q r : (I.section15FixFreeEnds {I.portEdge f, I.portEdge g}).Port},
      (I.section15FixFreeEnds {I.portEdge f, I.portEdge g}).portEdge q =
          (I.section15FixFreeEnds {I.portEdge f, I.portEdge g}).portEdge p →
        (I.section15FixFreeEnds {I.portEdge f, I.portEdge g}).portEdge r =
          (I.section15FixFreeEnds {I.portEdge f, I.portEdge g}).portEdge p →
        q = p ∨ r = p ∨ q = r :=
    fun hq hr => ports_of_edge_eq hIpath hq hr
  have hrk' : (I.section15FixFreeEnds {I.portEdge f, I.portEdge g}).portAtom r ∈
      ({k} : Finset (I.section15FixFreeEnds {I.portEdge f, I.portEdge g}).Atom) :=
    Finset.mem_singleton.mpr hrk
  -- the bonds at `k` are the edges with a port at `m`
  have hbond : I.edgeForm (I.portEdge r) = .bond ↔
      ∃ r' : I.Port, I.portEdge r' = I.portEdge r ∧ I.portAtom r' = m := by
    constructor
    · intro hform
      obtain ⟨q, hq, hqs⟩ := I.exists_other_port_of_bond hIpath hform
      have hne := I.portAtom_ne_of_bond_ports hIacyc hform hq hqs
      refine ⟨q, hq, ?_⟩
      rcases hatoms (I.portAtom q) with h | h
      · exact h
      · exact absurd (h.trans hrk.symm) hne
    · rintro ⟨r', hr', hr'm⟩
      have hne : r' ≠ r := fun h => hkm (hrk.symm.trans (h ▸ hr'm))
      cases hform : I.edgeForm (I.portEdge r) with
      | bond => rfl
      | nonemptyEnd status =>
          exact absurd (I.nonemptyEnd_unique_port hIpath hform hr' rfl) hne
      | emptyEnd => exact absurd hform (I.edgeForm_portEdge_ne_emptyEnd hIpath r)
  rw [cMolecule_piecePortForm_of_ports (M := I.section15FixFreeEnds {I.portEdge f, I.portEdge g})
    hIC hports (Finset.univ.erase m) {k} hrk']
  split_ifs with h1 h2
  · -- a port of the edge lies at `m`: a bond
    obtain ⟨r', hr', hr'm⟩ := h1
    have hr'm' : I.portAtom r' = m := by
      by_contra hne
      exact hr'm (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    exact ⟨fun _ => Or.inr (Or.inr (hbond.mpr ⟨r', hr', hr'm'⟩)), fun _ => rfl⟩
  · -- every port of the edge is at `k`
    have hnone : ¬ ∃ r' : I.Port, I.portEdge r' = I.portEdge r ∧ I.portAtom r' = m := by
      rintro ⟨r', hr', hr'm⟩
      have h := Finset.mem_singleton.mp (h2 r' hr')
      exact hkm (h.symm.trans hr'm)
    have hnb : I.edgeForm (I.portEdge r) ≠ .bond := fun h => hnone (hbond.mp h)
    change (if I.portEdge r ∈ ({I.portEdge f, I.portEdge g} : Finset I.Edge) ∧
        I.edgeForm (I.portEdge r) = .nonemptyEnd .free then EdgeForm.nonemptyEnd .fixed
      else I.edgeForm (I.portEdge r)) = .nonemptyEnd .fixed ↔ _
    by_cases hsel : I.portEdge r ∈ ({I.portEdge f, I.portEdge g} : Finset I.Edge) ∧
        I.edgeForm (I.portEdge r) = .nonemptyEnd .free
    · rw [ite_eq_left hsel]
      refine ⟨fun _ => Or.inl ?_, fun _ => rfl⟩
      obtain ⟨hmemE, hfree⟩ := hsel
      rcases Finset.mem_insert.mp hmemE with he | he
      · exact I.nonemptyEnd_unique_port hIpath hfree rfl he.symm
      · rw [Finset.mem_singleton] at he
        have hrg : r = g := I.nonemptyEnd_unique_port hIpath hfree rfl he.symm
        exact absurd (hrk.symm.trans (hrg ▸ hg)) hkm
    · rw [ite_eq_right hsel]
      constructor
      · exact fun h => Or.inr (Or.inl h)
      · rintro (rfl | h | h)
        · exact absurd ⟨Finset.mem_insert_self _ _, hffree⟩ hsel
        · exact h
        · exact absurd h hnb
  · -- impossible: some port of the edge is outside `{k}` but none is at `m`
    exfalso
    apply h2
    intro r' hr'
    apply Finset.mem_singleton.mpr
    rcases hatoms (I.portAtom r') with h | h
    · exact absurd ⟨r', hr', fun hmem => (Finset.mem_erase.mp hmem).1 h⟩ h1
    · exact h

include hN hC hM hacyclic hreg in
/-- **Fixing the free ends and cutting the partner atom off is the legacy
`IsTwoAfterFixing`.**  In a two-atom output `{m, k}`, after the free ends at
`f` (at `k`) and `g` (at `m`) are turned into fixed ends, `k` is a `{2}` in the
state `(univ.erase m, {k})` exactly when, in the legacy state, `k` is a `{2}`
after fixing `f` and cutting the other atom as free. -/
theorem isTwoAfterFixing_of_fixed {k m : out.1.1.incidence.Atom} (hkm : k ≠ m)
    (huniv : (Finset.univ : Finset out.1.1.incidence.Atom) = {m, k})
    {f g : out.1.1.incidence.Port} (hf : out.1.1.incidence.portAtom f = k)
    (hg : out.1.1.incidence.portAtom g = m)
    (hffree : out.1.1.incidence.edgeForm (out.1.1.incidence.portEdge f) = .nonemptyEnd .free)
    (htwo : (out.1.1.incidence.section15FixFreeEnds
      {out.1.1.incidence.portEdge f, out.1.1.incidence.portEdge g}).PieceIsTwoAt
        (Finset.univ.erase m) {k} k) :
    (base.legacyState S B).IsTwoAfterFixing (base.atomOf (R'.atomOf k))
      (base.portOf (R'.portOf f)) := by
  have hIpath : out.1.1.incidence.LinePathWellFormed := R'.wellFormed.linePathWellFormed
  have hIacyc : out.1.1.incidence.ParentAcyclic := R'.wellFormed.parentAcyclic
  have hIC : out.1.1.incidence.IsCMolecule := R'.isCMolecule hC
  have hatoms : ∀ a : out.1.1.incidence.Atom, a = m ∨ a = k := by
    intro a
    have ha : a ∈ (Finset.univ : Finset out.1.1.incidence.Atom) := Finset.mem_univ a
    rw [huniv] at ha
    simpa only [Finset.mem_insert, Finset.mem_singleton] using ha
  have hkindk : M.atomKind (base.atomOf (R'.atomOf k)) = .C := base.kind_C hC _
  -- the fixed ports of `k` after fixing, read on the output itself
  let FixedAtK : out.1.1.incidence.Port → Prop := fun r =>
    r = f ∨ out.1.1.incidence.edgeForm (out.1.1.incidence.portEdge r) = .nonemptyEnd .fixed ∨
      out.1.1.incidence.edgeForm (out.1.1.incidence.portEdge r) = .bond
  have hA := fun r hrk => fixFreeEnds_piecePortForm_fixed_iff out.1.1.incidence hIpath hIacyc hIC
    hkm hatoms hf hg hffree r hrk
  have hF : ∀ r : out.1.1.incidence.Port, out.1.1.incidence.portAtom r = k →
      ((base.legacyState S B).FixedAfterFixing (base.atomOf (R'.atomOf k))
          (base.portOf (R'.portOf f)) (base.portOf (R'.portOf r)) ↔ FixedAtK r) := by
    intro r hrk
    -- the fixed ports of the two-atom piece `(univ.erase m, {k})`, before any
    -- fixing: an original fixed end, or a bond (to `m`)
    have hOrig : out.1.1.incidence.piecePortForm (Finset.univ.erase m) {k} r =
        .nonemptyEnd .fixed ↔
          out.1.1.incidence.edgeForm (out.1.1.incidence.portEdge r) = .nonemptyEnd .fixed ∨
            out.1.1.incidence.edgeForm (out.1.1.incidence.portEdge r) = .bond := by
      have hports : ∀ {p q r : out.1.1.incidence.Port},
          out.1.1.incidence.portEdge q = out.1.1.incidence.portEdge p →
            out.1.1.incidence.portEdge r = out.1.1.incidence.portEdge p →
              q = p ∨ r = p ∨ q = r :=
        fun hq hr => ports_of_edge_eq hIpath hq hr
      have hrk' : out.1.1.incidence.portAtom r ∈
          ({k} : Finset out.1.1.incidence.Atom) := Finset.mem_singleton.mpr hrk
      have hbond : out.1.1.incidence.edgeForm (out.1.1.incidence.portEdge r) = .bond ↔
          ∃ r' : out.1.1.incidence.Port, out.1.1.incidence.portEdge r' =
            out.1.1.incidence.portEdge r ∧ out.1.1.incidence.portAtom r' = m := by
        constructor
        · intro hform
          obtain ⟨q, hq, hqs⟩ := out.1.1.incidence.exists_other_port_of_bond hIpath hform
          have hne := out.1.1.incidence.portAtom_ne_of_bond_ports hIacyc hform hq hqs
          refine ⟨q, hq, ?_⟩
          rcases hatoms (out.1.1.incidence.portAtom q) with h | h
          · exact h
          · exact absurd (h.trans hrk.symm) hne
        · rintro ⟨r', hr', hr'm⟩
          have hne : r' ≠ r := fun h => hkm (hrk.symm.trans (h ▸ hr'm))
          cases hform : out.1.1.incidence.edgeForm (out.1.1.incidence.portEdge r) with
          | bond => rfl
          | nonemptyEnd status =>
              exact absurd (out.1.1.incidence.nonemptyEnd_unique_port hIpath hform hr' rfl) hne
          | emptyEnd =>
              exact absurd hform (out.1.1.incidence.edgeForm_portEdge_ne_emptyEnd hIpath r)
      rw [cMolecule_piecePortForm_of_ports (M := out.1.1.incidence) hIC hports
        (Finset.univ.erase m) {k} hrk']
      split_ifs with h1 h2
      · obtain ⟨r', hr', hr'm⟩ := h1
        have hr'm' : out.1.1.incidence.portAtom r' = m := by
          by_contra hne
          exact hr'm (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        exact ⟨fun _ => Or.inr (hbond.mpr ⟨r', hr', hr'm'⟩), fun _ => rfl⟩
      · constructor
        · exact fun h => Or.inl h
        · rintro (h | h)
          · exact h
          · have hnone : ¬ ∃ r' : out.1.1.incidence.Port, out.1.1.incidence.portEdge r' =
                out.1.1.incidence.portEdge r ∧ out.1.1.incidence.portAtom r' = m := by
              rintro ⟨r', hr', hr'm⟩
              exact hkm ((Finset.mem_singleton.mp (h2 r' hr')).symm.trans hr'm)
            exact absurd (hbond.mp h) hnone
      · exfalso
        apply h2
        intro r' hr'
        apply Finset.mem_singleton.mpr
        rcases hatoms (out.1.1.incidence.portAtom r') with h | h
        · exact absurd ⟨r', hr', fun hmem => (Finset.mem_erase.mp hmem).1 h⟩ h1
        · exact h
    -- the after-fixing remainder of the two-atom legacy state reads the fixed
    -- side of the erased piece `(univ.erase m, {k})` at the surviving atom
    have hRem : ((base.legacyState S B).remainder ((base.legacyState S B).atoms.erase
          (base.atomOf (R'.atomOf k)))).portForm (base.portOf (R'.portOf r)) =
        out.1.1.incidence.piecePortForm (Finset.univ.erase m) {k} r := by
      have hmk : R'.atomOf m ≠ R'.atomOf k := fun h => hkm (R'.atomOf_injective h).symm
      have hmk' : base.atomOf (R'.atomOf m) ≠ base.atomOf (R'.atomOf k) :=
        fun h => hmk (base.atomOf_injective h)
      have hBuniv : Finset.univ.image R'.atomOf = B := by
        ext x
        rw [Finset.mem_image]
        constructor
        · rintro ⟨a, -, rfl⟩
          exact R'.atomOf_mem a
        · intro hx
          obtain ⟨a, rfl⟩ := R'.atomOf_surjOn x hx
          exact ⟨a, Finset.mem_univ a, rfl⟩
      have hB : B = {R'.atomOf m, R'.atomOf k} := by
        have himg : Finset.univ.image R'.atomOf = {R'.atomOf m, R'.atomOf k} := by
          rw [huniv, Finset.image_insert, Finset.image_singleton]
        exact hBuniv.symm.trans himg
      have him : base.image B = {base.atomOf (R'.atomOf m), base.atomOf (R'.atomOf k)} := by
        have h := congrArg base.image hB
        unfold BaseCorrespondence.image at h
        rw [Finset.image_insert, Finset.image_singleton] at h
        exact h
      have hsub : ({k} : Finset out.1.1.incidence.Atom) ⊆ Finset.univ.erase m :=
        Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hkm, Finset.mem_univ _⟩)
      have hS : base.survivors (S.erase (R'.atomOf m)) =
          (base.survivors S).erase (base.atomOf (R'.atomOf m)) := by
        unfold BaseCorrespondence.survivors BaseCorrespondence.image
        rw [Finset.image_erase base.atomOf_injective]
        ext x
        simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_erase]
        constructor
        · rintro (hx | ⟨hxm, hxS⟩)
          · exact ⟨fun h => hx (h ▸ base.atomOf_mem (R'.atomOf m)), Or.inl hx⟩
          · exact ⟨hxm, Or.inr hxS⟩
        · rintro ⟨hxm, hx | hxS⟩
          · exact Or.inl hx
          · exact Or.inr ⟨hxm, hxS⟩
      have himk : base.image {R'.atomOf k} = {base.atomOf (R'.atomOf k)} := by
        unfold BaseCorrespondence.image
        rw [Finset.image_singleton]
      have hNM : M.piecePortForm (base.survivors (S.erase (R'.atomOf m)))
          (base.image {R'.atomOf k}) (base.portOf (R'.portOf r)) =
          N.incidence.piecePortForm (S.erase (R'.atomOf m)) {R'.atomOf k} (R'.portOf r) :=
        (base.pieceMatch hN hC (S.erase (R'.atomOf m)) {R'.atomOf k}).form_eq (R'.portOf r)
          (by rw [Finset.mem_singleton, ← R'.portAtom_eq r, hrk])
      have hSrc : (S \ B) ∪ R'.decodeSet (Finset.univ.erase m) = S.erase (R'.atomOf m) := by
        rw [R'.decodeSet_erase, R'.decodeSet_univ]
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro (⟨hxS, hxB⟩ | ⟨hxm, hxB⟩)
          · exact ⟨fun h => hxB (h ▸ R'.atomOf_mem m), hxS⟩
          · exact ⟨hxm, R'.subset hxB⟩
        · rintro ⟨hxm, hxS⟩
          by_cases hxB : x ∈ B
          · exact Or.inr ⟨hxm, hxB⟩
          · exact Or.inl ⟨hxS, hxB⟩
      have hON : N.incidence.piecePortForm (S.erase (R'.atomOf m)) {R'.atomOf k}
          (R'.portOf r) =
          out.1.1.incidence.piecePortForm (Finset.univ.erase m) {k} r := by
        have h : N.incidence.piecePortForm ((S \ B) ∪ R'.decodeSet (Finset.univ.erase m))
            (R'.decodeSet {k}) (R'.portOf r) =
            out.1.1.incidence.piecePortForm (Finset.univ.erase m) {k} r :=
          (R'.pieceMatch hN hC (Finset.univ.erase m) {k} hsub).form_eq r
            (Finset.mem_singleton.mpr hrk)
        rw [hSrc, R'.decodeSet_singleton] at h
        exact h
      have hA : (base.image B).erase (base.atomOf (R'.atomOf k)) =
          {base.atomOf (R'.atomOf m)} := by
        rw [him]
        ext x
        simp only [Finset.mem_erase, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro ⟨hxk, hx | hx⟩
          · exact hx
          · exact False.elim (hxk hx)
        · intro hx
          exact ⟨fun h => hmk' (hx.symm.trans h), Or.inl hx⟩
      have hpair : ({base.atomOf (R'.atomOf m), base.atomOf (R'.atomOf k)} :
            Finset M.Atom).erase (base.atomOf (R'.atomOf m)) =
          {base.atomOf (R'.atomOf k)} := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxm, hx | hx⟩
          · exact absurd hx hxm
          · exact hx
        · intro hx
          exact ⟨fun h => hmk' (h.symm.trans hx), Or.inr hx⟩
      have hrem : (base.legacyState S B).remainder ((base.legacyState S B).atoms.erase
            (base.atomOf (R'.atomOf k))) =
          (remainderOf M ((base.survivors S).erase (base.atomOf (R'.atomOf m)))).piece
            {base.atomOf (R'.atomOf k)} := by
        rw [legacyState_atoms_eq base, hA]
        unfold BaseCorrespondence.legacyState
        rw [BaseCorrespondence.piece_remainderOf_remainder, him,
          Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase, hpair]
      rw [hrem]
      rw [piece_remainderOf_portForm M hM hacyclic hreg _ _ (by
        rw [Finset.mem_singleton, portAtom_legacy base R' r, hrk])]
      rw [← hS, ← himk, hNM, hON]
    unfold CutComponent.FixedAfterFixing
    have hinj : base.portOf (R'.portOf r) = base.portOf (R'.portOf f) ↔ r = f :=
      ⟨fun h => R'.portOf_injective (base.portOf_injective h), fun h => h ▸ rfl⟩
    rw [hinj, hRem, hOrig]
  have hkC : (out.1.1.incidence.section15FixFreeEnds
      {out.1.1.incidence.portEdge f, out.1.1.incidence.portEdge g}).atomKind k = .C := hIC k
  obtain ⟨hdeg, hside⟩ := (pieceIsTwoAt_iff_of_C hkC).mp htwo
  refine ⟨?_, fun _ => ?_, fun hO => ?_⟩
  · rw [card_filter_portsAt base hN hC R' k (fun r => ¬ FixedAtK r) _
      (fun r hrk => (hF r hrk).not)]
    rw [← hdeg]
    unfold pieceDegree
    apply Finset.card_bij (fun r _ => r)
    · intro r hr
      obtain ⟨hrk, hnot⟩ := Finset.mem_filter.mp hr
      rw [mem_portsAtAtom] at hrk
      exact (mem_nonFixedPiecePortsIn _ _ _ _ _).mpr ⟨hrk, fun h => hnot ((hA r hrk).mp h)⟩
    · intro a _ b _ h
      exact h
    · intro b hb
      obtain ⟨hbk, hbnot⟩ := (mem_nonFixedPiecePortsIn _ _ _ _ _).mp hb
      exact ⟨b, Finset.mem_filter.mpr ⟨(mem_portsAtAtom _ _ _).mpr hbk,
        fun h => hbnot ((hA b hbk).mpr h)⟩, rfl⟩
  · have hconv : ∀ s : Side,
        (∀ p ∈ (out.1.1.incidence.section15FixFreeEnds
            {out.1.1.incidence.portEdge f, out.1.1.incidence.portEdge g}).fixedPiecePortsAt
              (Finset.univ.erase m) {k} k,
            (out.1.1.incidence.section15FixFreeEnds
              {out.1.1.incidence.portEdge f, out.1.1.incidence.portEdge g}).portSide p = s) →
          ∀ r ∈ out.1.1.incidence.portsAtAtom k, FixedAtK r →
            out.1.1.incidence.portSide r = s := by
      intro s hall r hr hfix
      have hrk := (mem_portsAtAtom _ _ _).mp hr
      exact hall r ((mem_fixedPiecePortsAt _ _ _ _ _).mpr ⟨hrk, (hA r hrk).mpr hfix⟩)
    rcases hside with htop | hbottom
    · left
      exact (forall_portsAt_iff base hN hC R' k FixedAtK _ (fun s => s = .top) hF).mpr
        (hconv .top htop)
    · right
      exact (forall_portsAt_iff base hN hC R' k FixedAtK _ (fun s => s = .bottom) hF).mpr
        (hconv .bottom hbottom)
  · rw [hkindk] at hO
    exact absurd hO (by decide)

include hN hC R' hM hacyclic hreg in
/-- **A native good `{44}` is a good `{44}` of Definition 9.4(3d).** -/
theorem legacy_isGoodFortyFour (ctx : GoodnessContext d M)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d N.incidence))
    (hsupp : ∀ z ∈ ctx.restriction, base.reader z ∈ support)
    (good : out.1.1.incidence.Section15GoodFortyFour d ctx.epsilon (out.1.2 '' support)) :
    ctx.IsGoodFortyFour (base.legacyState S B) := by
  obtain ⟨shape, p, q, hpq, hpfree, hqfree, h33A, hpos, hvel⟩ := good
  have huniv : (Finset.univ : Finset out.1.1.incidence.Atom) =
      {out.1.1.incidence.portAtom p, out.1.1.incidence.portAtom q} := by
    obtain ⟨m, n, hmn, hmnU, _⟩ := shape
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [hmnU, Finset.card_pair hmn, Finset.card_pair hpq]
  have hatoms : (base.legacyState S B).atoms =
      {base.atomOf (R'.atomOf (out.1.1.incidence.portAtom p)),
        base.atomOf (R'.atomOf (out.1.1.incidence.portAtom q))} := by
    rw [legacyState_atoms_eq, (legacyMatch base hN hC R').image_pair huniv, legacyMatch_atom,
      legacyMatch_atom]
  have hform := fun r => legacy_portForm base hN hC R' hM hacyclic hreg r
  have hmem : ∀ r : out.1.1.incidence.Port,
      M.portAtom (base.portOf (R'.portOf r)) ∈ (base.legacyState S B).atoms := fun r => by
    rw [portAtom_legacy base R']
    exact mem_legacyState_atoms base R' _
  refine ⟨(legacyState_isFortyFour_iff base hN hC R' hM hacyclic hreg).mpr shape,
    base.atomOf (R'.atomOf (out.1.1.incidence.portAtom p)),
    base.atomOf (R'.atomOf (out.1.1.incidence.portAtom q)),
    fun h => hpq (R'.atomOf_injective (base.atomOf_injective h)), hatoms,
    base.portOf (R'.portOf p), base.portOf (R'.portOf q),
    ⟨hmem p, by rw [hform]; exact hpfree⟩, portAtom_legacy base R' p,
    ⟨hmem q, by rw [hform]; exact hqfree⟩, portAtom_legacy base R' q, ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨_, m, k, hmk, hmkU, htwo⟩ := h33A
    have hall : ∀ a : out.1.1.incidence.Atom,
        a = out.1.1.incidence.portAtom p ∨ a = out.1.1.incidence.portAtom q := by
      intro a
      have ha : a ∈ (Finset.univ : Finset out.1.1.incidence.Atom) := Finset.mem_univ a
      rw [huniv, Finset.mem_insert, Finset.mem_singleton] at ha
      exact ha
    have hk := hall k
    have hm := hall m
    rcases hk with hkp | hkq
    · have hmq : m = out.1.1.incidence.portAtom q := by
        rcases hm with h | h
        · exact absurd (h.trans hkp.symm) hmk
        · exact h
      refine Or.inr ?_
      rw [← hkp]
      exact isTwoAfterFixing_of_fixed base hN hC hM hacyclic hreg R' (Ne.symm hmk) hmkU
        hkp.symm hmq.symm hpfree htwo
    · have hmp : m = out.1.1.incidence.portAtom p := by
        rcases hm with h | h
        · exact h
        · exact absurd (h.trans hkq.symm) hmk
      refine Or.inl ?_
      rw [← hkq]
      have hpair : ({out.1.1.incidence.portEdge p, out.1.1.incidence.portEdge q} :
          Finset out.1.1.incidence.Edge) =
          {out.1.1.incidence.portEdge q, out.1.1.incidence.portEdge p} := Finset.pair_comm _ _
      rw [hpair] at htwo
      exact isTwoAfterFixing_of_fixed base hN hC hM hacyclic hreg R' (Ne.symm hmk) hmkU
        hkq.symm hmp.symm hqfree htwo
  · have h := hpos (out.1.2 (base.reader z)) ⟨base.reader z, hsupp z hz, rfl⟩
    rwa [output_phase base R' z p, output_phase base R' z q] at h
  · have h := hvel (out.1.2 (base.reader z)) ⟨base.reader z, hsupp z hz, rfl⟩
    rwa [output_phase base R' z p, output_phase base R' z q] at h

end FortyFour

end
end Boltzmann.Estimates.Section15QuantitativeTree
