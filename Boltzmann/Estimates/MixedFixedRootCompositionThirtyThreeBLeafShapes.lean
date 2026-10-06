module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBBlocksRun
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBLeafGeometry
public import Boltzmann.Molecule.MixedFixedRootCompositionBlocksRemainder
public import Boltzmann.Molecule.ActualMixedTwoNativeInsertion
public import Boltzmann.Estimates.Prop1217ActualFixedPairShapes

/-!
# The actual fixed leaf of a `{33B}` block

Locked arXiv:2408.07818v3, Definition 8.3(2) and Remark 8.6(1) (printed
pp. 68–69), Definition 8.11(4) (p. 71), Proposition 9.3(2) (pp. 79–82), and
Proposition 10.4(2) (p. 96: no two atoms are connected by two different
ov-segments).

A valid `{33B}` block `{x, y}` of the refined plan is cut off as the FIXED
output of the current full remainder `R` (every earlier block stays free),
exactly as `peelNode` does for the other blocks. This file reads the shape of
that actual fixed output `L := generalCutOutputData R.data R.wf sel false`,
`sel` the remainder atoms outside the block.

## What is proved

* `pieceIsThirtyThree_pair_of_degrees`: in a regular molecule, two C atoms of
  degree 3 such that cutting the second one away lowers the degree of the
  first are a `{33}` piece.
* `remainder_pieceIsThirtyThreeB`: the chronological `{33B}` shape of the
  block in the target transports to the `{33B}` shape of the pair in the
  remainder `R` (degrees through the `FreeRemainder` readers; the `{33A}`
  exclusion through the literal fixed-port readers, with no port
  surjectivity used).
* `fixedOutput_pieceIsThirtyThreeB`: it transports to the whole actual fixed
  output (`q1217_actual_fixed_thirtyThreeA_iff` and its bond/degree bridges).
* `degreeIn_erase_le_two`, `degreeIn_erase_eq_two`: cutting the partner away
  lowers the chronological degree by at least one, and by exactly one when no
  two atoms are joined by two ov-segments (Proposition 10.4(2)).
* `pairLeaf_shapes`, `pairLeaf_oneBond`, `fixedLeaf_thirtyThreeB`: for the
  actual selection of the block, the actual fixed output is a whole C–C
  `{33B}` molecule without empty edges, and, when the target has no two atoms
  joined by two ov-segments, it has at most one bond.
* `leafGeometryOfThirtyThreeB`: the chosen serial or nonserial geometry of
  that actual fixed output.

## Nonclaims

The single-bond input is the target's `NoTwoOvSegments` (Proposition
10.4(2)); it is NOT derivable from the block shape: a `{33B}` pair joined by
two parallel bonds is a valid block whose fixed leaf has two bonds and no
geometry. No kernel, measure or estimate is stated here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Blocks

open MoleculeData.GeneralCutComponents ActualGeneralFreeFullness ActualProfileCutTree.P818
open RawIncidence

attribute [local instance] Classical.propDecidable

noncomputable section

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-! ## Generic facts on one molecule -/

/-- A fixed port of a C atom stays fixed in every smaller state. -/
theorem portForm_fixed_mono_cAtom (M : RawIncidence) {S S' : Finset M.Atom} (hsub : S' ⊆ S)
    {p : M.Port} (kind : M.atomKind (M.portAtom p) = .C)
    (fixed : M.portForm S p = .nonemptyEnd .fixed) : M.portForm S' p = .nonemptyEnd .fixed := by
  by_cases intact : M.SegmentIntact S' (M.portEdge p)
  · rw [M.portForm_of_intact intact]
    rwa [M.portForm_of_intact (intact.mono hsub)] at fixed
  · exact M.portForm_of_broken_cAtom intact kind

/-- Every other atom of a C atom's port segment is seen from that port. -/
theorem seesAtom_of_cAtom (M : RawIncidence) (hpath : M.LinePathWellFormed) {r : M.Port}
    {b : M.Atom} (kind : M.atomKind (M.portAtom r) = .C)
    (on : b ∈ M.segmentAtoms (M.portEdge r)) (ne : b ≠ M.portAtom r) : M.SeesAtom r b := by
  cases side : M.portSide r with
  | bottom => exact M.seesAtom_of_cAtom_bottom hpath side kind on ne
  | top => exact M.seesAtom_of_cAtom_top hpath side kind on ne

/-- **A `{33}` pair from degrees.** In a regular molecule, two C atoms of
degree 3 in the state `{s, t}`, such that cutting `t` away lowers the degree
of `s`, are joined by a piece bond, so they form a `{33}` piece. -/
theorem pieceIsThirtyThree_pair_of_degrees (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hreg : M.IsRegular) {s t : M.Atom} (hst : s ≠ t)
    (ks : M.atomKind s = .C) (kt : M.atomKind t = .C)
    (ds : M.degreeIn {s, t} s = 3) (dt : M.degreeIn {s, t} t = 3)
    (drop : M.degreeIn {s} s < 3) :
    M.PieceIsThirtyThree {s, t} {s, t} := by
  have erase : ({s, t} : Finset M.Atom).erase t = {s} := by
    ext a
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact h
      · exact absurd h hne
    · rintro rfl
      exact ⟨hst, Or.inl rfl⟩
  have sMem : s ∈ ({s, t} : Finset M.Atom).erase t := by
    rw [erase]
    exact Finset.mem_singleton_self s
  have law := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
    (Finset.erase_subset t ({s, t} : Finset M.Atom)) sMem
  have dropErase : M.degreeIn (({s, t} : Finset M.Atom).erase t) s < 3 := by
    rw [erase]
    exact drop
  have positive :
      0 < (M.newlyFixedPortsAt {s, t} (({s, t} : Finset M.Atom).erase t) s).card := by
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp positive
  obtain ⟨intact, _, tOn⟩ := M.mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase hp
  have pAtom : M.portAtom p = s := ((M.mem_newlyFixedPortsAt _ _ _ _).mp hp).1
  obtain ⟨q, qAtom, same⟩ := (M.mem_segmentAtoms _ _).mp tOn
  have sOn : s ∈ M.segmentAtoms (M.portEdge q) := by
    rw [← M.segmentAtoms_congr same, ← pAtom]
    exact M.portAtom_mem_segmentAtoms p
  have intactQ : M.SegmentIntact {s, t} (M.portEdge q) :=
    (M.segmentIntact_congr _ same).mp intact
  have pSees : M.SeesAtom p t :=
    seesAtom_of_cAtom M hpath (by rw [pAtom]; exact ks) tOn (by rw [pAtom]; exact Ne.symm hst)
  have qSees : M.SeesAtom q s :=
    seesAtom_of_cAtom M hpath (by rw [qAtom]; exact kt) sOn (by rw [qAtom]; exact hst)
  have tMem : t ∈ ({s, t} : Finset M.Atom) := Finset.mem_insert_of_mem (Finset.mem_singleton_self t)
  have sMem' : s ∈ ({s, t} : Finset M.Atom) := Finset.mem_insert_self s {t}
  have pBond := M.piecePortForm_eq_bond_of_seesAtom hpath intact tMem
    (by rw [pAtom]; exact Ne.symm hst) pSees
  have qBond := M.piecePortForm_eq_bond_of_seesAtom hpath intactQ sMem'
    (by rw [qAtom]; exact hst) qSees
  refine ⟨s, t, hst, rfl, ⟨p, q, pAtom, qAtom, pBond, qBond, pSees, qSees⟩, ?_, ?_⟩
  · rw [M.pieceDegree_eq_degreeIn hpath hreg sMem']
    exact ds
  · rw [M.pieceDegree_eq_degreeIn hpath hreg tMem]
    exact dt

/-- The two atoms of a `{33}` piece have degree 3 in its state. -/
theorem degreeIn_of_pieceIsThirtyThree (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hreg : M.IsRegular) {S A : Finset M.Atom} (shape : M.PieceIsThirtyThree S A)
    {a : M.Atom} (ha : a ∈ A) : M.degreeIn S a = 3 := by
  obtain ⟨m, n, _, hpair, _, dm, dn⟩ := shape
  rw [← M.pieceDegree_eq_degreeIn hpath hreg ha]
  rw [hpair, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact dm
  · exact dn

/-- A `{33}` piece `{x, y}` has a piece-bond port at `x` that sees `y`. -/
theorem exists_bondPort_of_pieceIsThirtyThree (M : RawIncidence) {S : Finset M.Atom}
    {x y : M.Atom} (hxy : x ≠ y) (shape : M.PieceIsThirtyThree S {x, y}) :
    ∃ p : M.Port, M.portAtom p = x ∧ M.piecePortForm S {x, y} p = .bond ∧ M.SeesAtom p y := by
  obtain ⟨m, n, hmn, hpair, ⟨p, q, pAtom, qAtom, pBond, qBond, pSees, qSees⟩, _, _⟩ := shape
  have xMem : x ∈ ({m, n} : Finset M.Atom) := by rw [← hpair]; simp
  have yMem : y ∈ ({m, n} : Finset M.Atom) := by rw [← hpair]; simp
  rw [Finset.mem_insert, Finset.mem_singleton] at xMem yMem
  rcases xMem with rfl | rfl
  · rcases yMem with rfl | rfl
    · exact absurd rfl hxy
    · exact ⟨p, pAtom, pBond, pSees⟩
  · rcases yMem with rfl | rfl
    · exact ⟨q, qAtom, qBond, qSees⟩
    · exact absurd rfl hxy

/-- **One shared segment lowers the degree.** Cutting `y` away from the state
of a `{33}` piece `{x, y}` at a C atom `x` lowers the degree of `x` to at most
2. -/
theorem degreeIn_erase_le_two (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hreg : M.IsRegular) {S : Finset M.Atom} {x y : M.Atom} (hxy : x ≠ y)
    (kx : M.atomKind x = .C) (xMem : x ∈ S) (shape : M.PieceIsThirtyThree S {x, y}) :
    M.degreeIn (S.erase y) x ≤ 2 := by
  obtain ⟨p, pAtom, pBond, pSees⟩ := exists_bondPort_of_pieceIsThirtyThree M hxy shape
  have intact := M.segmentIntact_of_piecePortForm_eq_bond pBond
  have yOn := M.mem_segmentAtoms_of_seesAtom pSees
  have xOn : x ∈ M.segmentAtoms (M.portEdge p) := by
    rw [← pAtom]
    exact M.portAtom_mem_segmentAtoms p
  have newly : p ∈ M.newlyFixedPortsAt S (S.erase y) x := by
    refine (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨pAtom, ?_, ?_⟩
    · rw [M.portForm_of_intact intact]
      exact M.edgeForm_ne_fixed_of_two_atoms hpath hreg xOn yOn hxy
        (M.sameMaximalOvSegment_refl _)
    · have broken : ¬ M.SegmentIntact (S.erase y) (M.portEdge p) := by
        intro intactErase
        exact (Finset.mem_erase.mp (intactErase yOn)).1 rfl
      exact M.portForm_of_broken_cAtom broken (by rw [pAtom]; exact kx)
  have xErase : x ∈ S.erase y := Finset.mem_erase.mpr ⟨hxy, xMem⟩
  have law := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg (Finset.erase_subset y S) xErase
  have positive : 0 < (M.newlyFixedPortsAt S (S.erase y) x).card :=
    Finset.card_pos.mpr ⟨p, newly⟩
  have three := degreeIn_of_pieceIsThirtyThree M hpath hreg shape
    (Finset.mem_insert_self x {y})
  omega

/-- **Exactly one shared segment** (Proposition 10.4(2)). -/
theorem degreeIn_erase_eq_two (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {S : Finset M.Atom} {x y : M.Atom} (hxy : x ≠ y)
    (kx : M.atomKind x = .C) (xMem : x ∈ S) (shape : M.PieceIsThirtyThree S {x, y}) :
    M.degreeIn (S.erase y) x = 2 := by
  have upper := degreeIn_erase_le_two M hpath hreg hxy kx xMem shape
  have bounds := M.degreeIn_erase_bounds hpath hacyclic hreg noTwo (S := S) hxy
    (Finset.mem_erase.mpr ⟨hxy, xMem⟩)
  have three := degreeIn_of_pieceIsThirtyThree M hpath hreg shape
    (Finset.mem_insert_self x {y})
  omega

/-! ## Reading a pair of a free remainder -/

namespace FreeRemainder

variable {T : MoleculeData}

theorem univ_sdiff_univ_sdiff {α : Type*} [Fintype α] [DecidableEq α] (X : Finset α) :
    Finset.univ \ (Finset.univ \ X) = X := by
  ext a
  simp

/-- The other atoms of the remainder, outside a pair, are the earlier blocks. -/
theorem map_compl_pair (R : FreeRemainder T) {s t : R.data.incidence.Atom}
    {rest : Finset T.incidence.Atom}
    (disjoint : Disjoint ({R.atom s, R.atom t} : Finset T.incidence.Atom) rest)
    (image : ∀ z, z ∈ ({R.atom s, R.atom t} : Finset T.incidence.Atom) ∪ rest ↔
      z ∈ Set.range R.atom) :
    (Finset.univ \ {s, t}).map R.atom = rest := by
  ext z
  simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or]
  constructor
  · rintro ⟨a, ⟨hs, ht⟩, rfl⟩
    rcases Finset.mem_union.mp ((image _).mpr ⟨a, rfl⟩) with h | h
    · rw [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact absurd (R.atom.injective h) hs
      · exact absurd (R.atom.injective h) ht
    · exact h
  · intro hz
    obtain ⟨a, rfl⟩ := (image z).mp (Finset.mem_union_right _ hz)
    refine ⟨a, ⟨?_, ?_⟩, rfl⟩
    · rintro rfl
      exact Finset.disjoint_left.mp disjoint (Finset.mem_insert_self _ _) hz
    · rintro rfl
      exact Finset.disjoint_left.mp disjoint
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hz

/-- The other atoms of the remainder, outside one atom `s` of a pair, are the
earlier blocks and the partner `t`. -/
theorem map_compl_single (R : FreeRemainder T) {s t : R.data.incidence.Atom} (hst : s ≠ t)
    {rest : Finset T.incidence.Atom}
    (disjoint : Disjoint ({R.atom s, R.atom t} : Finset T.incidence.Atom) rest)
    (image : ∀ z, z ∈ ({R.atom s, R.atom t} : Finset T.incidence.Atom) ∪ rest ↔
      z ∈ Set.range R.atom) :
    (Finset.univ \ {s}).map R.atom = rest ∪ {R.atom t} := by
  ext z
  simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_singleton, Finset.mem_union]
  constructor
  · rintro ⟨a, hs, rfl⟩
    rcases Finset.mem_union.mp ((image _).mpr ⟨a, rfl⟩) with h | h
    · rw [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact absurd (R.atom.injective h) hs
      · exact Or.inr h
    · exact Or.inl h
  · rintro (hz | rfl)
    · obtain ⟨a, rfl⟩ := (image z).mp (Finset.mem_union_right _ hz)
      refine ⟨a, ?_, rfl⟩
      rintro rfl
      exact Finset.disjoint_left.mp disjoint (Finset.mem_insert_self _ _) hz
    · exact ⟨t, Ne.symm hst, rfl⟩

theorem compl_union_singleton {α : Type*} [Fintype α] [DecidableEq α] (rest : Finset α) (a : α) :
    Finset.univ \ (rest ∪ {a}) = (Finset.univ \ rest).erase a := by
  ext b
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_erase, not_or]
  tauto

/-- The degree of a pair atom in the pair state is its chronological degree. -/
theorem degree_pair (R : FreeRemainder T) {s t : R.data.incidence.Atom}
    {rest : Finset T.incidence.Atom}
    (pairMap : (Finset.univ \ {s, t}).map R.atom = rest) (a : R.data.incidence.Atom) :
    R.data.incidence.degreeIn {s, t} a = T.incidence.degreeIn (Finset.univ \ rest) (R.atom a) := by
  have key := R.degree (Finset.univ \ {s, t}) a
  rwa [univ_sdiff_univ_sdiff, pairMap] at key

/-- The degree of one pair atom alone is its degree once the partner is also
cut away. -/
theorem degree_single (R : FreeRemainder T) {s t : R.data.incidence.Atom}
    {rest : Finset T.incidence.Atom}
    (singleMap : (Finset.univ \ {s}).map R.atom = rest ∪ {R.atom t}) :
    R.data.incidence.degreeIn {s} s =
      T.incidence.degreeIn ((Finset.univ \ rest).erase (R.atom t)) (R.atom s) := by
  have key := R.degree (Finset.univ \ {s}) s
  rwa [univ_sdiff_univ_sdiff, singleMap, compl_union_singleton] at key

/-- The fixed ports of a pair atom in the pair state. -/
theorem fixed_pair (R : FreeRemainder T) {s t : R.data.incidence.Atom}
    {rest : Finset T.incidence.Atom}
    (pairMap : (Finset.univ \ {s, t}).map R.atom = rest) (p : R.data.incidence.Port) :
    R.data.incidence.portForm {s, t} p = .nonemptyEnd .fixed ↔
      T.incidence.portForm (Finset.univ \ rest) (R.port p) = .nonemptyEnd .fixed := by
  have key := R.fixed_iff (Finset.univ \ {s, t}) p
  rwa [univ_sdiff_univ_sdiff, pairMap] at key

/-- The fixed ports of one pair atom alone. -/
theorem fixed_single (R : FreeRemainder T) {s t : R.data.incidence.Atom}
    {rest : Finset T.incidence.Atom}
    (singleMap : (Finset.univ \ {s}).map R.atom = rest ∪ {R.atom t}) (p : R.data.incidence.Port) :
    R.data.incidence.portForm {s} p = .nonemptyEnd .fixed ↔
      T.incidence.portForm ((Finset.univ \ rest).erase (R.atom t)) (R.port p) =
        .nonemptyEnd .fixed := by
  have key := R.fixed_iff (Finset.univ \ {s}) p
  rwa [univ_sdiff_univ_sdiff, singleMap, compl_union_singleton] at key

/-- **The `{33A}` test lifts from the remainder.** If cutting `m` off the
pair leaves `n` as a `{2}` atom of the remainder, then cutting the image of
`m` from the chronological state leaves the image of `n` as a `{2}` atom of
the target. Both fixed ports of `n` are read through the literal port reader;
they are distinct because exactly one of them was already fixed in the pair
state. -/
theorem lift_pieceIsTwoAt (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (R : FreeRemainder T) {m n : R.data.incidence.Atom} {rest : Finset T.incidence.Atom}
    (pairMap : (Finset.univ \ {m, n}).map R.atom = rest)
    (singleMap : (Finset.univ \ {n}).map R.atom = rest ∪ {R.atom m})
    (kn : T.incidence.atomKind (R.atom n) = .C)
    (degPair : T.incidence.degreeIn (Finset.univ \ rest) (R.atom n) = 3)
    (two : R.data.incidence.PieceIsTwoAt {n} {n} n) :
    T.incidence.PieceIsTwoAt ((Finset.univ \ rest).erase (R.atom m)) {R.atom n} (R.atom n) := by
  have rreg : R.data.incidence.IsRegular := R.data.incidence.isRegular_of_isFull R.full
  have rpath := R.wf.linePathWellFormed
  have nMem : n ∈ ({n} : Finset R.data.incidence.Atom) := Finset.mem_singleton_self n
  have kRn : R.data.incidence.atomKind n = .C := (R.atomKind n).trans kn
  -- degrees
  have degSingle : R.data.incidence.degreeIn {n} n = 2 := by
    rw [← R.data.incidence.pieceDegree_eq_degreeIn rpath rreg nMem]
    exact two.1
  have degT : T.incidence.degreeIn ((Finset.univ \ rest).erase (R.atom m)) (R.atom n) = 2 := by
    rw [← degree_single R singleMap]
    exact degSingle
  have degPairR : R.data.incidence.degreeIn {m, n} n = 3 := by
    rw [degree_pair R pairMap n]
    exact degPair
  -- cards of fixed ports
  have cardSingle : (R.data.incidence.fixedPortsIn {n} n).card = 2 := by
    have balance := R.data.incidence.degreeIn_add_card_fixedPortsIn R.wf.atomsHaveTwoTopPorts
      R.wf.atomsHaveTwoBottomPorts {n} n
    omega
  have cardPair : (R.data.incidence.fixedPortsIn {m, n} n).card = 1 := by
    have balance := R.data.incidence.degreeIn_add_card_fixedPortsIn R.wf.atomsHaveTwoTopPorts
      R.wf.atomsHaveTwoBottomPorts {m, n} n
    omega
  have cardT : (T.incidence.fixedPortsIn ((Finset.univ \ rest).erase (R.atom m))
      (R.atom n)).card = 2 := by
    have balance := T.incidence.degreeIn_add_card_fixedPortsIn twf.atomsHaveTwoTopPorts
      twf.atomsHaveTwoBottomPorts ((Finset.univ \ rest).erase (R.atom m)) (R.atom n)
    omega
  obtain ⟨g, gSingleton⟩ := Finset.card_eq_one.mp cardPair
  have gPair : g ∈ R.data.incidence.fixedPortsIn {m, n} n := by
    rw [gSingleton]; exact Finset.mem_singleton_self g
  obtain ⟨gAtom, gFixedPair⟩ := (R.data.incidence.mem_fixedPortsIn _ _ _).mp gPair
  have gFixedSingle : R.data.incidence.portForm {n} g = .nonemptyEnd .fixed :=
    portForm_fixed_mono_cAtom R.data.incidence (Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self n))) (by rw [gAtom]; exact kRn)
      gFixedPair
  have gSingle : g ∈ R.data.incidence.fixedPortsIn {n} n :=
    (R.data.incidence.mem_fixedPortsIn _ _ _).mpr ⟨gAtom, gFixedSingle⟩
  have cardErase : ((R.data.incidence.fixedPortsIn {n} n).erase g).card = 1 := by
    rw [Finset.card_erase_of_mem gSingle, cardSingle]
  obtain ⟨b, bSingleton⟩ := Finset.card_eq_one.mp cardErase
  have bErase : b ∈ (R.data.incidence.fixedPortsIn {n} n).erase g := by
    rw [bSingleton]; exact Finset.mem_singleton_self b
  obtain ⟨bNe, bSingle⟩ := Finset.mem_erase.mp bErase
  obtain ⟨bAtom, bFixedSingle⟩ := (R.data.incidence.mem_fixedPortsIn _ _ _).mp bSingle
  have bNotPair : R.data.incidence.portForm {m, n} b ≠ .nonemptyEnd .fixed := by
    intro bFixedPair
    have bPair : b ∈ R.data.incidence.fixedPortsIn {m, n} n :=
      (R.data.incidence.mem_fixedPortsIn _ _ _).mpr ⟨bAtom, bFixedPair⟩
    rw [gSingleton] at bPair
    exact bNe (Finset.mem_singleton.mp bPair)
  have singleEq : R.data.incidence.fixedPortsIn {n} n = {g, b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      rw [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact gSingle
      · exact bSingle
    · rw [cardSingle, Finset.card_pair (Ne.symm bNe)]
  -- images in the target
  have imageAtom : ∀ p : R.data.incidence.Port, R.data.incidence.portAtom p = n →
      T.incidence.portAtom (R.port p) = R.atom n := by
    intro p hp
    rw [← R.portAtom, hp]
  have gT : R.port g ∈ T.incidence.fixedPortsIn ((Finset.univ \ rest).erase (R.atom m))
      (R.atom n) :=
    (T.incidence.mem_fixedPortsIn _ _ _).mpr
      ⟨imageAtom g gAtom, (fixed_single R singleMap g).mp gFixedSingle⟩
  have bT : R.port b ∈ T.incidence.fixedPortsIn ((Finset.univ \ rest).erase (R.atom m))
      (R.atom n) :=
    (T.incidence.mem_fixedPortsIn _ _ _).mpr
      ⟨imageAtom b bAtom, (fixed_single R singleMap b).mp bFixedSingle⟩
  have imagesNe : R.port g ≠ R.port b := by
    intro same
    apply bNotPair
    apply (fixed_pair R pairMap b).mpr
    rw [← same]
    exact (fixed_pair R pairMap g).mp gFixedPair
  have targetEq : T.incidence.fixedPortsIn ((Finset.univ \ rest).erase (R.atom m)) (R.atom n) =
      {R.port g, R.port b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      rw [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact gT
      · exact bT
    · rw [cardT, Finset.card_pair imagesNe]
  have nTMem : R.atom n ∈ ({R.atom n} : Finset T.incidence.Atom) := Finset.mem_singleton_self _
  refine ⟨?_, ?_, ?_⟩
  · rw [T.incidence.pieceDegree_eq_degreeIn twf.linePathWellFormed treg nTMem]
    exact degT
  · intro _
    rw [T.incidence.fixedPiecePortsAt_eq twf.linePathWellFormed treg nTMem, targetEq]
    have twoSides := two.2.1 kRn
    rw [R.data.incidence.fixedPiecePortsAt_eq rpath rreg nMem, singleEq] at twoSides
    have sides : ∀ side : Side,
        (∀ p ∈ ({g, b} : Finset R.data.incidence.Port), R.data.incidence.portSide p = side) →
        ∀ p ∈ ({R.port g, R.port b} : Finset T.incidence.Port),
          T.incidence.portSide p = side := by
      intro side hside p hp
      rw [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · rw [← R.portSide]; exact hside g (Finset.mem_insert_self g {b})
      · rw [← R.portSide]; exact hside b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rcases twoSides with top | bottom
    · exact Or.inl (sides .top top)
    · exact Or.inr (sides .bottom bottom)
  · intro hO
    exact AtomKind.noConfusion (kn.symm.trans hO)

/-- **The `{33B}` pair of the remainder.** A chronological C–C `{33B}` block
whose atoms are the images of `s` and `t` is a `{33B}` piece of the
remainder in the pair state. -/
theorem remainder_pieceIsThirtyThreeB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (R : FreeRemainder T) {s t : R.data.incidence.Atom} (hst : s ≠ t)
    {rest : Finset T.incidence.Atom}
    (shape : T.incidence.PieceIsThirtyThreeB (Finset.univ \ rest) {R.atom s, R.atom t})
    (ks : T.incidence.atomKind (R.atom s) = .C) (kt : T.incidence.atomKind (R.atom t) = .C)
    (disjoint : Disjoint ({R.atom s, R.atom t} : Finset T.incidence.Atom) rest)
    (image : ∀ z, z ∈ ({R.atom s, R.atom t} : Finset T.incidence.Atom) ∪ rest ↔
      z ∈ Set.range R.atom) :
    R.data.incidence.PieceIsThirtyThreeB {s, t} {s, t} := by
  have rreg : R.data.incidence.IsRegular := R.data.incidence.isRegular_of_isFull R.full
  have tpath := twf.linePathWellFormed
  have xyNe : R.atom s ≠ R.atom t := fun h => hst (R.atom.injective h)
  have pairMap := map_compl_pair R disjoint image
  have pairMap' : (Finset.univ \ {t, s}).map R.atom = rest := by
    rw [Finset.pair_comm]; exact pairMap
  have disjoint' : Disjoint ({R.atom t, R.atom s} : Finset T.incidence.Atom) rest := by
    rw [Finset.pair_comm]; exact disjoint
  have image' : ∀ z, z ∈ ({R.atom t, R.atom s} : Finset T.incidence.Atom) ∪ rest ↔
      z ∈ Set.range R.atom := by
    rw [Finset.pair_comm]; exact image
  have singleS := map_compl_single R hst disjoint image
  have singleT := map_compl_single R (Ne.symm hst) disjoint' image'
  have xS : R.atom s ∈ Finset.univ \ rest := by
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, Finset.disjoint_left.mp disjoint (Finset.mem_insert_self _ _)⟩
  have degX : T.incidence.degreeIn (Finset.univ \ rest) (R.atom s) = 3 :=
    degreeIn_of_pieceIsThirtyThree T.incidence tpath treg shape.1 (Finset.mem_insert_self _ _)
  have degY : T.incidence.degreeIn (Finset.univ \ rest) (R.atom t) = 3 :=
    degreeIn_of_pieceIsThirtyThree T.incidence tpath treg shape.1
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have dropT := degreeIn_erase_le_two T.incidence tpath treg xyNe ks xS shape.1
  have thirty : R.data.incidence.PieceIsThirtyThree {s, t} {s, t} := by
    apply pieceIsThirtyThree_pair_of_degrees R.data.incidence R.wf.linePathWellFormed rreg hst
      ((R.atomKind s).trans ks) ((R.atomKind t).trans kt)
    · rw [degree_pair R pairMap s]; exact degX
    · rw [degree_pair R pairMap t]; exact degY
    · rw [degree_single R singleS]; omega
  refine ⟨thirty, ?_⟩
  rintro ⟨_, m, n, hmn, pair, two⟩
  have mMem : m ∈ ({s, t} : Finset R.data.incidence.Atom) := by
    rw [pair]; exact Finset.mem_insert_self m {n}
  have nMem : n ∈ ({s, t} : Finset R.data.incidence.Atom) := by
    rw [pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self n)
  rw [Finset.mem_insert, Finset.mem_singleton] at mMem nMem
  apply shape.2
  rcases mMem with rfl | rfl
  · rcases nMem with rfl | rfl
    · exact absurd rfl hmn
    · have erase : ({m, n} : Finset R.data.incidence.Atom).erase m = {n} := by
        rw [Finset.erase_insert (fun h => hmn (Finset.mem_singleton.mp h))]
      rw [erase] at two
      exact ⟨shape.1, R.atom m, R.atom n, xyNe, rfl,
        lift_pieceIsTwoAt twf treg R pairMap singleT kt degY two⟩
  · rcases nMem with rfl | rfl
    · have erase : ({n, m} : Finset R.data.incidence.Atom).erase m = {n} := by
        rw [Finset.pair_comm, Finset.erase_insert (fun h => hmn (Finset.mem_singleton.mp h))]
      rw [erase] at two
      exact ⟨shape.1, R.atom m, R.atom n, Ne.symm xyNe, Finset.pair_comm _ _,
        lift_pieceIsTwoAt twf treg R pairMap' singleS ks degX two⟩
    · exact absurd rfl hmn

end FreeRemainder

/-! ## The actual fixed output of a pair -/

section FixedOutput

variable (data : MoleculeData) (wf : data.WellFormed)

/-- The atoms of the fixed output of the complement of a pair decode onto
the pair. -/
theorem fixedOutput_decode_mem {s t : data.incidence.Atom}
    (a : (Out data wf ({s, t} : Finset data.incidence.Atom)ᶜ false).incidence.Atom) :
    (generalCutOutputAtomEquiv data wf ({s, t} : Finset data.incidence.Atom)ᶜ false a).val ∈
      ({s, t} : Finset data.incidence.Atom) := by
  have h := (generalCutOutputAtomEquiv data wf ({s, t} : Finset data.incidence.Atom)ᶜ false
    a).property
  simp only [decide_eq_false_iff_not, Finset.mem_compl, not_not] at h
  exact h

theorem fixedOutput_exists_decode {s t : data.incidence.Atom} {z : data.incidence.Atom}
    (hz : z ∈ ({s, t} : Finset data.incidence.Atom)) :
    ∃ a : (Out data wf ({s, t} : Finset data.incidence.Atom)ᶜ false).incidence.Atom,
      (generalCutOutputAtomEquiv data wf ({s, t} : Finset data.incidence.Atom)ᶜ false a).val = z := by
  obtain ⟨a, ha⟩ := (outputAtomEmbedding_mem_iff data wf ({s, t} : Finset data.incidence.Atom)ᶜ
    false z).mpr (by
      simp only [decide_eq_false_iff_not, Finset.mem_compl, not_not]
      exact hz)
  exact ⟨a, ha⟩

theorem fixedOutput_image_univ {s t : data.incidence.Atom} :
    (Finset.univ : Finset (Out data wf ({s, t} : Finset data.incidence.Atom)ᶜ false).incidence.Atom).image
      (fun a => (generalCutOutputAtomEquiv data wf ({s, t} : Finset data.incidence.Atom)ᶜ false a).val) =
      ({s, t} : Finset data.incidence.Atom) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    exact fixedOutput_decode_mem data wf a
  · intro hz
    exact fixedOutput_exists_decode data wf hz

theorem fixedOutput_filter_empty {s t : data.incidence.Atom} :
    (Finset.univ.filter (fun a : (Out data wf ({s, t} : Finset data.incidence.Atom)ᶜ false).incidence.Atom =>
      (generalCutOutputAtomEquiv data wf ({s, t} : Finset data.incidence.Atom)ᶜ false a).val ∉
        (∅ : Finset data.incidence.Atom))) = Finset.univ := by
  ext a
  simp

/-- **The actual fixed output is a whole `{33B}` molecule.** -/
theorem fixedOutput_pieceIsThirtyThreeB (regular : data.incidence.IsRegular)
    {s t : data.incidence.Atom} (shape : data.incidence.PieceIsThirtyThreeB {s, t} {s, t}) :
    (Out data wf ({s, t} : Finset data.incidence.Atom)ᶜ false).incidence.PieceIsThirtyThreeB
      Finset.univ Finset.univ := by
  have hV := fixedOutput_filter_empty data wf (s := s) (t := t)
  have hImage := fixedOutput_image_univ data wf (s := s) (t := t)
  have contained : (Finset.univ : Finset (Out data wf ({s, t} : Finset data.incidence.Atom)ᶜ
      false).incidence.Atom) ⊆ Finset.univ.filter (fun a =>
        (generalCutOutputAtomEquiv data wf ({s, t} : Finset data.incidence.Atom)ᶜ false a).val ∉
          (∅ : Finset data.incidence.Atom)) := by
    rw [hV]
  have injective : ∀ a b : (Out data wf ({s, t} : Finset data.incidence.Atom)ᶜ
      false).incidence.Atom,
      (generalCutOutputAtomEquiv data wf ({s, t} : Finset data.incidence.Atom)ᶜ false a).val =
        (generalCutOutputAtomEquiv data wf ({s, t} : Finset data.incidence.Atom)ᶜ false b).val →
      a = b :=
    fun _ _ h => (generalCutOutputAtomEquiv data wf _ false).injective (Subtype.ext h)
  have thirty : (Out data wf ({s, t} : Finset data.incidence.Atom)ᶜ
      false).incidence.PieceIsThirtyThree Finset.univ Finset.univ := by
    obtain ⟨x, y, different, pair, bond, xDegree, yDegree⟩ := shape.1
    have xMem : x ∈ ({s, t} : Finset data.incidence.Atom) := by rw [pair]; simp
    have yMem : y ∈ ({s, t} : Finset data.incidence.Atom) := by rw [pair]; simp
    obtain ⟨m, mDecoded⟩ := fixedOutput_exists_decode data wf xMem
    obtain ⟨n, nDecoded⟩ := fixedOutput_exists_decode data wf yMem
    have mnNe : m ≠ n := by
      intro same
      apply different
      rw [← mDecoded, ← nDecoded, same]
    have whole : (Finset.univ : Finset (Out data wf ({s, t} : Finset data.incidence.Atom)ᶜ
        false).incidence.Atom) = {m, n} := by
      ext a
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have member : (generalCutOutputAtomEquiv data wf ({s, t} : Finset data.incidence.Atom)ᶜ
          false a).val ∈ ({x, y} : Finset data.incidence.Atom) := by
        rw [← pair]
        exact fixedOutput_decode_mem data wf a
      rw [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with h | h
      · exact Or.inl (injective a m (h.trans mDecoded.symm))
      · exact Or.inr (injective a n (h.trans nDecoded.symm))
    have bondF := (HardSphere.q1217_actual_fixed_piece_bond_iff data wf regular {s, t} ∅
      Finset.univ m n (Finset.mem_univ m) (Finset.mem_univ n) mnNe).mpr (by
        simp only [Finset.sdiff_empty]
        rw [hImage, mDecoded, nDecoded]
        exact bond)
    rw [hV] at bondF
    have degreeOf : ∀ a : (Out data wf ({s, t} : Finset data.incidence.Atom)ᶜ
        false).incidence.Atom,
        (Out data wf ({s, t} : Finset data.incidence.Atom)ᶜ false).incidence.pieceDegree
            Finset.univ Finset.univ a =
          data.incidence.pieceDegree {s, t} {s, t}
            (generalCutOutputAtomEquiv data wf ({s, t} : Finset data.incidence.Atom)ᶜ false
              a).val := by
      intro a
      have key := HardSphere.q1217_actual_fixed_piece_degree data wf regular {s, t} ∅
        Finset.univ contained a (Finset.mem_univ a)
      simp only [Finset.sdiff_empty] at key
      rw [hV, hImage] at key
      exact key
    refine ⟨m, n, mnNe, whole, bondF, ?_, ?_⟩
    · rw [degreeOf m, mDecoded]
      exact xDegree
    · rw [degreeOf n, nDecoded]
      exact yDegree
  refine ⟨thirty, fun thirtyA => shape.2 ?_⟩
  have lifted := (HardSphere.q1217_actual_fixed_thirtyThreeA_iff data wf regular {s, t} ∅
    Finset.univ contained).mp (by rw [hV]; exact thirtyA)
  simp only [Finset.sdiff_empty] at lifted
  rwa [hImage] at lifted

/-- The degree of a pair atom in the whole fixed output. -/
theorem fixedOutput_degree_univ (regular : data.incidence.IsRegular) {s t : data.incidence.Atom}
    (a : (Out data wf ({s, t} : Finset data.incidence.Atom)ᶜ false).incidence.Atom) :
    (Out data wf ({s, t} : Finset data.incidence.Atom)ᶜ false).incidence.degreeIn Finset.univ a =
      data.incidence.degreeIn {s, t}
        (generalCutOutputAtomEquiv data wf ({s, t} : Finset data.incidence.Atom)ᶜ false a).val := by
  have key := p1218_actual_fixed_degree_sdiff data wf regular {s, t} ∅ a (by simp)
  rw [fixedOutput_filter_empty data wf, Finset.sdiff_empty] at key
  exact key

/-- The degree of a pair atom once its partner is cut away from the fixed
output. -/
theorem fixedOutput_degree_single (regular : data.incidence.IsRegular) {s t : data.incidence.Atom}
    (hst : s ≠ t)
    (a : (Out data wf ({s, t} : Finset data.incidence.Atom)ᶜ false).incidence.Atom)
    (decoded : (generalCutOutputAtomEquiv data wf ({s, t} : Finset data.incidence.Atom)ᶜ false
      a).val = s) :
    (Out data wf ({s, t} : Finset data.incidence.Atom)ᶜ false).incidence.degreeIn {a} a =
      data.incidence.degreeIn {s} s := by
  have key := p1218_actual_fixed_degree_sdiff data wf regular {s, t} {t} a (by
    rw [decoded]; simpa using hst)
  have state : (Finset.univ.filter (fun b : (Out data wf ({s, t} : Finset data.incidence.Atom)ᶜ
      false).incidence.Atom => (generalCutOutputAtomEquiv data wf
        ({s, t} : Finset data.incidence.Atom)ᶜ false b).val ∉ ({t} : Finset data.incidence.Atom))) =
      {a} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hb
      have member := fixedOutput_decode_mem data wf b
      rw [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with h | h
      · exact (generalCutOutputAtomEquiv data wf ({s, t} : Finset data.incidence.Atom)ᶜ
          false).injective (Subtype.ext (h.trans decoded.symm))
      · exact absurd h hb
    · rintro rfl
      rw [decoded]
      exact hst
  have pairErase : ({s, t} : Finset data.incidence.Atom) \ {t} = {s} := by
    ext b
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, hne⟩
      · exact h
      · exact absurd h hne
    · rintro rfl
      exact ⟨Or.inl rfl, hst⟩
  rw [state, pairErase, decoded] at key
  exact key

end FixedOutput

/-! ## The actual fixed leaf of a `{33B}` block -/

section Leaf

variable {T : MoleculeData}

/-- The thirty-three-B validity, unfolded. -/
def ThirtyThreeBValid (B : BlockB T.incidence) (rest : Finset T.incidence.Atom) : Prop :=
  ∃ x y, x ≠ y ∧ B.atoms = {x, y} ∧
    T.incidence.PieceIsThirtyThreeB (Finset.univ \ rest) B.atoms ∧
    T.incidence.atomKind x = .C ∧ T.incidence.atomKind y = .C

theorem thirtyThreeBValid_of_valid {B : BlockB T.incidence} {rest : Finset T.incidence.Atom}
    (htag : B.tag = .thirtyThreeB) (valid : B.Valid (Finset.univ \ rest)) :
    ThirtyThreeBValid B rest := by
  unfold BlockB.Valid at valid
  rw [htag] at valid
  exact valid

/-- The remainder atoms of a `{33B}` block, with the actual selection. -/
theorem exists_pair (R : FreeRemainder T) {B : BlockB T.incidence}
    {rest : Finset T.incidence.Atom} (v : ThirtyThreeBValid B rest)
    (image : ∀ z, z ∈ B.atoms ∪ rest ↔ z ∈ Set.range R.atom) :
    ∃ s t : R.data.incidence.Atom, s ≠ t ∧ B.atoms = {R.atom s, R.atom t} ∧
      Finset.univ.filter (fun a => R.atom a ∉ B.atoms) = ({s, t} : Finset R.data.incidence.Atom)ᶜ := by
  obtain ⟨x, y, hxy, hB, _, _, _⟩ := v
  obtain ⟨s, hs⟩ := (image x).mp (Finset.mem_union_left _ (by rw [hB]; simp))
  obtain ⟨t, ht⟩ := (image y).mp (Finset.mem_union_left _ (by rw [hB]; simp))
  have hst : s ≠ t := by
    rintro rfl
    exact hxy (hs.symm.trans ht)
  refine ⟨s, t, hst, by rw [hB, hs, ht], ?_⟩
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
    Finset.mem_insert, Finset.mem_singleton, hB, ← hs, ← ht]
  constructor
  · intro h heq
    rcases heq with rfl | rfl
    · exact h (Or.inl rfl)
    · exact h (Or.inr rfl)
  · intro h heq
    rcases heq with heq | heq
    · exact h (Or.inl (R.atom.injective heq))
    · exact h (Or.inr (R.atom.injective heq))

/-- **The shapes of the actual `{33B}` leaf** for the complement selection of
the pair. -/
theorem pairLeaf_shapes (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (R : FreeRemainder T) {s t : R.data.incidence.Atom} (hst : s ≠ t)
    {rest : Finset T.incidence.Atom}
    (shape : T.incidence.PieceIsThirtyThreeB (Finset.univ \ rest) {R.atom s, R.atom t})
    (ks : T.incidence.atomKind (R.atom s) = .C) (kt : T.incidence.atomKind (R.atom t) = .C)
    (disjoint : Disjoint ({R.atom s, R.atom t} : Finset T.incidence.Atom) rest)
    (image : ∀ z, z ∈ ({R.atom s, R.atom t} : Finset T.incidence.Atom) ∪ rest ↔
      z ∈ Set.range R.atom) :
    let L := Out R.data R.wf ({s, t} : Finset R.data.incidence.Atom)ᶜ false
    L.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧ L.incidence.IsCMolecule := by
  intro L
  have rreg := R.data.incidence.isRegular_of_isFull R.full
  refine ⟨fixedOutput_pieceIsThirtyThreeB R.data R.wf rreg
    (FreeRemainder.remainder_pieceIsThirtyThreeB twf treg R hst shape ks kt disjoint image), ?_⟩
  intro a
  obtain ⟨kinds, _, _, _, _⟩ := p1218_actual_output_literal_decoders R.data R.wf
    ({s, t} : Finset R.data.incidence.Atom)ᶜ false
  rw [kinds a, R.atomKind]
  have member := fixedOutput_decode_mem R.data R.wf a
  rw [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with h | h
  · rw [h]; exact ks
  · rw [h]; exact kt

/-- **At most one bond in the actual `{33B}` leaf** (Proposition 10.4(2) in
the target). -/
theorem pairLeaf_oneBond (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments)
    (R : FreeRemainder T) {s t : R.data.incidence.Atom} (hst : s ≠ t)
    {rest : Finset T.incidence.Atom}
    (shape : T.incidence.PieceIsThirtyThreeB (Finset.univ \ rest) {R.atom s, R.atom t})
    (ks : T.incidence.atomKind (R.atom s) = .C) (kt : T.incidence.atomKind (R.atom t) = .C)
    (disjoint : Disjoint ({R.atom s, R.atom t} : Finset T.incidence.Atom) rest)
    (image : ∀ z, z ∈ ({R.atom s, R.atom t} : Finset T.incidence.Atom) ∪ rest ↔
      z ∈ Set.range R.atom) :
    let L := Out R.data R.wf ({s, t} : Finset R.data.incidence.Atom)ᶜ false
    ∀ e f : L.incidence.Edge, L.incidence.edgeForm e = .bond →
      L.incidence.edgeForm f = .bond → e = f := by
  intro L
  have rreg := R.data.incidence.isRegular_of_isFull R.full
  have tpath := twf.linePathWellFormed
  have xyNe : R.atom s ≠ R.atom t := fun h => hst (R.atom.injective h)
  have pairMap := FreeRemainder.map_compl_pair R disjoint image
  have singleS := FreeRemainder.map_compl_single R hst disjoint image
  have xS : R.atom s ∈ Finset.univ \ rest := by
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, Finset.disjoint_left.mp disjoint (Finset.mem_insert_self _ _)⟩
  obtain ⟨a, aDecoded⟩ := fixedOutput_exists_decode R.data R.wf (Finset.mem_insert_self s {t})
  obtain ⟨a', a'Decoded⟩ := fixedOutput_exists_decode R.data R.wf
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self t))
  have exhaustive : ∀ atom : L.incidence.Atom, atom = a ∨ atom = a' := by
    intro atom
    have member := fixedOutput_decode_mem R.data R.wf atom
    rw [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with h | h
    · exact Or.inl ((generalCutOutputAtomEquiv R.data R.wf
        ({s, t} : Finset R.data.incidence.Atom)ᶜ false).injective
          (Subtype.ext (h.trans aDecoded.symm)))
    · exact Or.inr ((generalCutOutputAtomEquiv R.data R.wf
        ({s, t} : Finset R.data.incidence.Atom)ᶜ false).injective
          (Subtype.ext (h.trans a'Decoded.symm)))
  have whole : L.incidence.degreeIn Finset.univ a = 3 := by
    rw [fixedOutput_degree_univ R.data R.wf rreg a, aDecoded,
      FreeRemainder.degree_pair R pairMap s]
    exact degreeIn_of_pieceIsThirtyThree T.incidence tpath treg shape.1
      (Finset.mem_insert_self _ _)
  have cut : L.incidence.degreeIn {a} a = 2 := by
    rw [fixedOutput_degree_single R.data R.wf rreg hst a aDecoded,
      FreeRemainder.degree_single R singleS]
    exact degreeIn_erase_eq_two T.incidence tpath twf.parentAcyclic treg noTwo xyNe ks xS shape.1
  exact ThirtyThreeB.LeafGeometry.oneBond_of_degreeIn L
    (generalCutOutputData_wellFormed R.data R.wf ({s, t} : Finset R.data.incidence.Atom)ᶜ false)
    (pairLeaf_shapes twf treg R hst shape ks kt disjoint image).2 exhaustive whole cut

/-- **The actual `{33B}` leaf of a block.** For a valid `{33B}` block peeled
off a free remainder with the actual selection `sel` (the remainder atoms
outside the block): the actual fixed output is a whole C–C `{33B}` molecule
without empty edges and with at most one bond. -/
theorem fixedLeaf_thirtyThreeB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T) {B : BlockB T.incidence}
    {rest : Finset T.incidence.Atom} (v : ThirtyThreeBValid B rest)
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ z, z ∈ B.atoms ∪ rest ↔ z ∈ Set.range R.atom) :
    let L := Out R.data R.wf (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false
    L.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧ L.incidence.IsCMolecule ∧
      (∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd) ∧
      (∀ e f : L.incidence.Edge, L.incidence.edgeForm e = .bond →
        L.incidence.edgeForm f = .bond → e = f) := by
  intro L
  obtain ⟨s, t, hst, hB, hsel⟩ := exists_pair R v image
  obtain ⟨x, y, _, hB', shape, kx, ky⟩ := v
  have pairEq : ({x, y} : Finset T.incidence.Atom) = {R.atom s, R.atom t} := hB'.symm.trans hB
  have kinds : T.incidence.atomKind (R.atom s) = .C ∧ T.incidence.atomKind (R.atom t) = .C := by
    have sMem : R.atom s ∈ ({x, y} : Finset T.incidence.Atom) := by
      rw [pairEq]; exact Finset.mem_insert_self _ _
    have tMem : R.atom t ∈ ({x, y} : Finset T.incidence.Atom) := by
      rw [pairEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [Finset.mem_insert, Finset.mem_singleton] at sMem tMem
    constructor
    · rcases sMem with h | h <;> rw [h] <;> assumption
    · rcases tMem with h | h <;> rw [h] <;> assumption
  rw [hB] at shape disjoint image
  have shapes := pairLeaf_shapes twf treg R hst shape kinds.1 kinds.2 disjoint image
  have bonds := pairLeaf_oneBond twf treg noTwo R hst shape kinds.1 kinds.2 disjoint image
  have general : ∀ sel : Finset R.data.incidence.Atom,
      sel = ({s, t} : Finset R.data.incidence.Atom)ᶜ →
      (Out R.data R.wf sel false).incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
        (Out R.data R.wf sel false).incidence.IsCMolecule ∧
        (∀ edge : (Out R.data R.wf sel false).incidence.Edge,
          (Out R.data R.wf sel false).incidence.edgeForm edge ≠ .emptyEnd) ∧
        (∀ e f : (Out R.data R.wf sel false).incidence.Edge,
          (Out R.data R.wf sel false).incidence.edgeForm e = .bond →
          (Out R.data R.wf sel false).incidence.edgeForm f = .bond → e = f) := by
    intro sel hsel'
    subst hsel'
    exact ⟨shapes.1, shapes.2,
      ReviewerP814MixedTwoNativeInsertion.fixed_output_no_empty R.data R.wf _, bonds⟩
  exact general _ hsel

/-- **The chosen geometry of the actual `{33B}` leaf**: serial or nonserial,
read from the actual fixed output of the block. -/
def leafGeometryOfThirtyThreeB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) (v : ThirtyThreeBValid B rest)
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ z, z ∈ B.atoms ∪ rest ↔ z ∈ Set.range R.atom) :
    ThirtyThreeB.Geometry
        (Out R.data R.wf (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false)
        (generalCutOutputData_wellFormed R.data R.wf
          (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false) ⊕
      ThirtyThreeB.NonserialGeometry
        (Out R.data R.wf (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false)
        (generalCutOutputData_wellFormed R.data R.wf
          (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false) :=
  ThirtyThreeB.LeafGeometry.twoSidedGeometry _ _
    (fixedLeaf_thirtyThreeB twf treg noTwo R v disjoint image).1
    (fixedLeaf_thirtyThreeB twf treg noTwo R v disjoint image).2.1
    (fixedLeaf_thirtyThreeB twf treg noTwo R v disjoint image).2.2.1
    (fixedLeaf_thirtyThreeB twf treg noTwo R v disjoint image).2.2.2

end Leaf

end

end Boltzmann.Molecule.MixedFixedRootComposition.Blocks
