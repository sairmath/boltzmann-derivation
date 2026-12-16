module

public import Boltzmann.Molecule.Cutting.Option1Run
public import Boltzmann.Molecule.Cutting.PostCutAdjacency
public import Boltzmann.Combinatorics.FiniteMultigraph

/-!
# Current bond counts inside a selected region

The whole state and the selected carrier remain separate. A counted bond
has both endpoints in the carrier and its complete maximal ov-segment
intact in the whole state. Literal bond identities, including multiplicity,
are retained throughout.

For a single free cut in a forest carrier, the number of lost internal
bonds is at most the number of newly fixed ports at surviving carrier
atoms. The endpoint argument includes serial O atoms through Remark 10.6;
it does not require the entire maximal segment to stay in the carrier.

The second count is the connected-graph inequality for these actual bonds.
It uses post-cut connectivity in the same whole state, without replacing
it by ambient connectivity. These are local counting inputs, not a native
detached-incidence identification or the final gain of Proposition 13.7.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Boltzmann.Combinatorics

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The literal internal bonds whose maximal segments are still intact
in the specified whole state. -/
noncomputable def proposition1218StageTwoRegionBonds (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (T X : Finset M.Atom) :
    Finset M.BondEdge := by
  classical
  exact (M.bondsWithin hbond X).filter fun e => M.SegmentIntact T e.val

/-- Membership retains both endpoint conditions and the whole-segment
intactness test. -/
theorem p1218_mem_regionBonds (hbond : M.BondOrientationWellFormed)
    (T X : Finset M.Atom) (e : M.BondEdge) :
    e ∈ M.proposition1218StageTwoRegionBonds hbond T X ↔
      hbond.parentAtom e ∈ X ∧ hbond.childAtom e ∈ X ∧ M.SegmentIntact T e.val := by
  classical
  simp only [proposition1218StageTwoRegionBonds, Finset.mem_filter,
    M.mem_bondsWithin, and_assoc]

/-- Erasing an atom from the whole state and carrier can only remove
counted internal bond identities. -/
theorem p1218_regionBonds_erase_subset (hbond : M.BondOrientationWellFormed)
    (T X : Finset M.Atom) (m : M.Atom) :
    M.proposition1218StageTwoRegionBonds hbond (T.erase m) (X.erase m) ⊆
      M.proposition1218StageTwoRegionBonds hbond T X := by
  intro e member
  obtain ⟨parent, child, intact⟩ :=
    (p1218_mem_regionBonds hbond (T.erase m) (X.erase m) e).mp member
  exact (p1218_mem_regionBonds hbond T X e).mpr
    ⟨(Finset.mem_erase.mp parent).2, (Finset.mem_erase.mp child).2,
      intact.mono (Finset.erase_subset m T)⟩

/-- A nonempty forest has strictly fewer literal bonds than vertices.
The circuit-rank definition counts parallel bonds without collapsing them. -/
theorem p1218_bondsWithin_card_lt_of_nonempty_forest
    (hbond : M.BondOrientationWellFormed) {Y : Finset M.Atom}
    (nonempty : Y.Nonempty) (forest : M.IsForestIn hbond Y) :
    (M.bondsWithin hbond Y).card < Y.card := by
  classical
  obtain ⟨y, member⟩ := nonempty
  have component : 1 ≤ M.bondComponentNumber Y := by
    unfold bondComponentNumber
    exact Fintype.card_pos_iff.mpr ⟨M.atomBondComponent Y ⟨y, member⟩⟩
  unfold IsForestIn recollisionNumber bondNumberWithin at forest
  omega

/-- A single cut loses at most as many internal bonds as it creates fixed
ports on the surviving carrier. Only the carrier's source forest is used;
the whole state can contain atoms outside the carrier and its segments. -/
theorem p1218_regionBonds_erase_card_le
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (hbond : M.BondOrientationWellFormed) {T X : Finset M.Atom} {m : M.Atom}
    (hXT : X ⊆ T) (hm : m ∈ X) (forest : M.IsForestIn hbond X) :
    (M.proposition1218StageTwoRegionBonds hbond T X).card ≤
      (M.proposition1218StageTwoRegionBonds hbond (T.erase m) (X.erase m)).card +
        ∑ q ∈ X.erase m, (M.newlyFixedPortsAt T (T.erase m) q).card := by
  classical
  let old := M.proposition1218StageTwoRegionBonds hbond T X
  let next := M.proposition1218StageTwoRegionBonds hbond (T.erase m) (X.erase m)
  let lost := old \ next
  let affected := (X.erase m).filter fun q =>
    (M.newlyFixedPortsAt T (T.erase m) q).Nonempty
  let Y := insert m affected
  have nextSubset : next ⊆ old := p1218_regionBonds_erase_subset hbond T X m
  have lostSubset : lost ⊆ M.bondsWithin hbond Y := by
    intro e member
    obtain ⟨oldMember, notNext⟩ := Finset.mem_sdiff.mp member
    obtain ⟨parent, child, intact⟩ := (p1218_mem_regionBonds hbond T X e).mp oldMember
    obtain ⟨parentSegment, childSegment⟩ :=
      M.r106_mem_segmentAtoms_of_parentVia (hbond.parentVia_endpoints e)
    have broken : ¬ M.SegmentIntact (T.erase m) e.val := by
      intro keep
      apply notNext
      exact (p1218_mem_regionBonds hbond (T.erase m) (X.erase m) e).mpr
        ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (keep parentSegment)).1, parent⟩,
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (keep childSegment)).1, child⟩,
          keep⟩
    have endpoint {q : M.Atom} (inCarrier : q ∈ X)
        (onSegment : q ∈ M.segmentAtoms e.val) : q ∈ Y := by
      by_cases equal : q = m
      · subst q
        exact Finset.mem_insert_self _ _
      · have survivor : q ∈ T.erase m := Finset.mem_erase.mpr ⟨equal, hXT inCarrier⟩
        have newFixed := M.r106_newlyFixedPortsAt_nonempty_of_segment_broken
          hpath hreg intact broken onSegment survivor
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨equal, inCarrier⟩, newFixed⟩)
    exact (M.mem_bondsWithin hbond Y e).mpr
      ⟨endpoint parent parentSegment, endpoint child childSegment⟩
  have ySubset : Y ⊆ X := by
    refine Finset.insert_subset_iff.mpr ⟨hm, ?_⟩
    intro q member
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp member).1).2
  have yForest := M.opt1_isForestIn_of_subset hbond ySubset forest
  have yNonempty : Y.Nonempty := ⟨m, Finset.mem_insert_self _ _⟩
  have bondBound := p1218_bondsWithin_card_lt_of_nonempty_forest hbond yNonempty yForest
  have lostBound := Finset.card_le_card lostSubset
  have absent : m ∉ affected := by
    intro member
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp member).1).1 rfl
  have yCard : Y.card = affected.card + 1 := Finset.card_insert_of_notMem absent
  have affectedBound : affected.card ≤
      ∑ q ∈ X.erase m, (M.newlyFixedPortsAt T (T.erase m) q).card := by
    change ((X.erase m).filter fun q =>
      (M.newlyFixedPortsAt T (T.erase m) q).Nonempty).card ≤ _
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro q _
    by_cases nonempty : (M.newlyFixedPortsAt T (T.erase m) q).Nonempty
    · simp only [ite_eq_left nonempty]
      exact Finset.card_pos.mpr nonempty
    · simp only [ite_eq_right nonempty, Nat.zero_le]
  have partition : lost.card + next.card = old.card :=
    Finset.card_sdiff_add_card_eq_card nextSubset
  change old.card ≤ next.card + _
  omega

/-- The multigraph of current region bonds has the actual carrier as its
vertex type and retains each selected bond as a separate edge. -/
noncomputable def proposition1218StageTwoRegionBondGraph (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (S A : Finset M.Atom) :
    FiniteUndirectedMultigraph (M.AtomIn A)
      ↥(M.proposition1218StageTwoRegionBonds hbond S A) := by
  classical
  exact {
    endpoints := fun e => Sym2.mk
      ⟨hbond.parentAtom e.val, ((p1218_mem_regionBonds hbond S A e.val).mp e.property).1⟩
      ⟨hbond.childAtom e.val, ((p1218_mem_regionBonds hbond S A e.val).mp e.property).2.1⟩ }

/-- The displayed endpoints of one current bond agree up to reversal.
Its identity is retained even when other bonds have the same endpoints. -/
theorem p1218_regionBondGraph_connects_iff (hbond : M.BondOrientationWellFormed)
    (S A : Finset M.Atom) (e : ↥(M.proposition1218StageTwoRegionBonds hbond S A))
    (x y : M.AtomIn A) :
    (M.proposition1218StageTwoRegionBondGraph hbond S A).Connects e x y ↔
      (hbond.parentAtom e.val = x.val ∧ hbond.childAtom e.val = y.val) ∨
        (hbond.parentAtom e.val = y.val ∧ hbond.childAtom e.val = x.val) := by
  unfold FiniteUndirectedMultigraph.Connects proposition1218StageTwoRegionBondGraph
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨parent, child⟩ | ⟨parent, child⟩)
    · exact Or.inl ⟨congrArg Subtype.val parent, congrArg Subtype.val child⟩
    · exact Or.inr ⟨congrArg Subtype.val parent, congrArg Subtype.val child⟩
  · rintro (⟨parent, child⟩ | ⟨parent, child⟩)
    · exact Or.inl ⟨Subtype.ext parent, Subtype.ext child⟩
    · exact Or.inr ⟨Subtype.ext parent, Subtype.ext child⟩

/-- Adjacency in the filtered multigraph is exactly ordinary post-cut
adjacency in the same whole state. -/
theorem p1218_regionBondGraph_adjacent_iff (hbond : M.BondOrientationWellFormed)
    (S A : Finset M.Atom) (x y : M.AtomIn A) :
    (M.proposition1218StageTwoRegionBondGraph hbond S A).Adjacent x y ↔
      M.PostCutBondAdjacent S x.val y.val := by
  classical
  constructor
  · rintro ⟨e, connects⟩
    have intact := ((p1218_mem_regionBonds hbond S A e.val).mp e.property).2.2
    have via := hbond.parentVia_endpoints e.val
    rcases (p1218_regionBondGraph_connects_iff hbond S A e x y).mp connects with
      ⟨parent, child⟩ | ⟨parent, child⟩
    · rw [parent, child] at via
      exact ⟨e.val.val, intact, Or.inl via⟩
    · rw [parent, child] at via
      exact ⟨e.val.val, intact, Or.inr via⟩
  · rintro ⟨e, intact, via | via⟩
    · let bond : M.BondEdge := ⟨e, via.1⟩
      have parent : hbond.parentAtom bond = x.val :=
        (hbond.eq_parentAtom_of_parentVia via).symm
      have child : hbond.childAtom bond = y.val :=
        (hbond.eq_childAtom_of_parentVia via).symm
      have member : bond ∈ M.proposition1218StageTwoRegionBonds hbond S A :=
        (p1218_mem_regionBonds hbond S A bond).mpr
          ⟨parent.symm ▸ x.property, child.symm ▸ y.property, intact⟩
      exact ⟨⟨bond, member⟩, (p1218_regionBondGraph_connects_iff hbond S A
        ⟨bond, member⟩ x y).mpr (Or.inl ⟨parent, child⟩)⟩
    · let bond : M.BondEdge := ⟨e, via.1⟩
      have parent : hbond.parentAtom bond = y.val :=
        (hbond.eq_parentAtom_of_parentVia via).symm
      have child : hbond.childAtom bond = x.val :=
        (hbond.eq_childAtom_of_parentVia via).symm
      have member : bond ∈ M.proposition1218StageTwoRegionBonds hbond S A :=
        (p1218_mem_regionBonds hbond S A bond).mpr
          ⟨parent.symm ▸ y.property, child.symm ▸ x.property, intact⟩
      exact ⟨⟨bond, member⟩, (p1218_regionBondGraph_connects_iff hbond S A
        ⟨bond, member⟩ x y).mpr (Or.inr ⟨parent, child⟩)⟩

/-- Every path of actual bonds in the carrier gives connectivity in the
filtered multigraph, with the same intermediate carrier atoms. -/
theorem p1218_regionBondGraph_sameComponent (hbond : M.BondOrientationWellFormed)
    (S A : Finset M.Atom) {x y : M.AtomIn A}
    (connected : M.PostCutSameComponentWithin S A x y) :
    (M.proposition1218StageTwoRegionBondGraph hbond S A).SameComponent x y := by
  induction connected with
  | rel x y adjacent =>
      exact Relation.EqvGen.rel _ _ ((p1218_regionBondGraph_adjacent_iff hbond S A x y).mpr
        adjacent)
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- An actually connected region has at least one fewer current internal
bonds than atoms. Broken ambient bonds make no contribution to this bound. -/
theorem p1218_regionBonds_card_of_connected (hbond : M.BondOrientationWellFormed)
    {S A : Finset M.Atom}
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y) :
    A.card ≤ (M.proposition1218StageTwoRegionBonds hbond S A).card + 1 := by
  classical
  let graph := M.proposition1218StageTwoRegionBondGraph hbond S A
  have components : Fintype.card graph.Component ≤ 1 := by
    apply Fintype.card_le_one_iff_subsingleton.mpr
    refine ⟨?_⟩
    intro c d
    induction c using Quotient.inductionOn with
    | _ x =>
        induction d using Quotient.inductionOn with
        | _ y =>
            exact Quotient.sound (p1218_regionBondGraph_sameComponent hbond S A
              (connected x y))
  have bound : A.card ≤ (M.proposition1218StageTwoRegionBonds hbond S A).card +
      Fintype.card graph.Component := by
    simpa only [M.card_atomIn, Fintype.card_coe] using
      graph.card_vertex_le_card_edge_add_card_component
  omega

end Boltzmann.Molecule.RawIncidence
