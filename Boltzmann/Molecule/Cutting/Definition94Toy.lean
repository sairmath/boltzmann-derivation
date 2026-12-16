module

public import Boltzmann.Molecule.Cutting.Definition94
public import Boltzmann.Molecule.Cutting.ToyGoodness

/-!
# The Section 11 goodness predicates are instances of Definition 9.4

The toy predicates `ToyGoodThirtyThreeA` and `ToyGoodThirtyThreeB` of
`ToyGoodness` read Definition 9.4(3b) and (3c) on a piece cut off the
remainder of the whole molecule, with the support restriction, the layers
and the thresholds of the source.  This module shows that they imply the
general clauses of `Definition94` for the corresponding component, so that
the toy results of Section 11 speak about the same notion of goodness as the
general algorithm.

The two `{33}` shapes of a piece of the remainder are also identified with
the component shapes, completing the identification begun in
`UpRunSequence`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

namespace CutComponent

/-- Cutting `m` off the two-atom piece `{m, n}` of the remainder at `S` leaves
a component equivalent to the piece `{n}` of the remainder at `S.erase m`. -/
theorem piece_pair_remainder_equiv (M : RawIncidence) (S : Finset M.Atom) {m n : M.Atom}
    (hmn : m ≠ n) :
    (((remainderOf M S).piece {m, n}).remainder {m}).Equiv
      ((remainderOf M (S.erase m)).piece {n}) := by
  classical
  refine ⟨?_, fun p hp => ?_⟩
  · show ({m, n} : Finset M.Atom) \ {m} = {n}
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx | hx, hxm⟩
      · exact absurd hx hxm
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, fun h => hmn (h.symm.trans hx)⟩
  · have hpn : M.portAtom p = n := by
      have := hp
      simp only [remainder_atoms, piece_atoms, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton] at this
      rcases this with ⟨hx | hx, hxm⟩
      · exact absurd hx hxm
      · exact hx
    show (¬ M.SegmentIntact S (M.portEdge p) ∨ ∃ a ∈ ({m} : Finset M.Atom),
        a ∈ M.segmentAtoms (M.portEdge p)) ↔ ¬ M.SegmentIntact (S.erase m) (M.portEdge p)
    rw [M.segmentIntact_erase_iff]
    constructor
    · rintro (hbroken | ⟨a, ha, hae⟩)
      · exact fun h => hbroken h.1
      · rw [Finset.mem_singleton] at ha
        subst ha
        exact fun h => h.2 hae
    · intro h
      by_cases hint : M.SegmentIntact S (M.portEdge p)
      · right
        refine ⟨m, Finset.mem_singleton_self m, ?_⟩
        by_contra hcon
        exact h ⟨hint, hcon⟩
      · exact Or.inl hint

theorem piece_remainderOf_isThirtyThreeA_iff (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (S A : Finset M.Atom) :
    ((remainderOf M S).piece A).IsThirtyThreeA ↔ M.PieceIsThirtyThreeA S A := by
  unfold IsThirtyThreeA PieceIsThirtyThreeA
  rw [piece_remainderOf_isThirtyThree_iff M hpath hacyclic hreg]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨m, n, hmn, hA, htwo⟩
    rw [piece_atoms] at hA
    subst hA
    refine ⟨m, n, hmn, rfl, ?_⟩
    have h := ((piece_pair_remainder_equiv M S hmn).isTwoAt_iff (n := n)
      (by simp [Ne.symm hmn])).mp htwo
    exact (piece_remainderOf_isTwoAt_iff M hpath hacyclic hreg (S.erase m) {n}
      (Finset.mem_singleton_self n)).mp h
  · rintro ⟨m, n, hmn, hA, htwo⟩
    subst hA
    refine ⟨m, n, hmn, rfl, ?_⟩
    have h := (piece_remainderOf_isTwoAt_iff M hpath hacyclic hreg (S.erase m) {n}
      (Finset.mem_singleton_self n)).mpr htwo
    exact ((piece_pair_remainder_equiv M S hmn).isTwoAt_iff (n := n)
      (by simp [Ne.symm hmn])).mpr h

theorem piece_remainderOf_isThirtyThreeB_iff (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (S A : Finset M.Atom) :
    ((remainderOf M S).piece A).IsThirtyThreeB ↔ M.PieceIsThirtyThreeB S A := by
  unfold IsThirtyThreeB PieceIsThirtyThreeB
  rw [piece_remainderOf_isThirtyThree_iff M hpath hacyclic hreg,
    piece_remainderOf_isThirtyThreeA_iff M hpath hacyclic hreg]

end CutComponent

/-! ## The toy goodness predicates -/

/-- The Definition 9.4 context read by the toy predicates: the toy support is
the sub-case restriction; the initial links are arbitrary. -/
def toyGoodnessContext (d : ℕ) (epsilon : ℝ) (layers : LayerData M)
    (links : InitialLinkData M)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M)) :
    GoodnessContext d M :=
  ⟨epsilon, support, links, layers⟩

/-- **`ToyGoodThirtyThreeA` is Definition 9.4(3b).** -/
theorem toyGoodThirtyThreeA_isGoodThirtyThreeA (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (layers : LayerData M) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (links : InitialLinkData M) {S A : Finset M.Atom}
    (h : M.ToyGoodThirtyThreeA layers d epsilon support S A) :
    (toyGoodnessContext d epsilon layers links support).IsGoodThirtyThreeA
      ((CutComponent.remainderOf M S).piece A) := by
  obtain ⟨h33A, m, n, hmn, hA, p, q, hp, hq, hcond⟩ := h
  refine ⟨(CutComponent.piece_remainderOf_isThirtyThreeA_iff M hpath hacyclic hreg S A).mpr h33A,
    m, n, hmn, by rw [CutComponent.piece_atoms]; exact hA, p, q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [M.mem_fixedPiecePortsAt] at hp
    refine ⟨by rw [CutComponent.piece_atoms, hA, hp.1]; simp, ?_⟩
    rw [CutComponent.piece_remainderOf_portForm M hpath hacyclic hreg S A
      (by rw [hA, hp.1]; simp)]
    exact hp.2
  · exact ((M.mem_fixedPiecePortsAt _ _ _ _).mp hp).1
  · rw [M.mem_fixedPiecePortsAt] at hq
    refine ⟨by rw [CutComponent.piece_atoms, hA, hq.1]; simp, ?_⟩
    rw [CutComponent.piece_remainderOf_portForm M hpath hacyclic hreg S A
      (by rw [hA, hq.1]; simp)]
    exact hq.2
  · exact ((M.mem_fixedPiecePortsAt _ _ _ _).mp hq).1
  · rcases hcond with hpos | hvel | htime | hlayer
    · exact Or.inl hpos
    · exact Or.inr (Or.inl hvel)
    · exact Or.inr (Or.inr (Or.inl htime))
    · exact Or.inr (Or.inr (Or.inr hlayer))

/-- **`ToyGoodThirtyThreeB` is Definition 9.4(3c).** -/
theorem toyGoodThirtyThreeB_isGoodThirtyThreeB (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (layers : LayerData M) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (links : InitialLinkData M) {S A : Finset M.Atom}
    (h : M.ToyGoodThirtyThreeB d epsilon support S A) :
    (toyGoodnessContext d epsilon layers links support).IsGoodThirtyThreeB
      ((CutComponent.remainderOf M S).piece A) := by
  obtain ⟨h33B, m, n, hmn, hA, hmC, hnC, a, haA, p, q, hp, hq, hpq, ⟨sp, hsp⟩, ⟨sq, hsq⟩,
    hvel, htime⟩ := h
  refine ⟨(CutComponent.piece_remainderOf_isThirtyThreeB_iff M hpath hacyclic hreg S A).mpr h33B,
    m, n, hmn, by rw [CutComponent.piece_atoms]; exact hA, hmC, hnC,
    ⟨a, by rw [CutComponent.piece_atoms]; exact haA, p, q, ?_, hvel⟩, htime⟩
  have hkind : M.atomKind a = .C := by
    rw [hA] at haA
    rcases Finset.mem_insert.mp haA with rfl | ha
    · exact hmC
    · rw [Finset.mem_singleton] at ha; exact ha ▸ hnC
  refine ⟨hp, hq, fun hEq => hpq (congrArg M.portEdge hEq), ?_, ?_, ?_⟩
  · refine ⟨by rw [CutComponent.piece_atoms, hp]; exact haA, sp, ?_⟩
    rw [CutComponent.piece_remainderOf_portForm M hpath hacyclic hreg S A
      (by rw [hp]; exact haA)]
    exact hsp
  · refine ⟨by rw [CutComponent.piece_atoms, hq]; exact haA, sq, ?_⟩
    rw [CutComponent.piece_remainderOf_portForm M hpath hacyclic hreg S A
      (by rw [hq]; exact haA)]
    exact hsq
  · intro hO
    rw [hkind] at hO
    exact AtomKind.noConfusion hO

end Boltzmann.Molecule.RawIncidence
