module

public import Boltzmann.Molecule.Cutting.Prop1217
public import Boltzmann.Molecule.Cutting.Prop122Three

/-!
# The physical goodness consumer in Stages 5 and 6

Zero weak degeneracies in the retained lower carrier imply the original
Definition 9.4(3c) goodness of every `{33B}` piece in that carrier.
The two distinct end edges are constructed at a highest atom of the piece;
no end witness, velocity gap, time gap, or output-goodness premise is supplied.
Regularity and the no-two-ov-segments property imply that both atoms of a
`{33B}` piece are C-atoms; the ambient molecule may contain O-atoms. The
same physical splitting data is used throughout.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem o_pair_isThirtyThreeA
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (shape : M.PieceIsThirtyThree S A)
    {m n : M.Atom} (different : m ≠ n) (carrier : A = {m, n})
    (bond : M.PieceBondBetween S A m n) (degree : M.pieceDegree S A n = 3)
    (kind : M.atomKind n = .O) : M.PieceIsThirtyThreeA S A := by
  classical
  obtain ⟨_, q, _, owner, _, form, _, sees⟩ := bond
  have intact := section12_segmentIntact_of_piecePortForm_eq_bond form
  have member : n ∈ S := owner ▸ intact (M.portAtom_mem_segmentAtoms q)
  have live : M.OvParentIn S n m ∨ M.OvParentIn S m n := by
    cases side : M.portSide q with
    | bottom => exact Or.inl ⟨q, owner, side, intact, different, sees⟩
    | top =>
        obtain ⟨p, pOwner, pSide, same, back⟩ := M.exists_bottom_port_of_seesAtom_top side sees
        exact Or.inr ⟨p, pOwner, pSide, (M.segmentIntact_congr S same).mp intact,
          different.symm, by simpa only [owner] using back⟩
  have before : M.degreeIn S n = 3 := by
    rw [← M.pieceDegree_eq_degreeIn path regular (show n ∈ A by rw [carrier]; simp)]
    exact degree
  have drop := M.degreeIn_erase_of_ovAdjacentIn path acyclic regular noTwo member different.symm live
  refine ⟨shape, m, n, different, carrier,
    M.pieceIsTwoAt_of_degreeIn_two path acyclic regular
      (Finset.mem_erase.mpr ⟨different.symm, member⟩) (by omega) ?_⟩
  intro isC
  rw [kind] at isC
  exact AtomKind.noConfusion isC

/-- In a regular molecule with no two ov-segments, a `{33}` piece containing
an O-atom is `{33A}`: deleting its partner lowers it to degree two, and
regularity forbids serial fixed ends. Consequently every `{33B}` consists
of C-atoms, as used in Stage 6 on printed page 169. -/
theorem p1218_thirtyThreeB_atoms_C
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (shape : M.PieceIsThirtyThreeB S A) :
    ∀ a ∈ A, M.atomKind a = .C := by
  classical
  obtain ⟨m, n, different, carrier, bond, dm, dn⟩ := shape.1
  have first : M.atomKind m = .C := by
    cases kind : M.atomKind m with
    | C => rfl
    | O =>
        exact False.elim (shape.2 (o_pair_isThirtyThreeA path acyclic regular noTwo shape.1
          different.symm (by rw [carrier, Finset.pair_comm]) (pieceBondBetween_symm bond) dm kind))
  have second : M.atomKind n = .C := by
    cases kind : M.atomKind n with
    | C => rfl
    | O => exact False.elim (shape.2
        (o_pair_isThirtyThreeA path acyclic regular noTwo shape.1 different carrier bond dn kind))
  intro a member
  rw [carrier, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl
  · exact first
  · exact second

private theorem highest_c_top_end
    (path : M.LinePathWellFormed) {S A : Finset M.Atom} {a : M.Atom}
    (highest : M.IsHighestIn A a) (kind : M.atomKind a = .C)
    {p : M.Port} (owner : M.portAtom p = a) (side : M.portSide p = .top) :
    M.PieceEndAt S A a p := by
  classical
  refine ⟨owner, ?_⟩
  have notSeen : ∀ b ∈ A, ¬ M.SeesAtom p b := by
    intro b member sees
    have parent := M.ovParent_of_seesAtom_top side sees
    rw [owner] at parent
    exact highest.2 b member (M.precedes_of_ovParent path parent)
  by_cases intact : M.SegmentIntact S (M.portEdge p)
  · by_cases inside : M.SegmentIntact A (M.portEdge p)
    · rw [M.piecePortForm_of_inside intact inside]
      intro bond
      let edge : M.BondEdge := ⟨M.portEdge p, bond⟩
      have ends := path.bondOrientation.parentVia_endpoints edge
      have member : path.bondOrientation.parentAtom edge ∈ A := by
        obtain ⟨q, qOwner, _, qEdge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp ends.2.1
        apply inside
        exact (M.mem_segmentAtoms _ _).mpr
          ⟨q, qOwner, qEdge ▸ M.sameMaximalOvSegment_refl _⟩
      exact notSeen _ member
        (Or.inr ⟨side, M.portEdge p, ends.2.1, Relation.ReflTransGen.refl⟩)
    · rw [M.piecePortForm_eq_free intact inside (by
        rintro ⟨b, member, _, sees⟩
        exact notSeen b member sees)]
      exact EdgeForm.noConfusion
  · rw [M.piecePortForm_of_broken intact,
      M.portForm_of_broken_cAtom intact (owner ▸ kind)]
    exact EdgeForm.noConfusion

/-- Stage 4's zero lower weak-degeneracy count gives Definition 9.4(3c)
for an actual free-cut `{33B}` piece of C-atoms in that same lower carrier.
The cut state is arbitrary, so the result also applies after later cuts. -/
theorem p1218_lower_goodThirtyThreeB
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) {d : ℕ} (D : M.SplittingData d)
    {L S A : Finset M.Atom}
    (noWeak : M.definition1216WeakDegeneracyCount D L = 0)
    (inside : A ⊆ L) (kinds : ∀ a ∈ A, M.atomKind a = .C)
    (shape : M.PieceIsThirtyThreeB S A) : M.GoodThirtyThreeB S A D := by
  classical
  have noAtom : ∀ a ∈ L, ¬ M.definition1216WeaklyDegenerateAtom D a := by
    intro a member weak
    have present := definition1216_mem_weaklyDegenerateAtoms.mpr ⟨member, weak⟩
    have positive := Finset.card_pos.mpr ⟨a, present⟩
    unfold definition1216WeakDegeneracyCount at noWeak
    omega
  have noPair : ∀ a ∈ L, ∀ b ∈ L, ¬ M.definition1216WeaklyDegeneratePair D a b := by
    intro a ha b hb weak
    have present : ({a, b} : Finset M.Atom) ∈ M.definition1216WeaklyDegeneratePairs D L :=
      definition1216_mem_weaklyDegeneratePairs.mpr
        ⟨⟨by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact ha
            · exact Finset.mem_singleton.mp hx ▸ hb,
          by simp [weak.1]⟩,
          a, by simp, b, by simp, weak⟩
    have positive := Finset.card_pos.mpr ⟨{a, b}, present⟩
    unfold definition1216WeakDegeneracyCount at noWeak
    omega
  obtain ⟨m, n, different, carrier, bond, _, _⟩ := shape.1
  have hm : m ∈ A := by rw [carrier]; simp
  have hn : n ∈ A := by rw [carrier]; simp
  have adjacent : M.OvAdjacent m n := by
    obtain ⟨p, _, owner, _, _, _, sees, _⟩ := bond
    cases side : M.portSide p with
    | bottom => exact Or.inl (by
        simpa only [owner] using M.ovParent_of_seesAtom_bottom side sees)
    | top => exact Or.inr (by
        simpa only [owner] using M.ovParent_of_seesAtom_top side sees)
  have clockGap : D.epsUpsilon < |D.t m - D.t n| := by
    apply lt_of_not_ge
    intro near
    exact noPair m (inside hm) n (inside hn)
      ⟨different, adjacent, kinds m hm, kinds n hn, near⟩
  obtain ⟨a, highest⟩ := M.exists_isHighestIn acyclic ⟨m, hm⟩
  obtain ⟨p, q, distinct, ports⟩ := Finset.card_eq_two.mp (M.card_topPortsAt top a)
  have hp := (M.mem_topPortsAt a p).mp (by rw [ports]; simp)
  have hq := (M.mem_topPortsAt a q).mp (by rw [ports]; simp)
  have edges : M.portEdge p ≠ M.portEdge q := fun equal =>
    distinct (M.eq_of_portEdge_eq_of_portSide_eq path equal (hp.2.trans hq.2.symm))
  have velocityGap : D.epsUpsilon < dist (D.v (M.portEdge p)) (D.v (M.portEdge q)) := by
    apply lt_of_not_ge
    intro near
    exact noAtom a (inside highest.1)
      ⟨M.portEdge p, M.portEdge q, kinds a highest.1,
        (M.mem_edgesAtAtom _ _).mpr ⟨p, hp.1, rfl⟩,
        (M.mem_edgesAtAtom _ _).mpr ⟨q, hq.1, rfl⟩, edges, near⟩
  refine ⟨shape, m, n, different, carrier, kinds m hm, kinds n hn,
    ⟨a, ?_, p, q, highest_c_top_end path highest (kinds a highest.1) hp.1 hp.2,
      highest_c_top_end path highest (kinds a highest.1) hq.1 hq.2, edges, velocityGap.le⟩,
    clockGap.le⟩
  simpa only [carrier, Finset.mem_insert, Finset.mem_singleton] using highest.1

/-- The same theorem supplies the literal goodness predicate consumed by
the original Proposition 12.18 conclusion. -/
theorem p1218_lower_thirtyThreeB_isGoodPiece
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) {d : ℕ} (D : M.SplittingData d)
    {L S A : Finset M.Atom}
    (noWeak : M.definition1216WeakDegeneracyCount D L = 0)
    (inside : A ⊆ L)
    (shape : M.PieceIsThirtyThreeB S A) : M.IsGoodPiece S A D :=
  Or.inr (Or.inr (Or.inl
    (p1218_lower_goodThirtyThreeB path acyclic top D noWeak inside
      (p1218_thirtyThreeB_atoms_C path acyclic regular noTwo shape) shape)))

end Boltzmann.Molecule.RawIncidence
