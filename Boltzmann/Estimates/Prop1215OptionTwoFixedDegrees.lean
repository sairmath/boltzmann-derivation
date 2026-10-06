module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoBoundaryCharge
public import Boltzmann.Estimates.Prop1215OptionTwoFixedZeroFour

/-!
# The actual fixed-side degree change at a unique boundary

Every maximal segment meeting both sides of a one-bond boundary contains
that boundary bond. Thus every retained atom acquires at most one fixed
port, including intermediate O atoms. For a full carrier the new degree
is three exactly on the boundary segment and is four elsewhere.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A maximal segment meeting both sides of a unique bond boundary has
the same literal maximal-segment class as that boundary bond. -/
theorem q1215_unique_boundary_segment
    (path : M.LinePathWellFormed) (hbond : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (e : M.BondEdge)
    (boundary : M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
    {f : M.Edge} {a b : M.Atom} (inside : a ∈ A) (outside : b ∉ A)
    (aSegment : a ∈ M.segmentAtoms f) (bSegment : b ∈ M.segmentAtoms f) :
    M.SameMaximalOvSegment f e.val := by
  classical
  let U : M.proposition1217UD := ⟨Finset.univ, ∅, Finset.univ, by simp, by simp⟩
  have labelled := p1218_boundary_lower_segment_connected path (U := U)
    (fun _ _ b hb => False.elim (Finset.notMem_empty b hb)) (M.segmentIntact_univ f)
    (x := ⟨a, Finset.mem_univ _⟩) (y := ⟨b, Finset.mem_univ _⟩) aSegment bSegment
  by_contra different
  have preserves {x y : M.AtomIn U.lower}
      (edge : M.proposition1218SegmentBondAdjacent U.state f x.val y.val) :
      x.val ∈ A ↔ y.val ∈ A := by
    obtain ⟨g, same, intact, via⟩ := edge
    have crossing (g : M.BondEdge)
        (cross : (hbond.parentAtom g ∈ A ∧ hbond.childAtom g ∉ A) ∨
          (hbond.parentAtom g ∉ A ∧ hbond.childAtom g ∈ A))
        (label : M.SameMaximalOvSegment f g.val) : False := by
      have member : g ∈ M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) := by
        apply (M.ud_mem_udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) g).mpr
        refine ⟨?_, M.segmentIntact_univ _⟩
        exact cross.elim
          (fun h => Or.inl ⟨h.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h.2⟩⟩)
          (fun h => Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h.1⟩, h.2⟩)
      have equal : g = e := Finset.mem_singleton.mp (boundary ▸ member)
      exact different (equal ▸ label)
    rcases via with forward | backward
    · let bond : M.BondEdge := ⟨g, forward.1⟩
      have parent := hbond.eq_parentAtom_of_parentVia forward
      have child := hbond.eq_childAtom_of_parentVia forward
      constructor
      · intro hx
        by_contra hy
        exact crossing bond (Or.inl ⟨parent ▸ hx, child ▸ hy⟩) same
      · intro hy
        by_contra hx
        exact crossing bond (Or.inr ⟨parent ▸ hx, child ▸ hy⟩) same
    · let bond : M.BondEdge := ⟨g, backward.1⟩
      have parent := hbond.eq_parentAtom_of_parentVia backward
      have child := hbond.eq_childAtom_of_parentVia backward
      constructor
      · intro hx
        by_contra hy
        exact crossing bond (Or.inr ⟨parent ▸ hy, child ▸ hx⟩) same
      · intro hy
        by_contra hx
        exact crossing bond (Or.inl ⟨parent ▸ hy, child ▸ hx⟩) same
  have pathPreserves {x y : M.AtomIn U.lower}
      (chain : Relation.EqvGen
        (fun x y : M.AtomIn U.lower => M.proposition1218SegmentBondAdjacent U.state f x.val y.val) x y) :
      x.val ∈ A ↔ y.val ∈ A := by
    induction chain with
    | rel x y adjacent => exact preserves adjacent
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first last => exact first.trans last
  exact outside ((pathPreserves labelled).mp inside)

/-- The actual retained state of a full one-boundary carrier has degree
three precisely on the boundary segment; all other atoms have degree four. -/
theorem q1215_unique_boundary_fixed_degrees
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (full : M.r106IsFullIn Finset.univ A) (e : M.BondEdge)
    (boundary : M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    ∀ a ∈ A, (M.degreeIn A a = 3 ∨ M.degreeIn A a = 4) ∧
      (M.degreeIn A a = 3 ↔ a ∈ M.segmentAtoms e.val) := by
  classical
  intro a inside
  have upper : (M.newlyFixedPortsAt Finset.univ A a).card ≤ 1 := by
    have bound := p1218_boundary_newlyFixed_card_le_one_of_segment_unique path acyclic
      (S := Finset.univ) (B := Aᶜ) (q := a) (by
        intro f g _ _ af ag bf bg
        obtain ⟨b, outsideB, bf⟩ := bf
        obtain ⟨c, outsideC, cg⟩ := bg
        exact (q1215_unique_boundary_segment path hbond A e boundary inside
          (Finset.mem_compl.mp outsideB) af bf).trans
          (M.sameMaximalOvSegment_symm (q1215_unique_boundary_segment path hbond A e boundary inside
            (Finset.mem_compl.mp outsideC) ag cg)))
    have remainder : (Finset.univ : Finset M.Atom) \ Aᶜ = A := by ext b; simp
    rwa [remainder] at bound
  have balance := M.degreeIn_add_card_newlyFixedPortsAt path regular (Finset.subset_univ A) inside
  rw [full a inside] at balance
  have degrees : M.degreeIn A a = 3 ∨ M.degreeIn A a = 4 := by omega
  refine ⟨degrees, ?_⟩
  constructor
  · intro three
    have positive : 0 < (M.newlyFixedPortsAt Finset.univ A a).card := by omega
    obtain ⟨p, member⟩ := Finset.card_pos.mp positive
    obtain ⟨_, _, b, bSegment, _, outside⟩ :=
      M.exists_cut_atom_of_mem_newlyFixedPortsAt (Finset.subset_univ A) member
    have owner := ((M.mem_newlyFixedPortsAt Finset.univ A a p).mp member).1
    have aSegment : a ∈ M.segmentAtoms (M.portEdge p) := owner ▸ M.portAtom_mem_segmentAtoms p
    exact M.segmentAtoms_congr
      (q1215_unique_boundary_segment path hbond A e boundary inside outside aSegment bSegment) ▸ aSegment
  · intro onSegment
    have member : e ∈ M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) := by
      rw [boundary]
      exact Finset.mem_singleton_self e
    have ends := M.r106_mem_segmentAtoms_of_parentVia (hbond.parentVia_endpoints e)
    have broken : ¬ M.SegmentIntact A e.val := by
      intro intact
      rcases ((M.ud_mem_udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) e).mp member).1 with
        forward | backward
      · exact (Finset.mem_sdiff.mp forward.2).2 (intact ends.2)
      · exact (Finset.mem_sdiff.mp backward.1).2 (intact ends.1)
    have positive := Finset.card_pos.mpr
      (M.r106_newlyFixedPortsAt_nonempty_of_segment_broken path regular
        (M.segmentIntact_univ _) broken onSegment inside)
    omega

end Boltzmann.HardSphere
