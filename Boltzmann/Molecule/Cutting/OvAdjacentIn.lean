module

public import Boltzmann.Molecule.Cutting.CutDirection

/-!
# Two atoms of one intact maximal ov-segment are ov-adjacent in the state

Definition 8.4(1) of arXiv:2408.07818v3, printed page 69:

> "Ov-adjacency.  We define two atoms `n1` and `n2` to be ov-adjacent, if they
> are connected by an ov-segment; if `n1` is an ancestor (resp. descendant) of
> `n2` along this ov-segment, we say it is an ov-parent (resp. ov-child) of
> `n2`."

Definition 12.1(3) tests ov-parents and ov-children of an atom in the molecule
as it stands, so the relation it uses is `OvParentIn`.  This module proves that
the two readings agree: two distinct atoms of a maximal ov-segment that is still
intact are ov-parent and ov-child of one another in that state.  The proof is
the comparability of two edges of one segment together with the fact that an
ov-chain can only turn at an O-atom, which therefore has both of its segment
ports available.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-- The atom carrying an edge on its bottom side, when the chain continues
upwards from that edge, is the O-atom of the first serial step. -/
theorem exists_top_edge_of_reflTransGen (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {f g : M.Edge}
    (hchain : Relation.ReflTransGen M.OSerialNext f g) (hne : f ≠ g)
    {x : M.Atom} (hx : M.EdgeAtAtomOnSide x .bottom f) :
    ∃ w : M.Edge, M.EdgeAtAtomOnSide x .top w ∧
      Relation.ReflTransGen M.OSerialNext w g := by
  rcases Relation.ReflTransGen.cases_head hchain with hEq | ⟨w, hstep, hrest⟩
  · exact absurd hEq hne
  · obtain ⟨o, _, hs⟩ := hstep
    have hox : o = x := hpath.eq_atom_of_edgeAtAtomOnSide hs.1 hx
    exact ⟨w, hox ▸ hs.2.1, hrest⟩

/-- Dually, the atom carrying an edge on its top side, when the chain arrives
from below, is the O-atom of the last serial step. -/
theorem exists_bottom_edge_of_reflTransGen (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {f g : M.Edge}
    (hchain : Relation.ReflTransGen M.OSerialNext f g) (hne : f ≠ g)
    {y : M.Atom} (hy : M.EdgeAtAtomOnSide y .top g) :
    ∃ z : M.Edge, M.EdgeAtAtomOnSide y .bottom z ∧
      Relation.ReflTransGen M.OSerialNext f z ∧ M.OSerialNext z g := by
  rcases Relation.ReflTransGen.cases_tail hchain with hEq | ⟨z, hrest, hstep⟩
  · exact absurd hEq.symm hne
  · obtain ⟨o, hO, hs⟩ := hstep
    have hoy : o = y := hpath.eq_atom_of_edgeAtAtomOnSide hs.2.1 hy
    exact ⟨z, hoy ▸ hs.1, hrest, ⟨o, hO, hs⟩⟩

/-- **Definition 8.4(1) in a cut state.**  Two distinct atoms of an intact
maximal ov-segment are ov-parent and ov-child of one another there. -/
theorem ovParentIn_or_of_common_segment (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {S : Finset M.Atom} {e : M.Edge}
    (hintact : M.SegmentIntact S e) {x y : M.Atom}
    (hx : x ∈ M.segmentAtoms e) (hy : y ∈ M.segmentAtoms e) (hxy : x ≠ y) :
    M.OvParentIn S x y ∨ M.OvParentIn S y x := by
  classical
  obtain ⟨px, hpxatom, hpxsame⟩ := (M.mem_segmentAtoms e x).mp hx
  obtain ⟨py, hpyatom, hpysame⟩ := (M.mem_segmentAtoms e y).mp hy
  have hsame : M.SameMaximalOvSegment (M.portEdge px) (M.portEdge py) :=
    (M.sameMaximalOvSegment_symm hpxsame).trans hpysame
  have hintactx : M.SegmentIntact S (M.portEdge px) :=
    (M.segmentIntact_congr S hpxsame).mp hintact
  have hintacty : M.SegmentIntact S (M.portEdge py) :=
    (M.segmentIntact_congr S hpysame).mp hintact
  -- a symmetric core, applied to whichever direction the chain runs
  have core : ∀ (u v : M.Atom) (pu pv : M.Port), M.portAtom pu = u →
      M.portAtom pv = v → u ≠ v →
      M.SegmentIntact S (M.portEdge pu) → M.SegmentIntact S (M.portEdge pv) →
      Relation.ReflTransGen M.OSerialNext (M.portEdge pu) (M.portEdge pv) →
      M.OvParentIn S u v ∨ M.OvParentIn S v u := by
    intro u v pu pv huatom hvatom huv hintactu hintactv hchain
    have hincu : M.EdgeAtAtomOnSide u (M.portSide pu) (M.portEdge pu) :=
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pu, huatom, rfl, rfl⟩
    have hincv : M.EdgeAtAtomOnSide v (M.portSide pv) (M.portEdge pv) :=
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pv, hvatom, rfl, rfl⟩
    cases hsv : M.portSide pv with
    | bottom =>
        -- `pv` is a bottom port at `v`, so `v` is the parent
        refine Or.inr ⟨pv, hvatom, hsv, hintactv, huv, ?_⟩
        refine Or.inl ⟨hsv, ?_⟩
        cases hsu : M.portSide pu with
        | top =>
            exact ⟨M.portEdge pu, hsu ▸ hincu, hchain⟩
        | bottom =>
            have hne : M.portEdge pu ≠ M.portEdge pv := by
              intro hEq
              refine huv ?_
              have h1 : M.EdgeAtAtomOnSide u .bottom (M.portEdge pu) :=
                hsu ▸ hincu
              have h2 : M.EdgeAtAtomOnSide v .bottom (M.portEdge pu) := by
                rw [hEq]; exact hsv ▸ hincv
              exact hpath.eq_atom_of_edgeAtAtomOnSide h1 h2
            obtain ⟨w, hw, hwchain⟩ :=
              M.exists_top_edge_of_reflTransGen hpath hchain hne (hsu ▸ hincu)
            exact ⟨w, hw, hwchain⟩
    | top =>
        by_cases hEq : M.portEdge pu = M.portEdge pv
        · cases hsu : M.portSide pu with
          | top =>
              exfalso
              refine huv (hpath.eq_atom_of_edgeAtAtomOnSide (hsu ▸ hincu) ?_)
              rw [hEq]
              exact hsv ▸ hincv
          | bottom =>
              refine Or.inl ⟨pu, huatom, hsu, hintactu, huv.symm, ?_⟩
              refine Or.inl ⟨hsu, M.portEdge pv, hsv ▸ hincv, ?_⟩
              rw [hEq]
        · obtain ⟨z, hz, hzchain, hzstep⟩ :=
            M.exists_bottom_edge_of_reflTransGen hpath hchain hEq (hsv ▸ hincv)
          obtain ⟨q, hqatom, hqside, hqedge⟩ :=
            M.exists_port_of_edgeAtAtomOnSide hz
          have hqintact : M.SegmentIntact S (M.portEdge q) := by
            refine (M.segmentIntact_congr S ?_).mp hintactu
            rw [hqedge]
            exact Relation.ReflTransGen.mono
              (fun _ _ hstep => Or.inl hstep) _ _ hzchain
          refine Or.inr ⟨q, hqatom, hqside, hqintact, huv, ?_⟩
          refine Or.inl ⟨hqside, ?_⟩
          cases hsu : M.portSide pu with
          | top =>
              refine ⟨M.portEdge pu, hsu ▸ hincu, ?_⟩
              rw [hqedge]; exact hzchain
          | bottom =>
              by_cases hEq' : M.portEdge pu = z
              · exfalso
                refine huv ?_
                obtain ⟨o, _, hs⟩ := hzstep
                have hou : o = u := by
                  refine hpath.eq_atom_of_edgeAtAtomOnSide hs.1 ?_
                  rw [← hEq']
                  exact hsu ▸ hincu
                have hov : o = v :=
                  hpath.eq_atom_of_edgeAtAtomOnSide hs.2.1 (hsv ▸ hincv)
                exact hou ▸ hov
              · obtain ⟨w, hw, hwchain⟩ :=
                  M.exists_top_edge_of_reflTransGen hpath hzchain hEq'
                    (hsu ▸ hincu)
                refine ⟨w, hw, ?_⟩
                rw [hqedge]; exact hwchain
  rcases M.reflTransGen_oSerialNext_total hpath hsame with hforward | hbackward
  · exact core x y px py hpxatom hpyatom hxy hintactx hintacty hforward
  · exact (core y x py px hpyatom hpxatom (Ne.symm hxy) hintacty hintactx
      hbackward).symm

end RawIncidence

end Boltzmann.Molecule
