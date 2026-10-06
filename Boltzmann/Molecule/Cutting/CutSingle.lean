module

public import Boltzmann.Molecule.Cutting.CutDirection

/-!
# Cutting one atom as free

Locked source: arXiv:2408.07818v3.  Proposition 10.4(2), printed page 96:

> "No two atoms can be connected by two different ov-segments."

This is the structural input that Proposition 12.2 uses through the phrase
"cutting `p` only generates one fixed end at `m`, see Proposition 10.4 (2)"
(printed page 128).  It belongs to Section 10 and is taken here as a named
hypothesis on the ambient molecule.

With it, cutting a single atom as free lowers the degree of any other surviving
atom by at most one, and the piece that is cut off is a single atom whose degree
is exactly the degree it had in the state it was cut from.  These are the two
facts that drive every step of Definition 12.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Proposition 10.4(2) as a named structural hypothesis -/

/-- **Proposition 10.4(2).**  No two atoms are connected by two different
maximal ov-segments. -/
def NoTwoOvSegments (M : RawIncidence) : Prop :=
  ∀ a b : M.Atom, a ≠ b → ∀ e f : M.Edge,
    a ∈ M.segmentAtoms e → b ∈ M.segmentAtoms e →
      a ∈ M.segmentAtoms f → b ∈ M.segmentAtoms f →
        M.SameMaximalOvSegment e f

/-! ## A single cut creates at most one fixed end at each atom -/

/-- The cut atom lies on the maximal ov-segment of every newly fixed port. -/
theorem mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase (M : RawIncidence)
    {S : Finset M.Atom} {b n : M.Atom} {p : M.Port}
    (hp : p ∈ M.newlyFixedPortsAt S (S.erase b) n) :
    M.SegmentIntact S (M.portEdge p) ∧
      ¬ M.SegmentIntact (S.erase b) (M.portEdge p) ∧
      b ∈ M.segmentAtoms (M.portEdge p) := by
  classical
  obtain ⟨hS, hT, c, hc, hcS, hcT⟩ :=
    M.exists_cut_atom_of_mem_newlyFixedPortsAt (Finset.erase_subset b S) hp
  have hcb : c = b := by
    by_contra hne
    exact hcT (Finset.mem_erase.mpr ⟨hne, hcS⟩)
  exact ⟨hS, hT, hcb ▸ hc⟩

/-- **Proposition 10.4(2) in action.**  Cutting one atom as free creates at most
one new fixed end at any other atom. -/
theorem card_newlyFixedPortsAt_erase_le_one (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (h104 : M.NoTwoOvSegments) {S : Finset M.Atom} {b n : M.Atom}
    (hbn : n ≠ b) :
    (M.newlyFixedPortsAt S (S.erase b) n).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro p hp q hq
  obtain ⟨_, hTp, hbp⟩ := M.mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase hp
  obtain ⟨_, hTq, hbq⟩ := M.mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase hq
  rw [mem_newlyFixedPortsAt] at hp hq
  obtain ⟨hpatom, _, hpfix⟩ := hp
  obtain ⟨hqatom, _, hqfix⟩ := hq
  have hnp : n ∈ M.segmentAtoms (M.portEdge p) :=
    hpatom ▸ M.portAtom_mem_segmentAtoms p
  have hnq : n ∈ M.segmentAtoms (M.portEdge q) :=
    hqatom ▸ M.portAtom_mem_segmentAtoms q
  have hsame : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) :=
    h104 n b hbn _ _ hnp hbp hnq hbq
  have hatom : M.portAtom p = M.portAtom q := hpatom.trans hqatom.symm
  have hline : M.lineOfEdge (M.portEdge p) = M.lineOfEdge (M.portEdge q) :=
    M.lineOfEdge_eq_of_sameMaximalOvSegment hsame
  have hside : M.portSide p = M.portSide q := by
    cases hkind : M.atomKind (M.portAtom p) with
    | C =>
        by_contra hne
        cases hsp : M.portSide p with
        | bottom =>
            have hsq : M.portSide q = .top := by
              cases hsq' : M.portSide q with
              | bottom => exact absurd (hsp.trans hsq'.symm) hne
              | top => rfl
            exact M.not_both_sides_on_segment_of_cAtom hpath hacyclic hatom
              hkind hsp hsq hsame
        | top =>
            have hsq : M.portSide q = .bottom := by
              cases hsq' : M.portSide q with
              | bottom => rfl
              | top => exact absurd (hsp.trans hsq'.symm) hne
            exact M.not_both_sides_on_segment_of_cAtom hpath hacyclic
              hatom.symm (hatom ▸ hkind) hsq hsp
              (M.sameMaximalOvSegment_symm hsame)
    | O =>
        have hbot : ∀ r : M.Port, M.portAtom r = M.portAtom p →
            ¬ M.SegmentIntact (S.erase b) (M.portEdge r) →
            M.portForm (S.erase b) r = .nonemptyEnd .fixed →
            M.portSide r = .bottom := by
          intro r hratom hrT hrfix
          cases hsr : M.portSide r with
          | bottom => rfl
          | top =>
              exfalso
              rw [M.portForm_of_broken_oAtom_top hrT (hratom ▸ hkind) hsr]
                at hrfix
              exact EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj hrfix)
        rw [hbot p rfl hTp hpfix, hbot q hatom.symm hTq hqfix]
  exact M.port_eq_of_same_atom_side_line hpath hacyclic hatom hside hline

/-- Cutting one atom as free lowers every other surviving atom's degree by at
most one, and never raises it. -/
theorem degreeIn_erase_bounds (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (h104 : M.NoTwoOvSegments)
    {S : Finset M.Atom} {b n : M.Atom} (hbn : n ≠ b) (hn : n ∈ S.erase b) :
    M.degreeIn (S.erase b) n ≤ M.degreeIn S n ∧
      M.degreeIn S n ≤ M.degreeIn (S.erase b) n + 1 := by
  have hlaw := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
    (Finset.erase_subset b S) hn
  have hcard := M.card_newlyFixedPortsAt_erase_le_one hpath hacyclic h104
    (S := S) (b := b) hbn
  omega

/-- A cut that misses every maximal ov-segment through an atom leaves that
atom's degree unchanged. -/
theorem degreeIn_erase_eq_of_not_mem_segments (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular) {S : Finset M.Atom}
    {b n : M.Atom} (hn : n ∈ S.erase b)
    (hmiss : ∀ p : M.Port, M.portAtom p = n →
      b ∉ M.segmentAtoms (M.portEdge p)) :
    M.degreeIn (S.erase b) n = M.degreeIn S n := by
  classical
  have hlaw := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
    (Finset.erase_subset b S) hn
  have hempty : M.newlyFixedPortsAt S (S.erase b) n = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨_, _, hbp⟩ := M.mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase hp
    rw [mem_newlyFixedPortsAt] at hp
    exact hmiss p hp.1 hbp
  rw [hempty] at hlaw
  simpa using hlaw

/-! ## The piece cut off as a single atom -/

/-- Cutting one atom as free produces a one-atom molecule whose degree is
exactly the degree that the atom had in the state it was cut from. -/
theorem pieceDegree_singleton (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hreg : M.IsRegular) (S : Finset M.Atom) (n : M.Atom) :
    M.pieceDegree S {n} n = M.degreeIn S n := by
  classical
  have hports : M.nonFixedPiecePortsIn S {n} n = M.nonFixedPortsIn S n := by
    ext p
    rw [mem_nonFixedPiecePortsIn, mem_nonFixedPortsIn]
    refine and_congr_right fun hatom => ?_
    by_cases hS : M.SegmentIntact S (M.portEdge p)
    · by_cases hA : M.SegmentIntact {n} (M.portEdge p)
      · rw [M.piecePortForm_of_inside hS hA, M.portForm_of_intact hS]
      · constructor
        · intro _
          rw [M.portForm_of_intact hS]
          intro hfix
          obtain ⟨c, hc, hcn⟩ := M.exists_removed_atom_of_not_segmentIntact hA
          refine M.edgeForm_ne_fixed_of_two_atoms hpath hreg
            (a := M.portAtom p) (b := c) ?_ hc ?_
            (M.sameMaximalOvSegment_refl _) hfix
          · exact M.portAtom_mem_segmentAtoms p
          · intro hEq
            exact hcn (Finset.mem_singleton.mpr (by rw [← hEq, hatom]))
        · intro _
          exact M.piecePortForm_ne_fixed_of_affected hS hA
    · rw [M.piecePortForm_of_broken hS]
  unfold pieceDegree degreeIn
  rw [hports]

end RawIncidence

end Boltzmann.Molecule
