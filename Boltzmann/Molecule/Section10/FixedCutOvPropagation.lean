module

public import Boltzmann.Molecule.Cutting.ToyPlusInvariant

/-!
# Remark 10.6: fixed ends propagate along every broken ov-segment

Locked source: arXiv:2408.07818v3, printed pages 98--99, with the cutting
rule in Definition 8.3(2b) and Remark 8.6. These statements use the existing
`portForm S` of the actual fixed remainder. They allow O-atoms: if the
incident port is the free top half of a broken serial pair, its bottom
serial partner supplies the fixed end. No C-only cut realization is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Every atom on a broken maximal ov-segment receives a fixed port on that
same segment, including an O-atom whose given port is the free top half. -/
theorem section10_fixedPort_of_broken_segment (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {S : Finset M.Atom} {e : M.Edge}
    (hbroken : ¬ M.SegmentIntact S e) {a : M.Atom}
    (ha : a ∈ M.segmentAtoms e) :
    ∃ p : M.Port, M.portAtom p = a ∧
      M.SameMaximalOvSegment e (M.portEdge p) ∧
      M.portForm S p = .nonemptyEnd .fixed := by
  obtain ⟨p, hpa, hep⟩ := (M.mem_segmentAtoms e a).mp ha
  have hpbroken : ¬ M.SegmentIntact S (M.portEdge p) :=
    fun hp => hbroken ((M.segmentIntact_congr S hep).mpr hp)
  cases hk : M.atomKind a with
  | C =>
      exact ⟨p, hpa, hep, M.portForm_of_broken_cAtom hpbroken (hpa ▸ hk)⟩
  | O =>
      cases hs : M.portSide p with
      | bottom =>
          exact ⟨p, hpa, hep,
            M.portForm_of_broken_oAtom_bottom hpbroken (hpa ▸ hk) hs⟩
      | top =>
          obtain ⟨q, hserial⟩ := M.exists_serialPartner hpath p
          have hqside : M.portSide q = .bottom := by
            cases hq : M.portSide q with
            | top => exact False.elim (hserial.2.1 (hs.trans hq.symm))
            | bottom => rfl
          have hpq := M.sameMaximalOvSegment_of_serialPortsAt (hpa ▸ hk) hserial
          have heq := hep.trans hpq
          have hqbroken : ¬ M.SegmentIntact S (M.portEdge q) :=
            fun hq => hbroken ((M.segmentIntact_congr S heq).mpr hq)
          have hqa : M.portAtom q = a := hserial.1.symm.trans hpa
          exact ⟨q, hqa, heq,
            M.portForm_of_broken_oAtom_bottom hqbroken (hqa ▸ hk) hqside⟩

/-- A full atom in the fixed remainder cannot meet a broken ov-segment. -/
theorem section10_segmentIntact_of_degree_four (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom} {a : M.Atom}
    (hfour : M.degreeIn S a = 4) {e : M.Edge} (ha : a ∈ M.segmentAtoms e) :
    M.SegmentIntact S e := by
  by_contra hbroken
  obtain ⟨p, hpa, _, hp⟩ := M.section10_fixedPort_of_broken_segment hpath hbroken ha
  exact M.toy_port_ne_fixed_of_degree_four htop hbottom hfour hpa hp

/-- The original form at every port of a full residual atom is unchanged. -/
theorem section10_full_atom_portForm_original (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom} {a : M.Atom}
    (hfour : M.degreeIn S a = 4) {p : M.Port} (hpa : M.portAtom p = a) :
    M.portForm S p = M.edgeForm (M.portEdge p) := by
  apply M.portForm_of_intact
  apply M.section10_segmentIntact_of_degree_four hpath htop hbottom hfour
  exact hpa ▸ M.portAtom_mem_segmentAtoms p

/-- Fullness of a residual atom implies fullness of the same original atom. -/
theorem section10_degree_four_original (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom} {a : M.Atom}
    (hfour : M.degreeIn S a = 4) : M.degreeIn Finset.univ a = 4 := by
  have heq : M.nonFixedPortsIn Finset.univ a = M.nonFixedPortsIn S a := by
    ext p
    simp only [mem_nonFixedPortsIn, portForm_univ]
    constructor
    · rintro ⟨hpa, hp⟩
      exact ⟨hpa, by rw [M.section10_full_atom_portForm_original hpath htop hbottom hfour hpa]; exact hp⟩
    · rintro ⟨hpa, hp⟩
      exact ⟨hpa, by rw [← M.section10_full_atom_portForm_original hpath htop hbottom hfour hpa]; exact hp⟩
  simpa only [degreeIn, heq] using hfour

/-- Exact bond-form reader for the fixed remainder: an original bond port
survives as a bond exactly when its entire maximal ov-segment survives. -/
theorem section10_portForm_bond_iff (M : RawIncidence)
    {S : Finset M.Atom} {p : M.Port} :
    M.portForm S p = .bond ↔
      M.SegmentIntact S (M.portEdge p) ∧ M.edgeForm (M.portEdge p) = .bond := by
  constructor
  · intro hp
    have hi : M.SegmentIntact S (M.portEdge p) := by
      by_contra hn
      rcases M.portForm_of_broken hn with hf | hf <;> rw [hp] at hf <;> cases hf
    exact ⟨hi, by rw [← M.portForm_of_intact hi]; exact hp⟩
  · rintro ⟨hi, hb⟩
    exact (M.portForm_of_intact hi).trans hb

/-- An original empty edge has no atoms anywhere on its maximal ov-segment.
In particular, atom cuts cannot break that segment. -/
theorem section10_segmentAtoms_empty_of_emptyEnd (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {e : M.Edge} (he : M.edgeForm e = .emptyEnd) :
    M.segmentAtoms e = ∅ := by
  classical
  have hclass : ∀ f : M.Edge, M.SameMaximalOvSegment e f → f = e := by
    intro f hf
    induction hf with
    | refl => rfl
    | tail _ hstep ih =>
        subst ih
        rcases hstep with ⟨o, _, hs⟩ | ⟨o, _, hs⟩
        · exact False.elim (hpath.not_edgeAtAtomOnSide_of_emptyEnd he o .bottom hs.1)
        · exact False.elim (hpath.not_edgeAtAtomOnSide_of_emptyEnd he o .top hs.2.1)
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨p, hpa, hep⟩ := (M.mem_segmentAtoms e a).mp ha
  exact hpath.not_edgeAtAtomOnSide_of_emptyEnd he a (M.portSide p)
    ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpa, rfl, hclass _ hep⟩)

/-- Every original empty edge is intact for every surviving atom set.
Definition 8.3 assigns these intact, port-free edges to the free output. -/
theorem section10_emptyEnd_segmentIntact (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {e : M.Edge} (he : M.edgeForm e = .emptyEnd)
    (S : Finset M.Atom) : M.SegmentIntact S e := by
  unfold SegmentIntact
  rw [M.section10_segmentAtoms_empty_of_emptyEnd hpath he]
  exact Finset.empty_subset S

/-- A surviving port never becomes an empty end: new cut ends are
nonempty, and an original empty edge cannot carry a port. -/
theorem section10_portForm_ne_emptyEnd (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (S : Finset M.Atom) (p : M.Port) :
    M.portForm S p ≠ .emptyEnd := by
  intro hp
  by_cases hi : M.SegmentIntact S (M.portEdge p)
  · rw [M.portForm_of_intact hi] at hp
    exact hpath.not_edgeAtAtomOnSide_of_emptyEnd hp (M.portAtom p) (M.portSide p)
      ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, rfl, rfl⟩)
  · rcases M.portForm_of_broken hi with hf | hf <;> rw [hp] at hf <;> cases hf

end Boltzmann.Molecule.RawIncidence
