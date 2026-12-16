module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoPhaseInvariant
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFirstShapes
public import Boltzmann.Molecule.Cutting.Option1Run

/-!
# Shapes during the fixed-focus lower phase

The current lower carrier is read in the whole state. Its fixed focus has
no C-top fixed end, while the lower complement has no C-bottom fixed end.
These local conditions give the singleton shapes. Parent closure and the
lowest-focus rule give the facing-side condition for either direction of
a pair. No old ambient DOWN invariant or detached molecule is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

theorem p1218_phase_fixed_sides {S L F : Finset M.Atom}
    (inv : M.proposition1218StageTwoPhaseInvariant S L F)
    {n : M.Atom} (hn : n ∈ L) (kind : M.atomKind n = .C) :
    ∃ side : Side, ∀ p : M.Port, M.portAtom p = n →
      M.portForm S p = .nonemptyEnd .fixed → M.portSide p = side := by
  classical
  by_cases focus : n ∈ F
  · refine ⟨.bottom, fun p atom fixed => ?_⟩
    cases side : M.portSide p with
    | bottom => rfl
    | top => exact False.elim (inv.noTop p (atom ▸ focus) (atom ▸ kind) side fixed)
  · refine ⟨.top, fun p atom fixed => ?_⟩
    cases side : M.portSide p with
    | top => rfl
    | bottom =>
        exact False.elim (inv.noBottom p
          (atom ▸ Finset.mem_sdiff.mpr ⟨hn, focus⟩) (atom ▸ kind) side fixed)

/-- The exact `{2}` shape uses only the current local fixed-end conditions. -/
theorem p1218_phase_singleton_two
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) {S L F : Finset M.Atom}
    (inv : M.proposition1218StageTwoPhaseInvariant S L F)
    {n : M.Atom} (hn : n ∈ L) (degree : M.degreeIn S n = 2) :
    M.PieceIsTwo S {n} := by
  refine ⟨n, rfl, M.pieceIsTwoAt_of_degreeIn_two hpath hacyclic hreg
    (inv.lower_subset hn) degree ?_⟩
  exact p1218_phase_fixed_sides inv hn

theorem p1218_phase_two_le_degree
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S L F : Finset M.Atom}
    (inv : M.proposition1218StageTwoPhaseInvariant S L F)
    {n : M.Atom} (hn : n ∈ L) : 2 ≤ M.degreeIn S n := by
  classical
  by_cases focus : n ∈ F
  · cases kind : M.atomKind n with
    | C =>
        have subset : M.fixedPortsIn S n ⊆ M.bottomPortsAt n := by
          intro p hp
          obtain ⟨atom, fixed⟩ := (M.mem_fixedPortsIn S n p).mp hp
          refine (M.mem_bottomPortsAt n p).mpr ⟨atom, ?_⟩
          cases side : M.portSide p with
          | bottom => rfl
          | top =>
              exact False.elim (inv.noTop p (atom ▸ focus) (atom ▸ kind) side fixed)
        have bound := Finset.card_le_card subset
        rw [M.card_bottomPortsAt hbottom n] at bound
        have total := M.degreeIn_add_card_fixedPortsIn htop hbottom S n
        omega
    | O =>
        have noBottom : M.NoCBottomFixedEndIn S {n} := by
          intro p hp hC
          have atom : M.portAtom p = n := Finset.mem_singleton.mp hp
          rw [atom, kind] at hC
          exact AtomKind.noConfusion hC
        exact M.opt1_two_le_degreeIn hpath hacyclic hreg htop hbottom
          (inv.lower_subset hn) (Finset.mem_singleton_self n) noBottom
  · exact M.opt1_two_le_degreeIn hpath hacyclic hreg htop hbottom
      (inv.lower_subset hn) (Finset.mem_sdiff.mpr ⟨hn, focus⟩) inv.noBottom

theorem p1218_phase_singleton_shape
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S L F : Finset M.Atom}
    (inv : M.proposition1218StageTwoPhaseInvariant S L F)
    {n : M.Atom} (hn : n ∈ L) :
    M.PieceIsTwo S {n} ∨ M.PieceIsThree S {n} ∨ M.PieceIsFour S {n} := by
  have lower := p1218_phase_two_le_degree hpath hacyclic hreg htop hbottom inv hn
  have upper := M.degreeIn_add_card_fixedPortsIn htop hbottom S n
  rcases Nat.lt_or_ge (M.degreeIn S n) 3 with h3 | h3
  · exact Or.inl (p1218_phase_singleton_two hpath hacyclic hreg inv hn (by omega))
  · rcases Nat.lt_or_ge (M.degreeIn S n) 4 with h4 | h4
    · exact Or.inr (Or.inl (M.pieceIsThree_of_degreeIn_eq_three hpath hreg (by omega)))
    · exact Or.inr (Or.inr (M.pieceIsFour_of_degreeIn_eq_four hpath hreg (by omega)))

/-- Both orientations of a phase pair are `{33A}` in the current whole state. -/
theorem p1218_phase_pair_shape
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hNoTwo : M.NoTwoOvSegments)
    {S L F : Finset M.Atom} (inv : M.proposition1218StageTwoPhaseInvariant S L F)
    {m k : M.Atom} (lowest : M.IsLowestIn F m)
    (hdegm : M.degreeIn S m = 3) (hk : k ∈ L) (hkm : k ≠ m)
    (hdegk : M.degreeIn S k = 3)
    (hov : M.OvParentIn S k m ∨ M.OvParentIn S m k) :
    M.PieceIsThirtyThreeA S {m, k} := by
  classical
  have hmmem : m ∈ ({m, k} : Finset M.Atom) := by simp
  have hkmem : k ∈ ({m, k} : Finset M.Atom) := by simp
  obtain ⟨q, hqatom, hqintact, hqne, hqsees, p, hpatom, hpsame, hpsees,
      hkside⟩ :
      ∃ q : M.Port, M.portAtom q = k ∧
        M.SegmentIntact S (M.portEdge q) ∧ m ≠ k ∧ M.SeesAtom q m ∧
        ∃ p : M.Port, M.portAtom p = m ∧
          M.SameMaximalOvSegment (M.portEdge q) (M.portEdge p) ∧
          M.SeesAtom p k ∧
          (M.atomKind k = .C → ∀ z : M.Port, M.portAtom z = k →
            M.portForm S z = .nonemptyEnd .fixed → M.portSide z = M.portSide q) := by
    rcases hov with parent | child
    · have kFocus := inv.closed m lowest.1 k hk parent
      obtain ⟨q, hqatom, hqside, hqintact, hqne, hqsees⟩ := parent
      obtain ⟨p, hpatom, _, hpsame, hpsees⟩ :=
        M.exists_top_port_of_seesAtom_bottom hqside hqsees
      refine ⟨q, hqatom, hqintact, hqne, hqsees, p, hpatom, hpsame,
        by rw [← hqatom]; exact hpsees, ?_⟩
      intro kind z atom fixed
      rw [hqside]
      cases side : M.portSide z with
      | bottom => rfl
      | top =>
          exact False.elim (inv.noTop z (atom ▸ kFocus) (atom ▸ kind) side fixed)
    · have kOutside : k ∉ F := fun kFocus => lowest.2 k kFocus
        (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn child))
      obtain ⟨p, hpatom, hpside, hpintact, hpne, hpsees⟩ := child
      obtain ⟨q, hqatom, hqside, hqsame, hqsees⟩ :=
        M.exists_top_port_of_seesAtom_bottom hpside hpsees
      refine ⟨q, hqatom, (M.segmentIntact_congr S hqsame).mp hpintact,
        Ne.symm hpne, by rw [← hpatom]; exact hqsees, p, hpatom,
        M.sameMaximalOvSegment_symm hqsame, hpsees, ?_⟩
      intro kind z atom fixed
      rw [hqside]
      cases side : M.portSide z with
      | top => rfl
      | bottom =>
          exact False.elim (inv.noBottom z
            (atom ▸ Finset.mem_sdiff.mpr ⟨hk, kOutside⟩) (atom ▸ kind) side fixed)
  have hpintact : M.SegmentIntact S (M.portEdge p) :=
    (M.segmentIntact_congr S hpsame).mp hqintact
  have hbond : M.PieceBondBetween S {m, k} m k := by
    refine ⟨p, q, hpatom, hqatom, ?_, ?_, hpsees, hqsees⟩
    · exact M.piecePortForm_eq_bond_of_seesAtom hpath hpintact hkmem
        (by rw [hpatom]; exact Ne.symm hqne) hpsees
    · exact M.piecePortForm_eq_bond_of_seesAtom hpath hqintact hmmem
        (by rw [hqatom]; exact hqne) hqsees
  have hthirty : M.PieceIsThirtyThree S {m, k} := by
    refine ⟨m, k, Ne.symm hkm, rfl, hbond, ?_, ?_⟩
    · rw [M.pieceDegree_eq_degreeIn hpath hreg hmmem]; exact hdegm
    · rw [M.pieceDegree_eq_degreeIn hpath hreg hkmem]; exact hdegk
  refine ⟨hthirty, m, k, Ne.symm hkm, rfl, ?_⟩
  have hkerase : k ∈ S.erase m := Finset.mem_erase.mpr ⟨hkm, inv.lower_subset hk⟩
  obtain ⟨r, _, hrmem, _, hrC⟩ :=
    M.exists_mem_newlyFixedPortsAt_of_live hpath hreg (T := S.erase m)
      hqatom hqintact (M.mem_segmentAtoms_of_seesAtom hqsees) hqne (by simp)
  have hcard : (M.newlyFixedPortsAt S (S.erase m) k).card ≤ 1 :=
    M.card_newlyFixedPortsAt_erase_le_one hpath hacyclic hNoTwo hkm
  have hlaw := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
    (Finset.erase_subset m S) hkerase
  have hpos : 1 ≤ (M.newlyFixedPortsAt S (S.erase m) k).card :=
    Finset.card_pos.mpr ⟨r, hrmem⟩
  have hdeg2 : M.degreeIn (S.erase m) k = 2 := by omega
  refine M.pieceIsTwoAt_of_degreeIn_two hpath hacyclic hreg hkerase hdeg2 ?_
  intro kind
  refine ⟨M.portSide q, fun z atom fixed => ?_⟩
  by_cases old : M.portForm S z = .nonemptyEnd .fixed
  · exact hkside kind z atom old
  · have member : z ∈ M.newlyFixedPortsAt S (S.erase m) k :=
      (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨atom, old, fixed⟩
    have equal : z = r := Finset.card_le_one.mp hcard z member r hrmem
    rw [equal, hrC kind]

end Boltzmann.Molecule.RawIncidence
