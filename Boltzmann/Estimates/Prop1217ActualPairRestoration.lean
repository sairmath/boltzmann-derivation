module

public import Boltzmann.Estimates.Prop1217ActualSingletonBadGeometry

/-!
# The original whole-pair port restoration

A real bond of a cut two-atom component occupies the unique ov-segment
between its two atoms. Hence every segment broken on that component is
external to the pair. Restoring the same pair in the full ambient molecule
turns its fixed ends into free ends and gives two degree-four atoms. The
same statement applies to each serial partner of an O fixed port; no
regular-after-fixing target is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem bond_not_dead {M : RawIncidence} (X : M.CutComponent)
    {p : M.Port} (bond : X.portForm p = .bond) : ¬ X.dead (M.portEdge p) := by
  intro dead
  rw [X.portForm_of_dead dead] at bond
  unfold CutComponent.brokenForm at bond
  split at bond
  · cases bond
  · split at bond <;> cases bond

private theorem pair_not_dead (M : RawIncidence) (n n' : M.Atom) (e : M.Edge) :
    ¬ (M.pairPiece n n').dead e := by
  simp [pairPiece, CutComponent.piece, CutComponent.whole, CutComponent.remainderOf,
    SegmentIntact]

private theorem outer_free {M : RawIncidence} (path : M.LinePathWellFormed)
    (full : M.IsFull) (p : M.Port) : CutComponent.outerForm M p = .nonemptyEnd .free := by
  unfold CutComponent.outerForm
  cases form : M.edgeForm (M.portEdge p) with
  | bond => rfl
  | nonemptyEnd status =>
      cases status with
      | free => rfl
      | fixed => exact False.elim ((M.isFull_iff_no_fixedEnd.mp full) _ form)
  | emptyEnd => exact False.elim (M.edgeForm_portEdge_ne_emptyEnd path p form)

/-- The actual pair is restored on the same ambient incidence. Existing
bond ports are retained, and every fixed port of the current component
becomes free in this original whole pair. -/
theorem q1217_actual_pair_restores_fixed_ports
    {M : RawIncidence} (path : M.LinePathWellFormed) (full : M.IsFull)
    (noTwo : M.NoTwoOvSegments) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {X : M.CutComponent} {n n' : M.Atom} (different : n ≠ n')
    (atoms : X.atoms = {n, n'}) (bond : X.BondBetween n n') :
    (M.pairPiece n n').IsFortyFour ∧
    (∀ p : M.Port, X.IsFixedPort p → (M.pairPiece n n').IsFreePort p) ∧
    (∀ p : M.Port, X.IsFixedPort p → (M.pairPiece n n').RegularAfterFixing p) := by
  let Y := M.pairPiece n n'
  have carrier : Y.atoms = X.atoms := atoms.symm
  obtain ⟨pb, qb, pn, qn, pbond, qbond, pSees, qSees⟩ := bond
  have intact : ¬ X.dead (M.portEdge pb) := bond_not_dead X pbond
  have external (p : M.Port) (inside : M.portAtom p ∈ X.atoms)
      (dead : X.dead (M.portEdge p)) : ¬ Y.Continues p := by
    rintro ⟨a, member, distinct, sees⟩
    have aIn : a ∈ X.atoms := carrier ▸ member
    have aPair : M.portAtom p = n ∧ a = n' ∨ M.portAtom p = n' ∧ a = n := by
      rw [atoms, Finset.mem_insert, Finset.mem_singleton] at inside aIn
      rcases inside with h | h <;> rcases aIn with k | k
      · exact False.elim (distinct (k.trans h.symm))
      · exact Or.inl ⟨h, k⟩
      · exact Or.inr ⟨h, k⟩
      · exact False.elim (distinct (k.trans h.symm))
    have both : n ∈ M.segmentAtoms (M.portEdge p) ∧ n' ∈ M.segmentAtoms (M.portEdge p) := by
      rcases aPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨M.portAtom_mem_segmentAtoms p, M.mem_segmentAtoms_of_seesAtom sees⟩
      · exact ⟨M.mem_segmentAtoms_of_seesAtom sees, M.portAtom_mem_segmentAtoms p⟩
    have same := noTwo n n' different _ _ both.1 both.2
      (pn ▸ M.portAtom_mem_segmentAtoms pb) (M.mem_segmentAtoms_of_seesAtom pSees)
    exact intact (X.dead_congr same dead)
  have sameBond (p : M.Port) (continues : X.Continues p) : Y.portForm p = .bond := by
    apply Y.portForm_of_continues (pair_not_dead M n n' _)
    obtain ⟨a, member, distinct, sees⟩ := continues
    exact ⟨a, carrier.symm ▸ member, distinct, sees⟩
  have restore (p : M.Port) (inside : M.portAtom p ∈ X.atoms)
      (dead : X.dead (M.portEdge p)) : Y.IsFreePort p := by
    refine ⟨carrier.symm ▸ inside, ?_⟩
    rw [Y.portForm_of_outer (pair_not_dead M n n' _) (external p inside dead)]
    exact outer_free path full p
  have four (a : M.Atom) : Y.degree a = 4 := by
    have zero : Y.fixedPortsAt a = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p member
      exact CutComponent.portForm_ne_fixed_of_not_dead M full Y
        (pair_not_dead M n n' _) (Finset.mem_filter.mp member).2
    have sum := CutComponent.card_fixedPortsAt_add_degree M top bottom Y a
    rw [zero, Finset.card_empty, Nat.zero_add] at sum
    exact sum
  refine ⟨⟨n, n', different, rfl, ?_, four n, four n'⟩, ?_, ?_⟩
  · exact ⟨pb, qb, pn, qn,
      sameBond pb ⟨n', by rw [atoms]; simp, by simpa [pn] using different.symm, pSees⟩,
      sameBond qb ⟨n, by rw [atoms]; simp, by simpa [qn] using different, qSees⟩,
      pSees, qSees⟩
  · intro p fixed
    exact restore p fixed.1 (CutComponent.dead_of_portForm_eq_fixed M full X fixed.2)
  · intro p fixed isO q serial
    have dead := CutComponent.dead_of_portForm_eq_fixed M full X fixed.2
    have same := M.sameMaximalOvSegment_of_serialPortsAt isO serial
    exact (restore q (serial.1 ▸ fixed.1) (X.dead_congr same dead)).2

end Boltzmann.HardSphere
