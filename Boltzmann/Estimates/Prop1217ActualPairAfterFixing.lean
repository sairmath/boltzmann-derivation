module

public import Boltzmann.Estimates.Prop1217ActualPairRestoration

/-!
# The literal original pair after-fixing shape

The actual Definition12.4 consumer uses Good.IsThirtyThreeAAfterFixing.
Its erased-atom fixed-port set is recovered here directly from the real
component remainder: it differs by exactly the original unique fixed port
at the surviving atom. No target after-fixing shape is a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem fixed_iff {M : RawIncidence} (full : M.IsFull)
    (X : M.CutComponent) (p : M.Port) :
    X.portForm p = .nonemptyEnd .fixed ↔
      X.dead (M.portEdge p) ∧ CutComponent.brokenForm M p = .nonemptyEnd .fixed := by
  constructor
  · intro fixed
    have dead := CutComponent.dead_of_portForm_eq_fixed M full X fixed
    exact ⟨dead, (X.portForm_of_dead dead).symm.trans fixed⟩
  · rintro ⟨dead, form⟩
    exact (X.portForm_of_dead dead).trans form

/-- The same original whole pair has the literal erased-atom degree and
fixed-port side conditions required by the physical Definition12.4 entry. -/
theorem q1217_actual_pair_after_fixing
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (full : M.IsFull) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {X : M.CutComponent} {n n' : M.Atom} (different : n ≠ n')
    (bond : X.BondBetween n n')
    (degree : X.degree n' = 3) (two : (X.remainder {n}).IsTwoAt n')
    {e : M.Port} (owner : M.portAtom e = n') (fixed : X.IsFixedPort e) :
    M.IsThirtyThreeAAfterFixing Finset.univ n n' e := by
  let Z := (CutComponent.remainderOf M (Finset.univ.erase n)).piece {n'}
  have Zdead (p : M.Port) : Z.dead (M.portEdge p) ↔ n ∈ M.segmentAtoms (M.portEdge p) := by
    change ¬ M.segmentAtoms (M.portEdge p) ⊆ Finset.univ.erase n ↔ _
    constructor
    · intro notSubset
      by_contra absent
      apply notSubset
      intro a member
      exact Finset.mem_erase.mpr ⟨fun same => absent (same ▸ member), Finset.mem_univ a⟩
    · intro member subset
      exact (Finset.mem_erase.mp (subset member)).1 rfl
  have remFixed (p : M.Port) :
      (X.remainder {n}).portForm p = .nonemptyEnd .fixed ↔
        X.portForm p = .nonemptyEnd .fixed ∨ Z.portForm p = .nonemptyEnd .fixed := by
    rw [fixed_iff full, fixed_iff full, fixed_iff full, Zdead]
    change (X.dead (M.portEdge p) ∨ ∃ a ∈ ({n} : Finset M.Atom),
      a ∈ M.segmentAtoms (M.portEdge p)) ∧ _ ↔ _
    simp only [Finset.mem_singleton, exists_eq_left]
    tauto
  have rawForm (p : M.Port) (atAtom : M.portAtom p = n') :
      Z.portForm p = M.piecePortForm (Finset.univ.erase n) {n'} p :=
    CutComponent.piece_remainderOf_portForm M path acyclic regular _ _ (by simp [atAtom])
  have lone : X.fixedPortsAt n' = {e} := by
    have sum := CutComponent.card_fixedPortsAt_add_degree M top bottom X n'
    have one : (X.fixedPortsAt n').card = 1 := by omega
    obtain ⟨p, ports⟩ := Finset.card_eq_one.mp one
    have ep : e = p := by
      apply Finset.mem_singleton.mp
      rw [← ports]
      exact Finset.mem_filter.mpr ⟨(M.mem_portsAtAtom _ _).mpr owner, fixed.2⟩
    simpa only [← ep] using ports
  have union : (X.remainder {n}).fixedPortsAt n' =
      insert e (M.fixedPiecePortsAt (Finset.univ.erase n) {n'} n') := by
    ext p
    rw [CutComponent.fixedPortsAt, Finset.mem_filter, M.mem_portsAtAtom,
      Finset.mem_insert, M.mem_fixedPiecePortsAt]
    constructor
    · rintro ⟨atAtom, port⟩
      rcases (remFixed p).mp port with old | new
      · left
        apply Finset.mem_singleton.mp
        rw [← lone]
        exact Finset.mem_filter.mpr ⟨(M.mem_portsAtAtom _ _).mpr atAtom, old⟩
      · exact Or.inr ⟨atAtom, (rawForm p atAtom).symm.trans new⟩
    · rintro (same | ⟨atAtom, new⟩)
      · subst p
        exact ⟨owner, (remFixed e).mpr (Or.inl fixed.2)⟩
      · exact ⟨atAtom, (remFixed p).mpr (Or.inr ((rawForm p atAtom).trans new))⟩
  have external : n ∉ M.segmentAtoms (M.portEdge e) := by
    intro contains
    obtain ⟨p, _q, atN, _atN', pBond, _qBond, sees, _⟩ := bond
    have dead := CutComponent.dead_of_portForm_eq_fixed M full X fixed.2
    have same := noTwo n n' different _ _ contains (owner ▸ M.portAtom_mem_segmentAtoms e)
      (atN ▸ M.portAtom_mem_segmentAtoms p) (M.mem_segmentAtoms_of_seesAtom sees)
    have deadP := X.dead_congr same dead
    rw [X.portForm_of_dead deadP] at pBond
    unfold CutComponent.brokenForm at pBond
    split at pBond
    · cases pBond
    · split at pBond <;> cases pBond
  have notFixed : M.piecePortForm (Finset.univ.erase n) {n'} e ≠ .nonemptyEnd .fixed := by
    intro port
    have dead := CutComponent.dead_of_portForm_eq_fixed M full Z
      ((rawForm e owner).trans port)
    exact external ((Zdead e).mp dead)
  have notMember : e ∉ M.fixedPiecePortsAt (Finset.univ.erase n) {n'} n' :=
    fun member => notFixed ((M.mem_fixedPiecePortsAt _ _ _ _).mp member).2
  have newDegree : M.pieceDegree (Finset.univ.erase n) {n'} n' = 3 := by
    have sum := CutComponent.card_fixedPortsAt_add_degree M top bottom (X.remainder {n}) n'
    rw [union, Finset.card_insert_of_notMem notMember] at sum
    have rawSum := M.pieceDegree_add_card_fixedPiecePortsAt top bottom
      (Finset.univ.erase n) {n'} n'
    have twoDegree := two.1
    omega
  refine ⟨newDegree, notFixed, ?_, ?_⟩
  · intro isC
    simpa only [union] using two.2.1 isC
  · intro isO
    simpa only [union] using two.2.2 isO

end Boltzmann.HardSphere
