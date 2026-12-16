module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveCleanupReflection
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOvInsert
public import Boltzmann.Molecule.Cutting.DegThree

/-!
# Stage 5's original X1 component count survives the O-atoms

At a degree-three O-atom all live ports belong to the same maximal
ov-segment. Its neighbors therefore lie in a single existing restricted
ov-component. Inserting such atoms cannot decrease that component count.
Restricting the surviving state cannot create an intact segment either.
These two facts apply to the same actual upper cleanup of Stage 5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem o_three_live_ports_same_segment
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {a : M.Atom} (member : a ∈ S)
    (kind : M.atomKind a = .O) (degree : M.degreeIn S a = 3)
    {p q : M.Port} (pOwner : M.portAtom p = a) (qOwner : M.portAtom q = a)
    (pLive : M.LivePortIn S p) (qLive : M.LivePortIn S q) :
    M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) := by
  have localC (isC : M.atomKind a = .C) : False := by rw [kind] at isC; cases isC
  by_cases sameSide : M.portSide p = M.portSide q
  · have equal := M.livePortIn_unique_on_side path regular top bottom member degree
      (fun isC => False.elim (localC isC)) pOwner rfl pLive qOwner sameSide.symm qLive
    rw [equal]
    exact M.sameMaximalOvSegment_refl _
  · obtain ⟨r, serial⟩ := M.exists_serialPartner path p
    have rOwner : M.portAtom r = a := serial.1.symm.trans pOwner
    have same := M.sameMaximalOvSegment_of_serialPortsAt (pOwner ▸ kind) serial
    have rSide : M.portSide r = M.portSide q := Side.eq_of_ne_of_ne serial.2.1 sameSide
    have rLive : M.LivePortIn S r := by
      obtain ⟨intact, b, onSegment, distinct⟩ := pLive
      refine ⟨(M.segmentIntact_congr S same).mp intact, b, ?_, ?_⟩
      · rw [← M.segmentAtoms_congr same]
        exact onSegment
      · simpa only [serial.1] using distinct
    have equal := M.livePortIn_unique_on_side path regular top bottom member degree
      (fun isC => False.elim (localC isC)) rOwner rSide rLive qOwner rfl qLive
    exact equal ▸ same

/-- Any two distinct current ov-neighbors of a degree-three O-atom are
already directly ov-adjacent on its single live maximal segment. -/
theorem p1218_stageFive_o_three_neighbors
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {a x y : M.Atom} (member : a ∈ S)
    (kind : M.atomKind a = .O) (degree : M.degreeIn S a = 3)
    (first : M.proposition1218OvAdjacentIn S a x)
    (second : M.proposition1218OvAdjacentIn S a y) (different : x ≠ y) :
    M.proposition1218OvAdjacentIn S x y := by
  have distinct {b : M.Atom} (adjacent : M.proposition1218OvAdjacentIn S a b) : b ≠ a := by
    rcases adjacent with ⟨_, _, _, _, ne, _⟩ | ⟨_, _, _, _, ne, _⟩
    · exact ne
    · exact ne.symm
  obtain ⟨p, pOwner, ip, xp⟩ := M.exists_port_facing_of_ovAdjacentIn first
  obtain ⟨q, qOwner, iq, yq⟩ := M.exists_port_facing_of_ovAdjacentIn second
  have same := o_three_live_ports_same_segment path regular top bottom member kind degree pOwner qOwner
    ⟨ip, x, xp, by simpa only [pOwner] using distinct first⟩
    ⟨iq, y, yq, by simpa only [qOwner] using distinct second⟩
  have yp : y ∈ M.segmentAtoms (M.portEdge p) := by
    rw [M.segmentAtoms_congr same]
    exact yq
  exact M.ovParentIn_or_of_common_segment path ip xp yp different

/-- A degree-three O-atom touches at most one original restricted
ov-component, for any carrier in the same state. -/
theorem p1218_stageFive_o_three_touching_le_one
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (S A : Finset M.Atom) {q : M.Atom} (member : q ∈ S)
    (kind : M.atomKind q = .O) (degree : M.degreeIn S q = 3) :
    (M.proposition1218OvTouchingComponents S A q).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro c hc d hd
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
  by_cases equal : a.1 = b.1
  · exact congrArg (M.proposition1218AtomOvComponent S A) (Subtype.ext equal)
  · apply (M.proposition1218_atomOvComponent_eq_iff S A a b).mpr
    exact Relation.EqvGen.rel _ _ (p1218_stageFive_o_three_neighbors path regular top bottom
      member kind degree (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 equal)

/-- Adding degree-three O-atoms cannot decrease the actual restricted
ov-component count. No component monotonicity under general inclusion is used. -/
theorem p1218_stageFive_ovComponentNumber_union_O
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (S A B : Finset M.Atom)
    (atoms : ∀ q ∈ B, q ∈ S ∧ M.atomKind q = .O ∧ M.degreeIn S q = 3) :
    M.proposition1218OvComponentNumber S A ≤ M.proposition1218OvComponentNumber S (A ∪ B) := by
  classical
  revert atoms
  induction B using Finset.induction_on with
  | empty => intro _; simp
  | @insert q B _ ih =>
      intro atoms
      have previous := ih (fun a ha => atoms a (Finset.mem_insert_of_mem ha))
      have qProperties := atoms q (Finset.mem_insert_self _ _)
      have insertBound : M.proposition1218OvComponentNumber S (A ∪ B) ≤
          M.proposition1218OvComponentNumber S (insert q (A ∪ B)) := by
        by_cases present : q ∈ A ∪ B
        · rw [Finset.insert_eq_of_mem present]
        · have bound := p1218_ovComponentNumber_insert_le_touching S (A ∪ B) q present
          have touch := p1218_stageFive_o_three_touching_le_one path regular top bottom S (A ∪ B)
            qProperties.1 qProperties.2.1 qProperties.2.2
          omega
      simpa only [Finset.union_insert] using previous.trans insertBound

/-- Deleting atoms from the ambient state only removes intact adjacency
relations on a fixed selected carrier, so its component count cannot fall. -/
theorem p1218_ovComponentNumber_state_antitone
    {S T : Finset M.Atom} (inside : T ⊆ S) (A : Finset M.Atom) :
    M.proposition1218OvComponentNumber S A ≤ M.proposition1218OvComponentNumber T A := by
  classical
  have paths {a b : M.AtomIn A} (same : M.proposition1218SameOvComponentWithin T A a b) :
      M.proposition1218SameOvComponentWithin S A a b := by
    induction same with
    | rel x y edge =>
        apply Relation.EqvGen.rel
        rcases edge with ⟨p, owner, side, intact, different, sees⟩ | ⟨p, owner, side, intact, different, sees⟩
        · exact Or.inl ⟨p, owner, side, intact.mono inside, different, sees⟩
        · exact Or.inr ⟨p, owner, side, intact.mono inside, different, sees⟩
    | refl x => exact Relation.EqvGen.refl x
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  let map : M.proposition1218OvComponent T A → M.proposition1218OvComponent S A :=
    Quotient.map id (fun _ _ same => paths same)
  have onto : Function.Surjective map := by
    intro c
    obtain ⟨a, rfl⟩ := Quotient.exists_rep c
    exact ⟨M.proposition1218AtomOvComponent T A a, rfl⟩
  exact Nat.card_le_card_of_surjective map onto

/-- One source-generated Stage 5 upper cleanup preserves at least the
original X1 ov-component count among all its final degree-three atoms,
including O-atoms. The same Run retains both exact C-atom classifications. -/
theorem p1218_stageFive_upper_cleanup_components
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (U : M.proposition1217UD)
    (originalNoTwo : ∀ a ∈ U.upper, M.degreeIn U.state a ≠ 2)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper) :
    ∃ (cuts : List M.Atom) (R : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun U.upper U.upper cuts R.remaining ∧
      cuts.Nodup ∧ R.start = U.state \ U.lower ∧ R.remaining = U.upper \ cuts.toFinset ∧
      R.steps = M.proposition1218DegreeTwoSteps U.upper cuts ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2) ∧ R.fourCount = 0 ∧
      M.NoCTopFixedEndIn R.remaining R.remaining ∧
      (∀ a ∈ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      M.proposition1218MainudX0 U = cuts.toFinset.filter (fun a => M.atomKind a = .C) ∧
      M.proposition1218MainudX1 U = R.remaining.filter
        (fun a => M.atomKind a = .C ∧ M.degreeIn R.remaining a = 3) ∧
      M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) ≤
        M.proposition1218OvComponentNumber R.remaining
          (R.remaining.filter (fun a => M.degreeIn R.remaining a = 3)) := by
  classical
  obtain ⟨cuts, R, trace, nodup, start, remaining, steps, shapes, four, noTopFinal,
    terminal, x0, x1⟩ := p1218_stageFive_upper_cleanup_classification path acyclic regular top bottom U
      originalNoTwo noReverse noTop
  let O := R.remaining.filter fun a => M.atomKind a = .O ∧ M.degreeIn R.remaining a = 3
  have union : M.proposition1218MainudX1 U ∪ O =
      R.remaining.filter (fun a => M.degreeIn R.remaining a = 3) := by
    rw [x1]
    ext a
    simp only [O, Finset.mem_union, Finset.mem_filter]
    cases M.atomKind a <;> simp
  have stateBound := p1218_ovComponentNumber_state_antitone
    (trace.remaining_subset.trans (proposition1217_upper_subset_state U)) (M.proposition1218MainudX1 U)
  have added := p1218_stageFive_ovComponentNumber_union_O path regular top bottom R.remaining
    (M.proposition1218MainudX1 U) O (fun _ member => Finset.mem_filter.mp member)
  rw [union] at added
  exact ⟨cuts, R, trace, nodup, start, remaining, steps, shapes, four, noTopFinal,
    terminal, x0, x1, stateBound.trans added⟩

end Boltzmann.Molecule.RawIncidence
