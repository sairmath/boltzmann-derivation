module

public import Boltzmann.Molecule.Cutting.Prop1218MainudUpperDegree

/-!
# The genuine upper degree-two singleton in MAINUD

The MONO and fixed-label source conditions exclude every lower neighbour
of a degree-two upper atom. Its removal leaves all lower degrees unchanged
and cannot spoil lower properness. Its singleton has the actual Two shape,
so it contributes neither Four nor 33 and needs no lower repair.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A removed upper atom with no lower ov-neighbour leaves lower degrees
unchanged and preserves the actual lower properness condition. -/
theorem p1218_upper_unrelated_lower_proper
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (proper : M.proposition1218StageThreeOvProper hbond U.state U.lower)
    {p : M.Atom} (hp : p ∈ U.upper)
    (unrelated : ∀ q ∈ U.lower, ¬ M.proposition1218OvAdjacentIn U.state p q) :
    (∀ q ∈ U.lower, M.degreeIn (U.state \ {p}) q = M.degreeIn U.state q) ∧
      M.proposition1218StageThreeOvProper hbond (U.state \ {p}) U.lower := by
  classical
  have degrees : ∀ q ∈ U.lower, M.degreeIn (U.state \ {p}) q = M.degreeIn U.state q := by
    intro q hq
    have different : q ≠ p := fun equal =>
      Finset.disjoint_left.mp U.disjoint_parts (equal.symm ▸ hp) hq
    apply p1218_boundary_degree_eq_of_not_mem path regular (proposition1217_lower_subset_state U)
      (Finset.mem_sdiff.mpr ⟨hq, by simpa using different⟩)
    intro boundary
    obtain ⟨_, b, singleton, near⟩ := (p1218_mem_stageTwoOvBoundary U.state U.lower {p} q).mp boundary
    exact unrelated q hq (((Finset.mem_singleton.mp singleton) ▸ near).symm)
  have lift {a b : M.Atom} (near : M.proposition1218OvAdjacentIn (U.state \ {p}) a b) :
      M.proposition1218OvAdjacentIn U.state a b := near.elim
    (fun parent => Or.inl (p1218_ovParentIn_mono Finset.sdiff_subset parent))
    (fun parent => Or.inr (p1218_ovParentIn_mono Finset.sdiff_subset parent))
  refine ⟨degrees, proper.1, ?_, ?_⟩
  · intro q hq
    rw [degrees q hq]
    exact proper.2.1 q hq
  · intro a ha b hb aThree bThree near
    apply proper.2.2 a ha b hb ((degrees a ha).symm.trans aThree) ((degrees b hb).symm.trans bThree)
    rcases near with equal | direct | ⟨c, hc, first, last⟩
    · exact Or.inl equal
    · exact Or.inr (Or.inl (lift direct))
    · exact Or.inr (Or.inr ⟨c, hc, lift first, lift last⟩)

/-- A degree-two upper choice under the actual local MONO conditions
constructs one original Two singleton Run. It has no lower neighbour or
lower loss, retains lower properness, and removes exactly this upper atom. -/
theorem p1218_mainud_upper_two_run
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {origin current : M.proposition1217UD}
    (source : current.state ⊆ origin.state)
    (upper : current.upper ⊆ origin.upper) (lower : current.lower ⊆ origin.lower)
    (noReverse : ∀ a ∈ origin.lower, ∀ b ∈ origin.upper, ¬ M.Parent a b)
    (proper : M.proposition1218StageThreeOvProper hbond current.state current.lower)
    {F : Finset M.Atom}
    (avoid : ∀ a ∈ F, a ∉ M.proposition1218MainudX0 origin ∪ M.proposition1218MainudX1 origin)
    (noBottom : M.NoCBottomFixedEndIn current.state F)
    (noTop : M.NoCTopFixedEndIn current.state (current.upper \ F))
    {p : M.Atom} (hp : p ∈ current.upper) (two : M.degreeIn current.state p = 2) :
    ∃ P : M.proposition1217Run, P.start = current.state ∧
      P.steps = [(current.state, {p})] ∧ P.remaining = current.state \ {p} ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2) ∧ P.fourCount = 0 ∧
      P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) = 0 ∧
      (∀ q ∈ current.lower, M.degreeIn P.remaining q = M.degreeIn current.state q) ∧
      current.lower ∩ P.remaining = current.lower ∧
      M.proposition1218StageThreeOvProper hbond P.remaining current.lower ∧
      current.upper ∩ P.remaining = current.upper \ {p} ∧
      (current.upper ∩ P.remaining).card < current.upper.card := by
  classical
  have unrelated : ∀ q ∈ current.lower, ¬ M.proposition1218OvAdjacentIn current.state p q := by
    intro q hq near
    have bound := p1218_mainud_upper_lower_neighbour_degree_ge_three path acyclic regular noTwo
      top bottom source upper lower noReverse avoid noTop hp hq near
    omega
  obtain ⟨degrees, finalProper⟩ := p1218_upper_unrelated_lower_proper path regular proper hp unrelated
  have pState := proposition1217_upper_subset_state current hp
  have shape : M.PieceIsTwo current.state {p} := by
    refine ⟨p, rfl, M.pieceIsTwoAt_of_degreeIn_two path acyclic regular pState two ?_⟩
    intro kind
    by_cases inFocus : p ∈ F
    · refine ⟨.top, ?_⟩
      intro port owner fixed
      cases side : M.portSide port with
      | top => rfl
      | bottom => exact False.elim (noBottom port (owner.symm ▸ inFocus) (by rwa [owner]) side fixed)
    · refine ⟨.bottom, ?_⟩
      intro port owner fixed
      cases side : M.portSide port with
      | bottom => rfl
      | top => exact False.elim (noTop port
          (Finset.mem_sdiff.mpr ⟨owner.symm ▸ hp, fun member => inFocus (owner ▸ member)⟩)
          (by rwa [owner]) side fixed)
  let P : M.proposition1217Run := {
    start := current.state
    steps := [(current.state, {p})]
    piece_subset := by simpa only [List.mem_singleton, forall_eq] using Finset.singleton_subset_iff.mpr pState
    elementary := by simpa only [List.mem_singleton, forall_eq] using M.pieceIsElementary_of_pieceIsTwo shape
    chain := by simp
    head := by simp }
  have shapes : ∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 := by
    intro sa member
    have same := List.mem_singleton.mp member
    subst sa
    exact shape
  have notPair : ¬ M.PieceIsThirtyThree current.state {p} := by
    intro pair
    have twoAtoms := M.card_eq_two_of_pieceIsThirtyThree pair
    simp only [Finset.card_singleton] at twoAtoms
    omega
  have lowerRemaining : current.lower ∩ P.remaining = current.lower := by
    apply Finset.inter_eq_left.mpr
    intro q hq
    exact Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state current hq, fun singleton =>
      Finset.disjoint_left.mp current.disjoint_parts ((Finset.mem_singleton.mp singleton).symm ▸ hp) hq⟩
  have upperRemaining : current.upper ∩ P.remaining = current.upper \ {p} := by
    change current.upper ∩ (current.state \ {p}) = _
    ext q
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩,
      fun h => ⟨h.1, proposition1217_upper_subset_state current h.1, h.2⟩⟩
  refine ⟨P, rfl, rfl, rfl, shapes, p1218_run_fourCount_eq_zero_of_two P shapes,
    ?_, degrees, lowerRemaining, finalProper, upperRemaining, ?_⟩
  · simp [P, notPair]
  · rw [upperRemaining]
    have size := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hp)
    simp only [Finset.card_singleton] at size
    omega

end Boltzmann.Molecule.RawIncidence
