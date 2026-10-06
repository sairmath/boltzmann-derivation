module

public import Boltzmann.Molecule.Cutting.Prop1218MainudLocalCycle

/-!
# The actual highest-focus cycle preserves MAINUD MONO and strictly advances

The source two-connection condition is preserved by genuine state/layer
restriction. The degree-complete local producer then constructs a Run at a
highest remaining atom of the frozen live focus. Its exact upper endpoint
proves that only this upper atom and original lower atoms were removed,
supplying the input to the source MONO theorem rather than assuming it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The literal source upper two-connection set is monotone under actual
restriction of the whole state and both carriers. No orientation or count
certificate is required to transport these original segment witnesses. -/
theorem p1218_sourceUpperTwoConnections_mono
    {origin current : M.proposition1217UD}
    (state : current.state ⊆ origin.state)
    (upper : current.upper ⊆ origin.upper) (lower : current.lower ⊆ origin.lower) :
    M.proposition1218SourceUpperTwoConnections current ⊆
      M.proposition1218SourceUpperTwoConnections origin := by
  classical
  intro a member
  obtain ⟨ha, e, f, lines, b, hb, c, hc, different, he, hf, hae, hbe, haf, hcf⟩ :=
    (Finset.mem_filter.mp member).2
  exact Finset.mem_filter.mpr ⟨upper ha, upper ha, e, f, lines, b, lower hb, c, lower hc,
    different, he.mono state, hf.mono state, hae, hbe, haf, hcf⟩

/-- At any actual highest remaining frozen-focus atom, source MONO and
lower properness construct the original complete local cycle and prove
its new MONO geometry. Its live focus loses exactly the selected atom. -/
theorem p1218_mainud_highest_cycle_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {origin base : M.proposition1217UD}
    (source : base.state ⊆ origin.state)
    (upper : base.upper ⊆ origin.upper) (lower : base.lower ⊆ origin.lower)
    (noReverse : ∀ a ∈ origin.lower, ∀ b ∈ origin.upper, ¬ M.Parent a b)
    (none : M.proposition1218SourceUpperTwoConnections origin = ∅)
    {S : Finset M.Atom} (inside : S ⊆ base.state) {n p : M.Atom}
    (highest : M.IsHighestIn (M.proposition1218MainudFocus base n ∩ S) p)
    (proper : M.proposition1218StageThreeOvProper hbond S (base.lower ∩ S))
    (avoid : ∀ a ∈ M.proposition1218MainudFocus base n \ {n},
      a ∉ M.proposition1218MainudX0 origin ∪ M.proposition1218MainudX1 origin)
    (noBottom : M.NoCBottomFixedEndIn S ((M.proposition1218MainudFocus base n \ {n}) ∩ S))
    (noTop : M.NoCTopFixedEndIn S ((base.upper \ (M.proposition1218MainudFocus base n \ {n})) ∩ S)) :
    ∃ P : M.proposition1217Run, P.start = S ∧
      M.proposition1218MainudLocalCycle hbond (base.restrict S inside) p P.steps P.remaining ∧
      P.remaining ⊆ S ∧
      M.proposition1218StageThreeOvProper hbond P.remaining (base.lower ∩ P.remaining) ∧
      M.NoCBottomFixedEndIn P.remaining ((M.proposition1218MainudFocus base n \ {n}) ∩ P.remaining) ∧
      M.NoCTopFixedEndIn P.remaining
        ((base.upper \ (M.proposition1218MainudFocus base n \ {n})) ∩ P.remaining) ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
      P.fourCount ≤ (if M.degreeIn S p = 4 then 1 else 0) ∧
      (∀ sa ∈ P.steps, ∀ q ∈ base.lower ∩ sa.1,
        M.degreeIn sa.1 q = 3 ∨ M.degreeIn sa.1 q = 4) ∧
      (base.lower ∩ S).card ≤ (base.lower ∩ P.remaining).card +
        3 * P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
          (if M.degreeIn S p = 4 then 1 else 0) ∧
      base.upper ∩ P.remaining = (base.upper ∩ S) \ {p} ∧
      M.proposition1218MainudFocus base n ∩ P.remaining =
        (M.proposition1218MainudFocus base n ∩ S) \ {p} ∧
      (M.proposition1218MainudFocus base n ∩ P.remaining).card <
        (M.proposition1218MainudFocus base n ∩ S).card := by
  classical
  let V := base.restrict S inside
  let F := M.proposition1218MainudFocus base n \ {n}
  have vSource : V.state ⊆ origin.state := inside.trans source
  have vUpper : V.upper ⊆ origin.upper := Finset.inter_subset_left.trans upper
  have vLower : V.lower ⊆ origin.lower := Finset.inter_subset_left.trans lower
  have vNone : M.proposition1218SourceUpperTwoConnections V = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a member
    have old := p1218_sourceUpperTwoConnections_mono vSource vUpper vLower member
    rw [none] at old
    exact Finset.notMem_empty a old
  have hp : p ∈ V.upper := Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp highest.1).1).1, (Finset.mem_inter.mp highest.1).2⟩
  have vAvoid : ∀ a ∈ F ∩ S,
      a ∉ M.proposition1218MainudX0 origin ∪ M.proposition1218MainudX1 origin :=
    fun a member => avoid a (Finset.mem_inter.mp member).1
  have noTopRegion : V.upper \ (F ∩ S) = (base.upper \ F) ∩ S := by
    change (base.upper ∩ S) \ (F ∩ S) = _
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have vNoTop : M.NoCTopFixedEndIn V.state (V.upper \ (F ∩ S)) := by
    rw [noTopRegion]
    exact noTop
  obtain ⟨P, start, trace, terminal, shapes, four, degrees, cost, upperRemaining, _⟩ :=
    p1218_mainud_local_cycle_exists path acyclic regular noTwo top bottom
      vSource vUpper vLower noReverse proper vNone vAvoid noBottom vNoTop hp
  have startS : P.start = S := start
  have subset : P.remaining ⊆ S := startS ▸ p1218_remaining_subset P.start P.steps
  have lowerTerminal : V.lower ∩ P.remaining = base.lower ∩ P.remaining := by
    change (base.lower ∩ S) ∩ P.remaining = _
    ext a
    simp only [Finset.mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, subset h.2⟩, h.2⟩⟩
  have upperTerminal : V.upper ∩ P.remaining = base.upper ∩ P.remaining := by
    change (base.upper ∩ S) ∩ P.remaining = _
    ext a
    simp only [Finset.mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, subset h.2⟩, h.2⟩⟩
  have removed : S \ P.remaining ⊆ insert p origin.lower := by
    intro a member
    obtain ⟨alive, gone⟩ := Finset.mem_sdiff.mp member
    have parts : a ∈ V.upper ∪ V.lower := V.union_eq.symm ▸ alive
    rcases Finset.mem_union.mp parts with inUpper | inLower
    · by_cases equal : a = p
      · exact Finset.mem_insert.mpr (Or.inl equal)
      · have after : a ∈ V.upper ∩ P.remaining := by
          rw [upperRemaining]
          exact Finset.mem_sdiff.mpr ⟨inUpper, by simpa using equal⟩
        exact False.elim (gone (Finset.mem_inter.mp after).2)
    · exact Finset.mem_insert_of_mem (vLower inLower)
  have mono := p1218_mainud_highest_lower_cut_mono path acyclic source upper noReverse
    inside subset highest removed avoid noBottom noTop
  rw [lowerTerminal] at terminal cost
  rw [upperTerminal] at upperRemaining
  have focusRemaining : M.proposition1218MainudFocus base n ∩ P.remaining =
      (M.proposition1218MainudFocus base n ∩ S) \ {p} := by
    ext a
    constructor
    · intro member
      obtain ⟨inFocus, alive⟩ := Finset.mem_inter.mp member
      have after : a ∈ base.upper ∩ P.remaining :=
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp inFocus).1, alive⟩
      rw [upperRemaining] at after
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨inFocus, subset alive⟩,
        (Finset.mem_sdiff.mp after).2⟩
    · intro member
      obtain ⟨before, notCut⟩ := Finset.mem_sdiff.mp member
      obtain ⟨inFocus, alive⟩ := Finset.mem_inter.mp before
      have after : a ∈ base.upper ∩ P.remaining := by
        rw [upperRemaining]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp inFocus).1, alive⟩, notCut⟩
      exact Finset.mem_inter.mpr ⟨inFocus, (Finset.mem_inter.mp after).2⟩
  refine ⟨P, startS, trace, subset, terminal, mono.1, mono.2, shapes, four, ?_, cost,
    upperRemaining, focusRemaining, ?_⟩
  · intro sa member q alive
    have saSubset : sa.1 ⊆ S :=
      startS ▸ proposition1217_state_subset_of_mem P.chain P.piece_subset P.head member
    apply degrees sa member q
    exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp alive).1, saSubset (Finset.mem_inter.mp alive).2⟩,
      (Finset.mem_inter.mp alive).2⟩
  · rw [focusRemaining]
    have size := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr highest.1)
    simp only [Finset.card_singleton] at size
    omega

end Boltzmann.Molecule.RawIncidence
