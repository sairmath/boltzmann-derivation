module

public import Boltzmann.Molecule.Cutting.Prop1218MainudFocusClassification

/-!
# Geometry of the choices already recorded in MAINUD's outer trace

Read a recorded cleanup using the proved local no-top preservation law,
then read its particular lowest anchor using the original candidate rule.
These consumers produce the initial MONO conditions for that recorded
focus, without selecting a replacement cleanup, anchor or execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Every recorded upper cleanup preserves no-top and its actual terminal
carrier has degrees three/four. The singleton trace fixes the exact carrier
identity, independently of which legal degree-two atoms were selected. -/
theorem p1218_mainud_cleanupTrace_geometry
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S A T B : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218MainudUpperCleanupTrace S A steps T B)
    (inside : A ⊆ S) (noTop : M.NoCTopFixedEndIn S A) :
    T ⊆ S ∧ B = A ∩ T ∧ M.NoCTopFixedEndIn T B ∧
      ∀ a ∈ B, M.degreeIn T a = 3 ∨ M.degreeIn T a = 4 := by
  induction trace with
  | nil terminal =>
      refine ⟨Finset.Subset.refl _, (Finset.inter_eq_left.mpr inside).symm, noTop, ?_⟩
      intro a member
      have bounds := p1218_noTop_carrier_degree_bounds path acyclic regular top bottom inside noTop member
      have notTwo := terminal a member
      omega
  | cons member two tail ih =>
      have nextTop := p1218_noTop_two_cut path acyclic regular noTwo top bottom inside noTop member two
      obtain ⟨subset, carrier, terminalTop, degrees⟩ :=
        ih (Finset.sdiff_subset_sdiff inside (Finset.Subset.refl _)) nextTop
      refine ⟨subset.trans Finset.sdiff_subset, ?_, terminalTop, degrees⟩
      rw [carrier]
      ext a
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, (Finset.mem_sdiff.mp (subset h.2)).2⟩, h.2⟩⟩

/-- The particular original lowest anchor in an execution, not a newly
chosen witness, has degree-four strict focus avoiding the fixed labels.
The full degrees and source no-top produce its two initial MONO regions. -/
theorem p1218_mainud_chosen_anchor_geometry
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (origin current : M.proposition1217UD) {n : M.Atom}
    (degrees : ∀ a ∈ current.upper, M.degreeIn current.state a = 3 ∨ M.degreeIn current.state a = 4)
    (noTop : M.NoCTopFixedEndIn current.state current.upper)
    (lowest : if (M.proposition1218MainudCandidates origin current).Nonempty
      then M.IsLowestIn (M.proposition1218MainudCandidates origin current) n
      else M.IsLowestIn current.upper n) :
    (∀ a ∈ M.proposition1218MainudFocus current n \ {n},
      M.degreeIn current.state a = 4 ∧
      a ∉ M.proposition1218MainudX0 origin ∪ M.proposition1218MainudX1 origin) ∧
      M.NoCBottomFixedEndIn current.state (M.proposition1218MainudFocus current n \ {n}) ∧
      M.NoCTopFixedEndIn current.state
        (current.upper \ (M.proposition1218MainudFocus current n \ {n})) := by
  classical
  have absent : ∀ a ∈ M.proposition1218MainudFocus current n \ {n},
      a ∉ M.proposition1218MainudCandidates origin current := by
    intro a member candidate
    obtain ⟨focus, different⟩ := Finset.mem_sdiff.mp member
    have chain := (Finset.mem_filter.mp (Finset.mem_inter.mp focus).2).2
    have strict := (Relation.reflTransGen_iff_eq_or_transGen.mp chain).resolve_left
      (fun equal => different (Finset.mem_singleton.mpr equal))
    have available : (M.proposition1218MainudCandidates origin current).Nonempty := ⟨a, candidate⟩
    rw [ite_eq_left available] at lowest
    exact lowest.2 a candidate (p1218_precedes_of_liveDown strict)
  have full : ∀ a ∈ M.proposition1218MainudFocus current n \ {n},
      M.degreeIn current.state a = 4 ∧
      a ∉ M.proposition1218MainudX0 origin ∪ M.proposition1218MainudX1 origin := by
    intro a member
    have upper := (Finset.mem_inter.mp (Finset.mem_sdiff.mp member).1).1
    have notThree : M.degreeIn current.state a ≠ 3 := fun three =>
      absent a member (Finset.mem_filter.mpr ⟨upper, Or.inr three⟩)
    exact ⟨(degrees a upper).resolve_left notThree,
      fun labels => absent a member (Finset.mem_filter.mpr ⟨upper, Or.inl labels⟩)⟩
  refine ⟨full, ?_, noTop.mono Finset.sdiff_subset⟩
  intro port member kind side fixed
  have empty := (M.r106_degreeIn_eq_four_iff_fixedPortsIn_eq_empty top bottom current.state
    (M.portAtom port)).mp (full _ member).1
  have impossible := (M.mem_fixedPortsIn current.state (M.portAtom port) port).mpr ⟨rfl, fixed⟩
  rw [empty] at impossible
  exact Finset.notMem_empty port impossible

end Boltzmann.Molecule.RawIncidence
