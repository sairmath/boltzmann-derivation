module

public import Boltzmann.Molecule.Cutting.Prop1218MainudLowerMono
public import Boltzmann.Molecule.Cutting.Prop1218StageFiveFirstMono

/-!
# The actual MAINUD lowest anchor and its current upper descendant focus

The candidate set uses the fixed original X0/X1 labels and the current
whole-state degree. The focus follows actual live downward bond paths,
restricted at its endpoints to the current upper carrier. A lowest legal
anchor has no other candidate in its focus, so all other focus atoms have
degree four and avoid the fixed labels responsible for lower-cut effects.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Remaining upper atoms in the fixed source labels or currently of
degree three, exactly the preferred set in Definition 13.12(2). -/
noncomputable def proposition1218MainudCandidates (M : RawIncidence)
    (source current : M.proposition1217UD) : Finset M.Atom :=
  current.upper.filter fun a =>
    a ∈ M.proposition1218MainudX0 source ∪ M.proposition1218MainudX1 source ∨
      M.degreeIn current.state a = 3

/-- Current upper descendants along actual surviving bonds, including
the anchor. The source X0/X1 labels are not recomputed in this focus. -/
noncomputable def proposition1218MainudFocus (M : RawIncidence)
    (current : M.proposition1217UD) (n : M.Atom) : Finset M.Atom :=
  current.upper ∩ M.proposition1218StageFiveLiveFocus current.state n

private theorem focus_precedes {V : M.proposition1217UD} {n m : M.Atom}
    (member : m ∈ M.proposition1218MainudFocus V n \ {n}) : M.Precedes m n := by
  obtain ⟨focus, different⟩ := Finset.mem_sdiff.mp member
  have chain := (Finset.mem_filter.mp (Finset.mem_inter.mp focus).2).2
  have strict := (Relation.reflTransGen_iff_eq_or_transGen.mp chain).resolve_left
    (fun equal => different (Finset.mem_singleton.mpr equal))
  exact p1218_precedes_of_liveDown strict

/-- A nonempty current upper carrier constructs a legal lowest anchor.
All its other live upper descendants are degree four and outside the
fixed source labels, yielding the initial two upper MONO regions. -/
theorem p1218_mainud_next_anchor
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (source current : M.proposition1217UD)
    (degrees : ∀ a ∈ current.upper, M.degreeIn current.state a = 3 ∨ M.degreeIn current.state a = 4)
    (noTop : M.NoCTopFixedEndIn current.state current.upper) (nonempty : current.upper.Nonempty) :
    ∃ n : M.Atom, n ∈ current.upper ∧
      (if (M.proposition1218MainudCandidates source current).Nonempty
        then M.IsLowestIn (M.proposition1218MainudCandidates source current) n
        else M.IsLowestIn current.upper n) ∧
      n ∈ M.proposition1218MainudFocus current n ∧
      M.proposition1218MainudFocus current n ⊆ current.upper ∧
      (∀ m ∈ M.proposition1218MainudFocus current n \ {n},
        M.degreeIn current.state m = 4 ∧
        m ∉ M.proposition1218MainudX0 source ∪ M.proposition1218MainudX1 source) ∧
      M.NoCBottomFixedEndIn current.state (M.proposition1218MainudFocus current n \ {n}) ∧
      M.NoCTopFixedEndIn current.state (current.upper \ (M.proposition1218MainudFocus current n \ {n})) ∧
      ∀ a ∈ M.proposition1218MainudFocus current n, ∀ b ∈ current.upper,
        M.OvParentIn current.state a b → b ∈ M.proposition1218MainudFocus current n := by
  classical
  let C := M.proposition1218MainudCandidates source current
  have choice : ∃ n ∈ current.upper,
      (if C.Nonempty then M.IsLowestIn C n else M.IsLowestIn current.upper n) ∧
      ∀ m ∈ M.proposition1218MainudFocus current n \ {n}, m ∉ C := by
    by_cases hasCandidate : C.Nonempty
    · obtain ⟨n, lowest⟩ := M.exists_isLowestIn acyclic hasCandidate
      refine ⟨n, (Finset.mem_filter.mp lowest.1).1, ?_, ?_⟩
      · simpa only [ite_eq_left hasCandidate] using lowest
      · intro m member inC
        exact lowest.2 m inC (focus_precedes member)
    · obtain ⟨n, lowest⟩ := M.exists_isLowestIn acyclic nonempty
      refine ⟨n, lowest.1, ?_, ?_⟩
      · simpa only [ite_eq_right hasCandidate] using lowest
      · intro m _ inC
        exact hasCandidate ⟨m, inC⟩
  obtain ⟨n, member, lowest, avoidCandidates⟩ := choice
  have full : ∀ m ∈ M.proposition1218MainudFocus current n \ {n},
      M.degreeIn current.state m = 4 ∧
      m ∉ M.proposition1218MainudX0 source ∪ M.proposition1218MainudX1 source := by
    intro m hm
    have inUpper := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hm).1).1
    have notThree : M.degreeIn current.state m ≠ 3 := fun three =>
      avoidCandidates m hm (Finset.mem_filter.mpr ⟨inUpper, Or.inr three⟩)
    exact ⟨(degrees m inUpper).resolve_left notThree,
      fun inLabels => avoidCandidates m hm (Finset.mem_filter.mpr ⟨inUpper, Or.inl inLabels⟩)⟩
  refine ⟨n, member, lowest, ?_, Finset.inter_subset_left, full, ?_,
    noTop.mono Finset.sdiff_subset, ?_⟩
  · exact Finset.mem_inter.mpr ⟨member, Finset.mem_filter.mpr
      ⟨proposition1217_upper_subset_state current member, Relation.ReflTransGen.refl⟩⟩
  · intro p hp _ _ fixed
    have empty := (M.r106_degreeIn_eq_four_iff_fixedPortsIn_eq_empty top bottom current.state
      (M.portAtom p)).mp (full _ hp).1
    have portMember := (M.mem_fixedPortsIn current.state (M.portAtom p) p).mpr ⟨rfl, fixed⟩
    rw [empty] at portMember
    exact Finset.notMem_empty p portMember
  · intro a ha b hb child
    exact Finset.mem_inter.mpr ⟨hb,
      p1218_stageFive_focus_of_ovChildIn path (Finset.mem_inter.mp ha).2 child⟩

end Boltzmann.Molecule.RawIncidence
