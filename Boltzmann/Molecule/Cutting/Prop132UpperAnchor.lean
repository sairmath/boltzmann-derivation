module

public import Boltzmann.Molecule.Cutting.Prop1218MainudAnchor
public import Boltzmann.Molecule.Cutting.Prop1218MainudFocusDegree
public import Boltzmann.Molecule.Cutting.Prop1218StageOneRun

/-!
# The original 2CONNUP upper anchor and frozen focus

Definition 13.1(3) prefers precisely the current degree-three upper atoms.
All other atoms of the selected live upper descendant focus have degree
four. The source canonical geometry supplies the degree range internally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The preferred set in Definition 13.1(3), computed in the whole state. -/
noncomputable def proposition132UpperCandidates (M : RawIncidence)
    (U : M.proposition1217UD) : Finset M.Atom :=
  U.upper.filter fun a => M.degreeIn U.state a = 3

/-- The upper part of the actual live descendant focus, frozen when chosen. -/
noncomputable def proposition132UpperFocus (M : RawIncidence)
    (U : M.proposition1217UD) (n : M.Atom) : Finset M.Atom :=
  U.upper ∩ M.proposition1218StageFiveLiveFocus U.state n

/-- Canonical UD geometry gives the two possible current upper degrees. -/
theorem p132_canonical_upper_degrees
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U) :
    ∀ a ∈ U.upper, M.degreeIn U.state a = 3 ∨ M.degreeIn U.state a = 4 := by
  intro a member
  have inv := proposition1218StageOneInvariant_of_canonical canonical
  have lower := M.two_le_degreeIn_of_monoProperty path acyclic regular top bottom
    inv.monoProperty (proposition1217_upper_subset_state U member)
  change 2 ≤ M.degreeIn U.state a at lower
  have sum := M.degreeIn_add_card_fixedPortsIn top bottom U.state a
  have notTwo := canonical.1.2.2.1 a member
  omega

/-- The literal preferred-lowest rule produces the frozen focus and both
initial upper boundary conditions; no source labels are added to the rule. -/
theorem p132_next_upper_anchor
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (canonical : M.proposition1217IsCanonicalUD hbond U) (nonempty : U.upper.Nonempty) :
    ∃ n : M.Atom, n ∈ U.upper ∧
      (if (M.proposition132UpperCandidates U).Nonempty
        then M.IsLowestIn (M.proposition132UpperCandidates U) n
        else M.IsLowestIn U.upper n) ∧
      n ∈ M.proposition132UpperFocus U n ∧
      M.proposition132UpperFocus U n ⊆ U.upper ∧
      (∀ m ∈ M.proposition132UpperFocus U n \ {n}, M.degreeIn U.state m = 4) ∧
      M.NoCBottomFixedEndIn U.state (M.proposition132UpperFocus U n \ {n}) ∧
      M.NoCTopFixedEndIn U.state (U.upper \ (M.proposition132UpperFocus U n \ {n})) ∧
      ∀ a ∈ M.proposition132UpperFocus U n, ∀ b ∈ U.upper,
        M.OvParentIn U.state a b → b ∈ M.proposition132UpperFocus U n := by
  classical
  let C := M.proposition132UpperCandidates U
  have choice : ∃ n ∈ U.upper,
      (if C.Nonempty then M.IsLowestIn C n else M.IsLowestIn U.upper n) ∧
      ∀ m ∈ M.proposition132UpperFocus U n \ {n}, m ∉ C := by
    by_cases hasCandidate : C.Nonempty
    · obtain ⟨n, lowest⟩ := M.exists_isLowestIn acyclic hasCandidate
      refine ⟨n, (Finset.mem_filter.mp lowest.1).1, ?_, ?_⟩
      · simpa only [ite_eq_left hasCandidate] using lowest
      · intro m member inC
        obtain ⟨focus, different⟩ := Finset.mem_sdiff.mp member
        have chain := (Finset.mem_filter.mp (Finset.mem_inter.mp focus).2).2
        have strict := (Relation.reflTransGen_iff_eq_or_transGen.mp chain).resolve_left
          (fun equal => different (Finset.mem_singleton.mpr equal))
        exact lowest.2 m inC (p1218_precedes_of_liveDown strict)
    · obtain ⟨n, lowest⟩ := M.exists_isLowestIn acyclic nonempty
      refine ⟨n, lowest.1, ?_, ?_⟩
      · simpa only [ite_eq_right hasCandidate] using lowest
      · intro m _ inC
        exact hasCandidate ⟨m, inC⟩
  obtain ⟨n, member, lowest, avoid⟩ := choice
  have full : ∀ m ∈ M.proposition132UpperFocus U n \ {n}, M.degreeIn U.state m = 4 := by
    intro m hm
    have upper := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hm).1).1
    have notThree : M.degreeIn U.state m ≠ 3 := fun three =>
      avoid m hm (Finset.mem_filter.mpr ⟨upper, three⟩)
    exact (p132_canonical_upper_degrees path acyclic regular top bottom canonical m upper).resolve_left notThree
  refine ⟨n, member, lowest, ?_, Finset.inter_subset_left, full, ?_,
    canonical.2.1.mono Finset.sdiff_subset, ?_⟩
  · exact Finset.mem_inter.mpr ⟨member, Finset.mem_filter.mpr
      ⟨proposition1217_upper_subset_state U member, Relation.ReflTransGen.refl⟩⟩
  · intro p hp _ _ fixed
    have empty := (M.r106_degreeIn_eq_four_iff_fixedPortsIn_eq_empty top bottom U.state
      (M.portAtom p)).mp (full _ hp)
    have portMember := (M.mem_fixedPortsIn U.state (M.portAtom p) p).mpr ⟨rfl, fixed⟩
    rw [empty] at portMember
    exact Finset.notMem_empty p portMember
  · intro a ha b hb child
    exact Finset.mem_inter.mpr ⟨hb,
      p1218_stageFive_focus_of_ovChildIn path (Finset.mem_inter.mp ha).2 child⟩

/-- Every later non-anchor highest choice has degree at most three, with
respect to the same frozen source focus and its actual current state. -/
theorem p132_highest_nonanchor_degree_le_three
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {base : M.proposition1217UD}
    (noReverse : ∀ a ∈ base.lower, ∀ b ∈ base.upper, ¬ M.Parent a b)
    {S : Finset M.Atom} {n m : M.Atom} (different : m ≠ n)
    (highest : M.IsHighestIn (M.proposition132UpperFocus base n ∩ S) m) :
    M.degreeIn S m ≤ 3 :=
  p1218_mainud_highest_nonanchor_degree_le_three path top bottom noReverse different highest

end Boltzmann.Molecule.RawIncidence
