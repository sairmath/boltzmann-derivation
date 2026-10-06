module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveSingleComponents
public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRegionActions

/-!
# Persistence through the recorded upper single-component operations

Each macro step deletes one entire actual whole-state component by its
given UP trace. Every other component retains its vertices, port forms,
degrees and marks. Induction follows those recorded endpoints and gives
survival exactly when the initial component does not have one mark.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The actual component finishing only removes atoms from its entry state. -/
theorem p1218_stageFive_singleTrace_remaining_subset
    {S₀ H S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageFiveSingleComponentsTrace S₀ H S steps T) : T ⊆ S := by
  induction trace with
  | nil _ => exact Finset.Subset.refl _
  | cons _ _ _ _ endpoint _ ih =>
      exact ih.trans (by rw [endpoint]; exact Finset.sdiff_subset)

private theorem upperComponent_step_survivor
    (path : M.LinePathWellFormed) {S next : Finset M.Atom} {c a : M.Atom}
    (endpoint : next = S \ M.proposition1218StageTwoLowerComponent S S c)
    (alive : a ∈ next) :
    M.proposition1218StageTwoLowerComponent next next a =
        M.proposition1218StageTwoLowerComponent S S a ∧
      (∀ p, M.portAtom p ∈ M.proposition1218StageTwoLowerComponent S S a →
        M.portForm next p = M.portForm S p) := by
  classical
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  have noReverse : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y := by
    intro _ _ y empty
    exact False.elim (Finset.notMem_empty y empty)
  let C := M.proposition1218StageTwoLowerComponent S S c
  let K := M.proposition1218StageTwoLowerComponent S S a
  have subset : next ⊆ S := by rw [endpoint]; exact Finset.sdiff_subset
  have keep : S \ C ⊆ next := by rw [endpoint]
  have outside : a ∈ S \ C := endpoint ▸ alive
  have component := p1218_component_outside_component path (U := U) noReverse
    subset keep outside
  change M.proposition1218StageTwoLowerComponent next (S ∩ next) a = K at component
  rw [Finset.inter_eq_right.mpr subset] at component
  refine ⟨component, ?_⟩
  intro p member
  have portOutside : M.portAtom p ∈ S \ C := by
    refine Finset.mem_sdiff.mpr ⟨p1218_lowerComponent_subset S S a member, ?_⟩
    intro inC
    have equal : K = C := p1218_lowerComponent_eq_of_overlap member inC
    have aK : a ∈ K := p1218_lowerComponent_self (Finset.mem_sdiff.mp outside).1
    exact (Finset.mem_sdiff.mp outside).2 (equal ▸ aK)
  exact p1218_component_outside_portForm path (U := U) noReverse subset keep portOutside

private theorem upperComponent_degree_of_ports
    {S T K : Finset M.Atom}
    (ports : ∀ p, M.portAtom p ∈ K → M.portForm T p = M.portForm S p)
    {a : M.Atom} (member : a ∈ K) : M.degreeIn T a = M.degreeIn S a := by
  classical
  have equal : M.nonFixedPortsIn T a = M.nonFixedPortsIn S a := by
    ext p
    rw [M.mem_nonFixedPortsIn, M.mem_nonFixedPortsIn]
    by_cases atAtom : M.portAtom p = a
    · rw [ports p (atAtom.symm ▸ member)]
    · simp only [atAtom, false_and]
  exact congrArg Finset.card equal

private theorem upperSingle_survivor_core
    (path : M.LinePathWellFormed) {S₀ H S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageFiveSingleComponentsTrace S₀ H S steps T) :
    ∀ {a}, a ∈ T →
      M.proposition1218StageTwoLowerComponent T T a =
          M.proposition1218StageTwoLowerComponent S S a ∧
        (∀ p, M.portAtom p ∈ M.proposition1218StageTwoLowerComponent S S a →
          M.portForm T p = M.portForm S p) := by
  induction trace with
  | nil _ => intro _ _; exact ⟨rfl, fun _ _ => rfl⟩
  | cons _ _ _ _ endpoint tail ih =>
      intro a alive
      have atNext := p1218_stageFive_singleTrace_remaining_subset tail alive
      obtain ⟨firstComponent, firstPorts⟩ := upperComponent_step_survivor path endpoint atNext
      obtain ⟨tailComponent, tailPorts⟩ := ih alive
      refine ⟨tailComponent.trans firstComponent, ?_⟩
      intro p member
      exact (tailPorts p (firstComponent.symm ▸ member)).trans (firstPorts p member)

/-- A surviving atom retains its whole original component and all its
literal ports, whole-state degrees and original degree-three atoms. -/
theorem p1218_stageFive_singleTrace_survivor
    (path : M.LinePathWellFormed) {S₀ H S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageFiveSingleComponentsTrace S₀ H S steps T)
    {a : M.Atom} (alive : a ∈ T) :
    M.proposition1218StageTwoLowerComponent T T a =
        M.proposition1218StageTwoLowerComponent S S a ∧
      (∀ p, M.portAtom p ∈ M.proposition1218StageTwoLowerComponent S S a →
        M.portForm T p = M.portForm S p) ∧
      (∀ b ∈ M.proposition1218StageTwoLowerComponent S S a,
        M.degreeIn T b = M.degreeIn S b) ∧
      M.proposition1218StageTwoDegreeThree T (M.proposition1218StageTwoLowerComponent S S a) =
        M.proposition1218StageTwoDegreeThree S (M.proposition1218StageTwoLowerComponent S S a) := by
  classical
  obtain ⟨component, ports⟩ := upperSingle_survivor_core path trace alive
  have degrees : ∀ b ∈ M.proposition1218StageTwoLowerComponent S S a,
      M.degreeIn T b = M.degreeIn S b := fun _ member => upperComponent_degree_of_ports ports member
  refine ⟨component, ports, degrees, ?_⟩
  ext b
  rw [p1218_mem_stageTwoDegreeThree, p1218_mem_stageTwoDegreeThree]
  by_cases member : b ∈ M.proposition1218StageTwoLowerComponent S S a
  · rw [degrees b member]
  · simp only [member, false_and]

/-- A component meeting H survives exactly when its entry mark count is
not one. This also allows zero-mark components and requires no positivity. -/
theorem p1218_stageFive_singleTrace_survives_iff
    (path : M.LinePathWellFormed) {S₀ H S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageFiveSingleComponentsTrace S₀ H S steps T)
    {a : M.Atom} (member : a ∈ H ∩ S) :
    a ∈ T ↔ (M.proposition1218StageTwoDegreeThree S
      (M.proposition1218StageTwoLowerComponent S S a)).card ≠ 1 := by
  classical
  induction trace with
  | nil done =>
      exact ⟨fun _ => done a (by simpa only [Finset.inter_self] using member),
        fun _ => (Finset.mem_inter.mp member).2⟩
  | @cons S next T c steps rest _ _ single _ endpoint tail ih =>
      let C := M.proposition1218StageTwoLowerComponent S S c
      by_cases inC : a ∈ C
      · have component : M.proposition1218StageTwoLowerComponent S S a = C :=
          p1218_lowerComponent_eq_of_mem inC
        have one : (M.proposition1218StageTwoDegreeThree S
            (M.proposition1218StageTwoLowerComponent S S a)).card = 1 := by
          rw [component]
          exact single
        have absent : a ∉ T := by
          intro alive
          have atNext := p1218_stageFive_singleTrace_remaining_subset tail alive
          rw [endpoint] at atNext
          exact (Finset.mem_sdiff.mp atNext).2 inC
        exact ⟨fun alive => False.elim (absent alive), fun notOne => False.elim (notOne one)⟩
      · have atNext : a ∈ next := by
          rw [endpoint]
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp member).2, inC⟩
        obtain ⟨component, ports⟩ := upperComponent_step_survivor path endpoint atNext
        have marks : M.proposition1218StageTwoDegreeThree next
              (M.proposition1218StageTwoLowerComponent next next a) =
            M.proposition1218StageTwoDegreeThree S
              (M.proposition1218StageTwoLowerComponent S S a) := by
          rw [component]
          ext b
          rw [p1218_mem_stageTwoDegreeThree, p1218_mem_stageTwoDegreeThree]
          by_cases inComponent : b ∈ M.proposition1218StageTwoLowerComponent S S a
          · rw [upperComponent_degree_of_ports ports inComponent]
          · simp only [inComponent, false_and]
        have result := ih (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp member).1, atNext⟩)
        rwa [marks] at result

/-- The same fixed original whole-component hull protects every outside atom. -/
theorem p1218_stageFive_singleTrace_outside_hull
    {S₀ X S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageFiveSingleComponentsTrace S₀
      (M.proposition1218StageTwoComponentHull S₀ S₀ X) S steps T) :
    T \ M.proposition1218StageTwoComponentHull S₀ S₀ X =
      S \ M.proposition1218StageTwoComponentHull S₀ S₀ X := by
  classical
  induction trace with
  | nil _ => rfl
  | @cons S next T a steps rest subset member _ _ endpoint _ ih =>
      have inside := p1218_lowerComponent_subset_componentHull (Finset.mem_inter.mp member).1
      have current := p1218_lowerComponent_mono subset subset a
      have confined := current.trans inside
      rw [ih, endpoint]
      ext b
      simp only [Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, fun inComponent => h.2 (confined inComponent)⟩, h.2⟩⟩

/-- The terminal trace condition excludes every remaining one-mark component. -/
theorem p1218_stageFive_singleTrace_noSingle
    {S₀ H S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageFiveSingleComponentsTrace S₀ H S steps T) :
    M.proposition1218StageTwoNoSingleComponents T T H := by
  induction trace with
  | nil done => exact done
  | cons _ _ _ _ _ _ ih => exact ih

/-- The original recorded UP phases propagate terminal upper geometry. -/
theorem p1218_stageFive_singleTrace_geometry
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    {S₀ H S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageFiveSingleComponentsTrace S₀ H S steps T)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2) :
    M.NoCTopFixedEndIn T T ∧ (∀ a ∈ T, M.degreeIn T a ≠ 2) := by
  induction trace with
  | nil _ => exact ⟨noTop, terminal⟩
  | cons _ _ _ up _ _ ih =>
      have nextNoTop := (p1218_stageFive_regionTrace_actions path acyclic regular top
        bottom noTwo up noTop).2.2
      have nextTerminal := p1218_stageFive_regionTrace_terminal up terminal
      exact ih nextNoTop nextTerminal

end Boltzmann.Molecule.RawIncidence
