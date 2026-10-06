module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoSingleComponents

/-!
# Persistence through the recorded single-component DOWN operations

Each macro step of the existing single-component trace deletes one entire
actual lower component. All other lower components retain their vertices,
whole-state port forms, degrees and degree-three atoms. Induction on that
same trace therefore characterises survival by the initial mark count.

The selected carrier may be arbitrary for the persistence and survival
statements. For the original large carrier, component containment also
proves that every atom outside it remains present. No new run is selected,
and no preservation of upper port forms or upper degrees is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Every endpoint of the recorded component deletions is contained in
their actual initial whole state. -/
theorem p1218_singleComponentsTrace_remaining_subset
    {U : M.proposition1217UD} {H S1 T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoSingleComponentsTrace U H S1 steps T) :
    T ⊆ S1 := by
  induction trace with
  | nil _ => exact Finset.Subset.refl _
  | cons _ _ _ _ endpoint _ ih =>
      exact ih.trans (by rw [endpoint]; exact Finset.sdiff_subset)

private theorem singleComponents_step_survivor
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S next : Finset M.Atom} {c a : M.Atom} (subset : S ⊆ U.state)
    (endpoint : next = S \
      M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) c)
    (ha : a ∈ U.lower ∩ next) :
    M.proposition1218StageTwoLowerComponent next (U.lower ∩ next) a =
        M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) a ∧
      (∀ p, M.portAtom p ∈
          M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) a →
        M.portForm next p = M.portForm S p) := by
  classical
  let W := U.restrictTo S subset
  let C := M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) c
  let K := M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) a
  have nextSubset : next ⊆ S := by
    rw [endpoint]
    exact Finset.sdiff_subset
  have keep : S \ C ⊆ next := by
    intro x hx
    rw [endpoint]
    exact hx
  have aOutside : a ∈ W.lower \ C := by
    have aNext := (Finset.mem_inter.mp ha).2
    rw [endpoint] at aNext
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1,
        (Finset.mem_sdiff.mp aNext).1⟩, (Finset.mem_sdiff.mp aNext).2⟩
  have lowerEq : W.lower ∩ next = U.lower ∩ next := by
    change (U.lower ∩ S) ∩ next = _
    ext x
    simp only [Finset.mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, nextSubset h.2⟩, h.2⟩⟩
  have component := p1218_component_outside_component hpath
    (p1218_noReverse_restrictTo subset hno) nextSubset keep aOutside
  change M.proposition1218StageTwoLowerComponent next (W.lower ∩ next) a = K
    at component
  rw [lowerEq] at component
  refine ⟨component, ?_⟩
  intro p hp
  have outside : M.portAtom p ∈ W.lower \ C := by
    refine Finset.mem_sdiff.mpr ⟨p1218_lowerComponent_subset _ _ _ hp, ?_⟩
    intro inC
    have equal : K = C := p1218_lowerComponent_eq_of_overlap hp inC
    have aK : a ∈ K := p1218_lowerComponent_self (Finset.mem_sdiff.mp aOutside).1
    exact (Finset.mem_sdiff.mp aOutside).2 (equal ▸ aK)
  exact p1218_component_outside_portForm hpath
    (p1218_noReverse_restrictTo subset hno) nextSubset keep outside

private theorem singleComponents_survivor_core
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {H S1 T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoSingleComponentsTrace U H S1 steps T) :
    S1 ⊆ U.state → ∀ {a}, a ∈ U.lower ∩ T →
      M.proposition1218StageTwoLowerComponent T (U.lower ∩ T) a =
          M.proposition1218StageTwoLowerComponent S1 (U.lower ∩ S1) a ∧
        (∀ p, M.portAtom p ∈
            M.proposition1218StageTwoLowerComponent S1 (U.lower ∩ S1) a →
          M.portForm T p = M.portForm S1 p) := by
  induction trace with
  | nil _ =>
      intro _ _ _
      exact ⟨rfl, fun _ _ => rfl⟩
  | @cons S next T c steps rest subset _ _ _ endpoint tail ih =>
      intro _ a ha
      have finalSubset := p1218_singleComponentsTrace_remaining_subset tail
      have nextSubset : next ⊆ S := by
        rw [endpoint]
        exact Finset.sdiff_subset
      have aNext : a ∈ U.lower ∩ next := Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp ha).1, finalSubset (Finset.mem_inter.mp ha).2⟩
      obtain ⟨firstComponent, firstPorts⟩ :=
        singleComponents_step_survivor hpath hno subset endpoint aNext
      obtain ⟨tailComponent, tailPorts⟩ := ih (nextSubset.trans subset) ha
      refine ⟨tailComponent.trans firstComponent, ?_⟩
      intro p hp
      have currentMember : M.portAtom p ∈
          M.proposition1218StageTwoLowerComponent next (U.lower ∩ next) a := by
        rw [firstComponent]
        exact hp
      exact (tailPorts p currentMember).trans (firstPorts p hp)

private theorem singleComponents_degree_of_ports
    {S T K : Finset M.Atom}
    (ports : ∀ p, M.portAtom p ∈ K → M.portForm T p = M.portForm S p)
    {a : M.Atom} (ha : a ∈ K) : M.degreeIn T a = M.degreeIn S a := by
  classical
  have equal : M.nonFixedPortsIn T a = M.nonFixedPortsIn S a := by
    ext p
    rw [M.mem_nonFixedPortsIn, M.mem_nonFixedPortsIn]
    by_cases atAtom : M.portAtom p = a
    · rw [ports p (atAtom.symm ▸ ha)]
    · simp only [atAtom, false_and]
  exact congrArg Finset.card equal

/-- A surviving lower atom retains its entire initial actual component,
including every port form, whole-state degree and degree-three atom in it. -/
theorem p1218_singleComponentsTrace_survivor
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {H S1 T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (subset : S1 ⊆ U.state)
    (trace : M.proposition1218StageTwoSingleComponentsTrace U H S1 steps T)
    {a : M.Atom} (ha : a ∈ U.lower ∩ T) :
    M.proposition1218StageTwoLowerComponent T (U.lower ∩ T) a =
        M.proposition1218StageTwoLowerComponent S1 (U.lower ∩ S1) a ∧
      (∀ p, M.portAtom p ∈
          M.proposition1218StageTwoLowerComponent S1 (U.lower ∩ S1) a →
        M.portForm T p = M.portForm S1 p) ∧
      (∀ b ∈ M.proposition1218StageTwoLowerComponent S1 (U.lower ∩ S1) a,
        M.degreeIn T b = M.degreeIn S1 b) ∧
      M.proposition1218StageTwoDegreeThree T
          (M.proposition1218StageTwoLowerComponent S1 (U.lower ∩ S1) a) =
        M.proposition1218StageTwoDegreeThree S1
          (M.proposition1218StageTwoLowerComponent S1 (U.lower ∩ S1) a) := by
  classical
  obtain ⟨component, ports⟩ := singleComponents_survivor_core hpath hno trace subset ha
  have degrees : ∀ b ∈ M.proposition1218StageTwoLowerComponent S1 (U.lower ∩ S1) a,
      M.degreeIn T b = M.degreeIn S1 b :=
    fun _ member => singleComponents_degree_of_ports ports member
  refine ⟨component, ports, degrees, ?_⟩
  ext b
  rw [p1218_mem_stageTwoDegreeThree, p1218_mem_stageTwoDegreeThree]
  by_cases member : b ∈ M.proposition1218StageTwoLowerComponent S1 (U.lower ∩ S1) a
  · rw [degrees b member]
  · simp only [member, false_and]

/-- A component meeting the selected carrier survives exactly when its
initial degree-three count is not one. Zero-mark components are included
in this statement; replacing `not one` by `at least two` needs a mark. -/
theorem p1218_singleComponentsTrace_survives_iff
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {H S1 T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (subset : S1 ⊆ U.state)
    (trace : M.proposition1218StageTwoSingleComponentsTrace U H S1 steps T)
    {a : M.Atom} (ha : a ∈ H ∩ (U.lower ∩ S1)) :
    a ∈ T ↔ (M.proposition1218StageTwoDegreeThree S1
      (M.proposition1218StageTwoLowerComponent S1 (U.lower ∩ S1) a)).card ≠ 1 := by
  classical
  revert subset a
  induction trace with
  | nil done =>
      intro _ a ha
      exact ⟨fun _ => done a ha, fun _ => (Finset.mem_inter.mp (Finset.mem_inter.mp ha).2).2⟩
  | @cons S next T c steps rest subset _ single _ endpoint tail ih =>
      intro _ a ha
      let C := M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) c
      have aLower := (Finset.mem_inter.mp ha).2
      have nextSubset : next ⊆ S := by
        rw [endpoint]
        exact Finset.sdiff_subset
      by_cases inC : a ∈ C
      · have component : M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) a = C :=
          p1218_lowerComponent_eq_of_mem inC
        have one : (M.proposition1218StageTwoDegreeThree S
            (M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) a)).card = 1 := by
          rw [component]
          exact single
        have absent : a ∉ T := by
          intro present
          have atNext := p1218_singleComponentsTrace_remaining_subset tail present
          rw [endpoint] at atNext
          exact (Finset.mem_sdiff.mp atNext).2 inC
        exact ⟨fun present => False.elim (absent present),
          fun notOne => False.elim (notOne one)⟩
      · have aNext : a ∈ U.lower ∩ next := by
          refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp aLower).1, ?_⟩
          rw [endpoint]
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp aLower).2, inC⟩
        obtain ⟨component, ports⟩ :=
          singleComponents_step_survivor hpath hno subset endpoint aNext
        have marks : M.proposition1218StageTwoDegreeThree next
              (M.proposition1218StageTwoLowerComponent next (U.lower ∩ next) a) =
            M.proposition1218StageTwoDegreeThree S
              (M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) a) := by
          rw [component]
          ext b
          rw [p1218_mem_stageTwoDegreeThree, p1218_mem_stageTwoDegreeThree]
          by_cases member : b ∈ M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) a
          · rw [singleComponents_degree_of_ports ports member]
          · simp only [member, false_and]
        have result := ih (nextSubset.trans subset)
          (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1, aNext⟩)
        rwa [marks] at result

/-- The actual trace restricted to the original large carrier preserves
all atoms outside that carrier. Each selected component is internally
shown to lie in the same original carrier. -/
theorem p1218_singleComponentsTrace_outside_largeCarrier
    {U : M.proposition1217UD} {S1 T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoSingleComponentsTrace U
      (M.proposition1218StageTwoLargeCarrier U.state U.lower) S1 steps T) :
    T \ M.proposition1218StageTwoLargeCarrier U.state U.lower =
      S1 \ M.proposition1218StageTwoLargeCarrier U.state U.lower := by
  classical
  induction trace with
  | nil _ => rfl
  | cons subset member _ _ endpoint _ ih =>
      have inside := p1218_currentComponent_subset_largeCarrier subset
        (Finset.mem_inter.mp member).1
      rw [ih, endpoint]
      ext b
      simp only [Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, fun inComponent => h.2 (inside inComponent)⟩, h.2⟩⟩

end Boltzmann.Molecule.RawIncidence
