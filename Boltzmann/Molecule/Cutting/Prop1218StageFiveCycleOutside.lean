module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveSingleSurvival

/-!
# An actual upper cycle preserves every unrelated original component

The actual region prefix is confined to its original whole component.
Every other component keeps its whole-state degrees and its mark count.
The entry no-single condition therefore protects all such components in
H from the recorded single-component suffix. The fixed hull protects its
exterior as well. No unrelated component is deleted in the full cycle.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The same actual region prefix and upper component suffix preserve
every atom outside the original component containing the selected region. -/
theorem p1218_stageFive_cycle_component_outside
    (path : M.LinePathWellFormed) {S₀ X S A mid T : Finset M.Atom} {a : M.Atom}
    {phaseSteps singleSteps : List (Finset M.Atom × Finset M.Atom)}
    (region : A ⊆ M.proposition1218StageTwoLowerComponent S S a)
    (terminal : ∀ b ∈ S, M.degreeIn S b ≠ 2)
    (noSingle : M.proposition1218StageTwoNoSingleComponents S S
      (M.proposition1218StageTwoComponentHull S₀ S₀ X))
    (phases : M.proposition1218StageFiveRegionTrace S A S phaseSteps mid)
    (singles : M.proposition1218StageFiveSingleComponentsTrace S₀
      (M.proposition1218StageTwoComponentHull S₀ S₀ X) mid singleSteps T) :
    S \ M.proposition1218StageTwoLowerComponent S S a ⊆ T := by
  classical
  let C := M.proposition1218StageTwoLowerComponent S S a
  let H := M.proposition1218StageTwoComponentHull S₀ S₀ X
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  have noReverse : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y := by
    intro _ _ y empty
    exact False.elim (Finset.notMem_empty y empty)
  obtain ⟨_, subset, keep⟩ := p1218_stageFive_regionTrace_component_local path
    region terminal phases Finset.sdiff_subset
  intro x outside
  have alive := (Finset.mem_sdiff.mp outside).1
  have notC := (Finset.mem_sdiff.mp outside).2
  have atMid := keep outside
  by_cases inH : x ∈ H
  · let K := M.proposition1218StageTwoLowerComponent S S x
    have component := p1218_component_outside_component path (U := U) noReverse subset keep outside
    change M.proposition1218StageTwoLowerComponent mid (S ∩ mid) x = K at component
    rw [Finset.inter_eq_right.mpr subset] at component
    have componentOutside {b : M.Atom} (member : b ∈ K) : b ∈ S \ C := by
      refine Finset.mem_sdiff.mpr ⟨p1218_lowerComponent_subset S S x member, ?_⟩
      intro inC
      have same : K = C := p1218_lowerComponent_eq_of_overlap member inC
      have inK : x ∈ K := p1218_lowerComponent_self alive
      have inC : x ∈ C := same ▸ inK
      exact notC inC
    have degree {b : M.Atom} (member : b ∈ K) : M.degreeIn mid b = M.degreeIn S b :=
      p1218_component_outside_degree path (U := U) noReverse subset keep (componentOutside member)
    have marks : M.proposition1218StageTwoDegreeThree mid K =
        M.proposition1218StageTwoDegreeThree S K := by
      ext b
      simp only [proposition1218StageTwoDegreeThree, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1, (degree h.1).symm.trans h.2⟩,
        fun h => ⟨h.1, (degree h.1).trans h.2⟩⟩
    have entry : (M.proposition1218StageTwoDegreeThree S K).card ≠ 1 :=
      noSingle x (by simpa only [Finset.inter_self] using Finset.mem_inter.mpr ⟨inH, alive⟩)
    apply (p1218_stageFive_singleTrace_survives_iff path singles
      (Finset.mem_inter.mpr ⟨inH, atMid⟩)).mpr
    rw [component, marks]
    exact entry
  · have unchanged := p1218_stageFive_singleTrace_outside_hull singles
    have member : x ∈ mid \ H := Finset.mem_sdiff.mpr ⟨atMid, inH⟩
    rw [← unchanged] at member
    exact (Finset.mem_sdiff.mp member).1

end Boltzmann.Molecule.RawIncidence
