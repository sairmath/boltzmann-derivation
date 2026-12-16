module

public import Boltzmann.Molecule.Section15SelectedTimeDisjointContactNullity
public import Boltzmann.Molecule.ActualCollisionWordUniformThirdLineNullity

/-!
# A single full-volume set excludes every OTHER contact at every word frontier

Source: arXiv:2408.07818v3, Definitions 3.7 and 3.15 and Appendix A,
printed pages 27, 29--30 and 187--188. Shared-particle contacts use the
existing three-line nullity; disjoint contacts use the four-line joint
nullity. The actual unordered event pair alone is exempted. Countability
of finite words places ALL word frontiers after ONE initial AE quantifier.

Only exact source-admissible genuine word maps are used. This does not
presume a distribution, a governing rule, a trajectory selection or any
measurability of the physical flow. It is the geometric input needed to
avoid applying an E-only collision trigger to ignored modified contacts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

/-- The second unordered pair differs from the selected active pair;
shared and disjoint possibilities both have zero complete phase volume. -/
theorem section15SelectedTimePairContactSet_volume_zero_of_other
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (first second left right : M.Line)
    (firstSecond : first ≠ second) (leftRight : left ≠ right)
    (other : Sym2.mk left right ≠ Sym2.mk first second) :
    volume (section15SelectedTimePairContactSet (d := d) epsilon first second left right) = 0 := by
  by_cases leftFirst : left = first
  · subst left
    have secondRight : second ≠ right := by
      rintro rfl
      exact other rfl
    have sets : section15SelectedTimePairContactSet (d := d) epsilon first second first right =
        definition73SelectedTimeThirdLineContactSet epsilon first second right true := by
      ext phases
      simp [section15SelectedTimePairContactSet, definition73SelectedTimeThirdLineContactSet, dist_comm]
    rw [sets]
    exact definition73SelectedTimeThirdLineContactSet_volume_zero
      he first second right firstSecond leftRight secondRight true
  by_cases leftSecond : left = second
  · subst left
    have firstRight : first ≠ right := by
      rintro rfl
      exact other (Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩))
    have sets : section15SelectedTimePairContactSet (d := d) epsilon first second second right =
        definition73SelectedTimeThirdLineContactSet epsilon first second right false := by
      ext phases
      simp [section15SelectedTimePairContactSet, definition73SelectedTimeThirdLineContactSet, dist_comm]
    rw [sets]
    exact definition73SelectedTimeThirdLineContactSet_volume_zero
      he first second right firstSecond firstRight leftRight false
  by_cases rightFirst : right = first
  · subst right
    change volume (definition73SelectedTimeThirdLineContactSet (d := d)
      epsilon first second left true) = 0
    exact definition73SelectedTimeThirdLineContactSet_volume_zero
      he first second left firstSecond (Ne.symm leftFirst) (Ne.symm leftSecond) true
  by_cases rightSecond : right = second
  · subst right
    change volume (definition73SelectedTimeThirdLineContactSet (d := d)
      epsilon first second left false) = 0
    exact definition73SelectedTimeThirdLineContactSet_volume_zero
      he first second left firstSecond (Ne.symm leftFirst) (Ne.symm leftSecond) false
  exact section15SelectedTimePairContactSet_volume_zero_of_disjoint
    he first second left right firstSecond (Ne.symm leftFirst) (Ne.symm rightFirst)
      (Ne.symm leftSecond) (Ne.symm rightSecond) leftRight

/-- ONE full-volume set excludes every other unordered pair, with all
four original line labels quantified after the AE assertion. -/
theorem section15_ae_selectedTime_noOtherPairContact
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ phases : Definition73LinePhaseConfiguration d M ∂volume,
      ∀ first second left right : M.Line,
        first ≠ second → left ≠ right → Sym2.mk left right ≠ Sym2.mk first second →
          phases ∉ section15SelectedTimePairContactSet epsilon first second left right := by
  simp only [ae_all_iff]
  intro first second left right firstSecond leftRight other
  exact measure_eq_zero_iff_ae_notMem.mp
    (section15SelectedTimePairContactSet_volume_zero_of_other
      (d := d) he first second left right firstSecond leftRight other)

/-- Source-restricted finite words preserve the single generic exclusion,
including disjoint ignored contacts, uniformly over all word frontiers. -/
theorem section15_ae_allWords_noOtherPairContact
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Definition73LinePhaseConfiguration d M ∂volume,
      ∀ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
        initial ∈ (definition73ActualCollisionWordBranch he word).source →
          ∀ first second left right : M.Line,
            first ≠ second → left ≠ right → Sym2.mk left right ≠ Sym2.mk first second →
              definition73ActualCollisionWordBranch he word initial ∉
                section15SelectedTimePairContactSet epsilon first second left right :=
  ae_definition73ActualCollisionWordBranch_all_preserve hd he _
    (section15_ae_selectedTime_noOtherPairContact (M := M) (d := d) he)

end

end Boltzmann.Molecule
