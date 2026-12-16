module

public import Boltzmann.Molecule.Cutting.Section15FinalNativeSelection
public import Boltzmann.Molecule.Cutting.Section15ExportDownMaintrUpGain
public import Boltzmann.Molecule.Cutting.Section15ExportDownMaintrDnGain
public import Boltzmann.Molecule.Cutting.Section15ExportDownNoBTransDn
public import Boltzmann.Molecule.Cutting.Section15ExportDownNoBTransUp
public import Boltzmann.Molecule.Cutting.Section15ExportDownNoBOptionOne

/-!
# Section 15 DOWN exports: the selected growth case with the full (9.23) gaps

Locked arXiv:2408.07818v3: Proposition 15.1 (printed pp. 177, 186: the selected
side and printed thresholds choose TRANS, MAINTR Option 1 or the selectively
repaired MAINTR Option 2) and Proposition 15.10(2) (printed p. 185: "all {33B}
molecules are good"); the lower gaps (9.23) of Proposition 9.3(2) (printed
pp. 78–82).

`section15FinalGrowthSelectedCase_native_gain_strong` is the twin of
`section15FinalGrowthSelectedCase_native_gain`, with the same dispatch and the
conclusion `Section15NativeCellGainStrong`: TRANS and Option 1 trees have no
`{33B}` leaf (the `_noB` twins), and the selective Option 2 trees have strong
leaves (`section15CombinedCell_selective_up_native_gain_strong` and its DN
twin).

Nonclaims: the selected case is a premise, as in the original.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- **Every literal selected side/threshold case produces the common actual
native gain with the full (9.23) gaps** on the same support. -/
theorem section15FinalGrowthSelectedCase_native_gain_strong (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (native : Subsingleton data.incidence.MoleculeComponent)
    (orientation : data.incidence.BondOrientationWellFormed)
    (profile : data.incidence.Section15CombinedProfile orientation)
    (notPrimitive : ¬ data.Section15StrongProfileHasPrimitive wf orientation profile.1)
    (d : ℕ) (dimension : 2 ≤ d) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (contained : support ⊆ data.incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, data.incidence.Parent a b → z.2 b ≤ z.2 a)
    {initialA : Finset data.incidence.Atom}
    {steps : List (Finset data.incidence.Atom × Finset data.incidence.Atom × List data.incidence.Atom)}
    (selected : data.incidence.Section15FinalGrowthSelectedCase orientation d initialA steps profile.2) :
    Section15NativeCellGainStrong data d epsilon support := by
  obtain ⟨i, hi, _, _, _, nonempty, connected, _, small, w, _, _, side,
    _, connections, alternative⟩ := selected
  let A := steps[i].1
  let k := section15FinalScale d i
  have positive : 1 ≤ k := section15FinalScale_positive d dimension i
  have Klarge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast positive
  have rank : (data.incidence.recollisionNumber orientation A : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast small.le
  have weakSupport : support ⊆ data.incidence.section15WeakCell orientation d epsilon
      (data.incidence.section15FinalGrowthRestrictedProfile orientation profile.2 A) :=
    fun _ member => data.incidence.section15FinalGrowth_common_weak_cell orientation
      profile.2 A d epsilon (contained member).2
  cases side with
  | top =>
    change section15FinalD d * k < (data.incidence.section15UpperConnections orientation A).card
      at connections
    change section15FinalT d * k ≤ (data.incidence.section15XPlusZero orientation A).card ∨
      section15FinalT d * k ≤ (data.incidence.section15WeakMarks orientation
        (data.incidence.section15FinalGrowthRestrictedProfile orientation profile.2 A)).card ∨
      ((data.incidence.section15XPlusZero orientation A).card ≤ section15FinalT d * k ∧
        (data.incidence.section15WeakMarks orientation
          (data.incidence.section15FinalGrowthRestrictedProfile orientation profile.2 A)).card ≤
            section15FinalT d * k) at alternative
    rcases alternative with active | marked | smallBoth
    · have activeReal : (section15FinalT d : ℝ) * (k : ℝ) ≤
          (data.incidence.section15XPlusZero orientation A).card := by exact_mod_cast active
      obtain ⟨inventory, tree, leaves, noEmpty, classified, _, gain, noB⟩ :=
        data.section15TransDn_native_gain_noB wf allC full noTwo native orientation profile notPrimitive
          d dimension epsilon support contained ordered w nonempty connected (k : ℝ) Klarge activeReal rank
      exact section15NativeCellGainStrong_of_noB inventory tree leaves noEmpty classified gain noB
    · have markedReal : (section15FinalT d : ℝ) * (k : ℝ) ≤
          ((data.incidence.section15WeakMarks orientation
            (data.incidence.section15FinalGrowthRestrictedProfile orientation profile.2 A)).card : ℝ) := by
        exact_mod_cast marked
      obtain ⟨inventory, tree, leaves, noEmpty, classified, _, _, gain, noB⟩ :=
        data.section15OptionOne_exists_native_gain_noB wf allC full noTwo native orientation w
          nonempty connected .up d dimension epsilon
          (data.incidence.section15FinalGrowthRestrictedProfile orientation profile.2 A)
          support weakSupport (k : ℝ) Klarge rank markedReal
      exact section15NativeCellGainStrong_of_noB inventory tree leaves noEmpty classified gain noB
    · have upper := section15XPlus_nonempty_of_upperConnections_pos orientation A
        (lt_of_le_of_lt (Nat.zero_le _) connections)
      exact data.section15CombinedCell_selective_up_native_gain_strong wf allC full noTwo orientation
        native profile notPrimitive d epsilon support contained ordered w nonempty connected upper
        dimension (k : ℝ) Klarge (by exact_mod_cast connections.le)
        (by exact_mod_cast smallBoth.1) (by exact_mod_cast smallBoth.2) rank
  | bottom =>
    change section15FinalD d * k < (data.incidence.section15LowerConnections orientation A).card
      at connections
    change section15FinalT d * k ≤ (data.incidence.section15XMinusZero orientation A).card ∨
      section15FinalT d * k ≤ (data.incidence.section15WeakMarks orientation
        (data.incidence.section15FinalGrowthRestrictedProfile orientation profile.2 A)).card ∨
      ((data.incidence.section15XMinusZero orientation A).card ≤ section15FinalT d * k ∧
        (data.incidence.section15WeakMarks orientation
          (data.incidence.section15FinalGrowthRestrictedProfile orientation profile.2 A)).card ≤
            section15FinalT d * k) at alternative
    rcases alternative with active | marked | smallBoth
    · have activeReal : (section15FinalT d : ℝ) * (k : ℝ) ≤
          (data.incidence.section15XMinusZero orientation A).card := by exact_mod_cast active
      obtain ⟨inventory, tree, leaves, noEmpty, classified, _, gain, noB⟩ :=
        data.section15TransUp_native_gain_noB wf allC full noTwo native orientation profile notPrimitive
          d dimension epsilon support contained ordered w nonempty connected (k : ℝ) Klarge activeReal rank
      exact section15NativeCellGainStrong_of_noB inventory tree leaves noEmpty classified gain noB
    · have markedReal : (section15FinalT d : ℝ) * (k : ℝ) ≤
          ((data.incidence.section15WeakMarks orientation
            (data.incidence.section15FinalGrowthRestrictedProfile orientation profile.2 A)).card : ℝ) := by
        exact_mod_cast marked
      obtain ⟨inventory, tree, leaves, noEmpty, classified, _, _, gain, noB⟩ :=
        data.section15OptionOne_exists_native_gain_noB wf allC full noTwo native orientation w
          nonempty connected .down d dimension epsilon
          (data.incidence.section15FinalGrowthRestrictedProfile orientation profile.2 A)
          support weakSupport (k : ℝ) Klarge rank markedReal
      exact section15NativeCellGainStrong_of_noB inventory tree leaves noEmpty classified gain noB
    · have lower := section15XMinus_nonempty_of_lowerConnections_pos orientation A
        (lt_of_le_of_lt (Nat.zero_le _) connections)
      exact data.section15CombinedCell_selective_dn_native_gain_strong wf allC full noTwo orientation
        native profile notPrimitive d epsilon support contained ordered w nonempty connected lower
        dimension (k : ℝ) Klarge (by exact_mod_cast connections.le)
        (by exact_mod_cast smallBoth.1) (by exact_mod_cast smallBoth.2) rank


end
end Boltzmann.Molecule.MoleculeData
