module

public import Boltzmann.Molecule.Cutting.Section15NativeCellGain
public import Boltzmann.Molecule.Cutting.Section15FinalGrowthCasesSelection

/-!
# Dispatch a real selected Section 15 growth case on its original cell

Source: Proposition 15.1, page 186. The selected original entry supplies
its actual nonempty connected base, transversal witness, side and printed
integer thresholds. These select an existing real TRANS, MAINTR Option 1
or selectively repaired MAINTR Option 2 tree and native inventory, all on
the same original combined-cell support. No profile, trajectory, reader
or edge carrier is reversed. This adapter takes a proved selected case;
constructing that case from the same physical history belongs upstream.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- A positive original upper-bond count contains an actual upper atom. -/
theorem section15XPlus_nonempty_of_upperConnections_pos
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (positive : 0 < (M.section15UpperConnections orientation A).card) :
    (M.section15XPlus orientation A).Nonempty := by
  obtain ⟨edge, member⟩ := Finset.card_pos.mp positive
  obtain ⟨atom, present, _⟩ := (M.mem_section15UpperConnections orientation A edge).mp member
  exact ⟨atom, present⟩

/-- A positive original lower-bond count contains an actual lower atom. -/
theorem section15XMinus_nonempty_of_lowerConnections_pos
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (positive : 0 < (M.section15LowerConnections orientation A).card) :
    (M.section15XMinus orientation A).Nonempty := by
  obtain ⟨edge, member⟩ := Finset.card_pos.mp positive
  obtain ⟨atom, present, _⟩ := (Finset.mem_filter.mp member).2
  exact ⟨atom, present⟩

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- Every literal selected side/threshold case produces the common
actual native gain on the same support. The source qualifiers and the
nonprimitive branch are explicit; no output-count premise is introduced. -/
theorem section15FinalGrowthSelectedCase_native_gain (data : MoleculeData)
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
    Section15NativeCellGain data d epsilon support := by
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
      obtain ⟨inventory, tree, leaves, noEmpty, classified, _, gain⟩ :=
        data.section15TransDn_native_gain wf allC full noTwo native orientation profile notPrimitive
          d dimension epsilon support contained ordered w nonempty connected (k : ℝ) Klarge activeReal rank
      exact ⟨inventory, tree, leaves, noEmpty, classified, gain⟩
    · have markedReal : (section15FinalT d : ℝ) * (k : ℝ) ≤
          ((data.incidence.section15WeakMarks orientation
            (data.incidence.section15FinalGrowthRestrictedProfile orientation profile.2 A)).card : ℝ) := by
        exact_mod_cast marked
      obtain ⟨inventory, tree, leaves, noEmpty, classified, _, _, gain⟩ :=
        data.section15OptionOne_exists_native_gain wf allC full noTwo native orientation w
          nonempty connected .up d dimension epsilon
          (data.incidence.section15FinalGrowthRestrictedProfile orientation profile.2 A)
          support weakSupport (k : ℝ) Klarge rank markedReal
      exact ⟨inventory, tree, leaves, noEmpty, classified, gain⟩
    · have upper := section15XPlus_nonempty_of_upperConnections_pos orientation A
        (lt_of_le_of_lt (Nat.zero_le _) connections)
      exact data.section15CombinedCell_selective_up_native_gain wf allC full noTwo orientation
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
      obtain ⟨inventory, tree, leaves, noEmpty, classified, _, gain⟩ :=
        data.section15TransUp_native_gain wf allC full noTwo native orientation profile notPrimitive
          d dimension epsilon support contained ordered w nonempty connected (k : ℝ) Klarge activeReal rank
      exact ⟨inventory, tree, leaves, noEmpty, classified, gain⟩
    · have markedReal : (section15FinalT d : ℝ) * (k : ℝ) ≤
          ((data.incidence.section15WeakMarks orientation
            (data.incidence.section15FinalGrowthRestrictedProfile orientation profile.2 A)).card : ℝ) := by
        exact_mod_cast marked
      obtain ⟨inventory, tree, leaves, noEmpty, classified, _, _, gain⟩ :=
        data.section15OptionOne_exists_native_gain wf allC full noTwo native orientation w
          nonempty connected .down d dimension epsilon
          (data.incidence.section15FinalGrowthRestrictedProfile orientation profile.2 A)
          support weakSupport (k : ℝ) Klarge rank markedReal
      exact ⟨inventory, tree, leaves, noEmpty, classified, gain⟩
    · have lower := section15XMinus_nonempty_of_lowerConnections_pos orientation A
        (lt_of_le_of_lt (Nat.zero_le _) connections)
      exact data.section15CombinedCell_selective_dn_native_gain wf allC full noTwo orientation
        native profile notPrimitive d epsilon support contained ordered w nonempty connected lower
        dimension (k : ℝ) Klarge (by exact_mod_cast connections.le)
        (by exact_mod_cast smallBoth.1) (by exact_mod_cast smallBoth.2) rank

end
end Boltzmann.Molecule.MoleculeData
