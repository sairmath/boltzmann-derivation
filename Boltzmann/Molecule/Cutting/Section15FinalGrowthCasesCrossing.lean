module

public import Boltzmann.Molecule.Cutting.Section15FinalGrowthCasesIndex

/-!
# First original-carrier scale crossing in the actual growth chain

Source: arXiv:2408.07818v3, page186, proof of Proposition15.1, case(2).
The ranks are those of the indexed original sets in a real closure-growth
chain. The only global rank input is the explicitly stated lower bound on
rho of the whole original molecule. No rank bound is inferred from size.
The raw closure is a multigraph extension; the subsequent source wrapper
identifies it with Definition15.3 under the explicit all-C and NoTwo input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- One of the two actual oriented closures contains at least half the
undirected closure. No direction is chosen without proving this bound. -/
theorem section15FinalGrowth_closure_half
    (h : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (transversal : M.Section15IsTransversal A) :
    (M.section15X h A).card ≤ 2 * (M.section15XPlus h A).card ∨
      (M.section15X h A).card ≤ 2 * (M.section15XMinus h A).card := by
  obtain ⟨w⟩ := transversal
  obtain ⟨plus, minus⟩ := M.section15X_oriented_eq h top bottom w
  have cover : M.section15X h A ⊆ M.section15XPlus h A ∪ M.section15XMinus h A := by
    intro n hn
    rw [plus, minus]
    rcases w.mem_plus_or_minus (M.section15X_not_mem h A hn) with hp | hm
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hn, hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hn, hm⟩)
  have card := (Finset.card_le_card cover).trans
    (Finset.card_union_le (M.section15XPlus h A) (M.section15XMinus h A))
  omega

/-- A short actual chain reaching a sufficiently high whole rank has a
first crossing at one of its real entries. Index i is printed j=i+1.
The returned sets, closure-rank equation and numerical /20 and /40 bounds
all refer to that same recorded entry on the original atom carrier. -/
theorem Section15ClosureGrowth.long_or_first_crossing
    {h : M.BondOrientationWellFormed} (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)}
    (chain : M.Section15ClosureGrowth h A steps Finset.univ)
    (nonempty : A.Nonempty) (connected : (M.bondSimpleGraph A).Preconnected)
    (transversal : M.Section15IsTransversal A)
    (initialRank : M.recollisionNumber h A = 0)
    (d : ℕ) (dimension : 2 ≤ d)
    (wholeRank : (section15FinalScale d (section15FinalD d - 1) : ℤ) ≤
      M.recollisionNumber h Finset.univ) :
    section15FinalD d ≤ steps.length ∨
      ∃ (i : ℕ) (hi : i < steps.length),
        section15FinalGrowthBase A steps i = steps[i].1 ∧
        section15FinalGrowthBase A steps (i + 1) = steps[i].2.1 ∧
        (∀ j ≤ i, M.recollisionNumber h (section15FinalGrowthBase A steps j) <
          (section15FinalScale d j : ℤ)) ∧
        M.recollisionNumber h steps[i].1 < (section15FinalScale d i : ℤ) ∧
        (section15FinalScale d (i + 1) : ℤ) ≤ M.recollisionNumber h steps[i].2.1 ∧
        M.recollisionNumber h steps[i].2.1 =
          M.recollisionNumber h (steps[i].1 ∪ M.section15X h steps[i].1) ∧
        (section15FinalScale d (i + 1) : ℝ) / 20 ≤ (M.section15X h steps[i].1).card ∧
        ((section15FinalScale d (i + 1) : ℝ) / 40 ≤ (M.section15XPlus h steps[i].1).card ∨
          (section15FinalScale d (i + 1) : ℝ) / 40 ≤ (M.section15XMinus h steps[i].1).card) := by
  by_cases long : section15FinalD d ≤ steps.length
  · exact Or.inl long
  right
  let rank : ℕ → ℕ := fun i =>
    (M.recollisionNumber h (section15FinalGrowthBase A steps i)).toNat
  have initial : rank 0 < section15FinalScale d 0 := by
    simp only [rank, section15FinalGrowthBase_zero, initialRank, Int.toNat_zero]
    exact section15FinalScale_positive d dimension 0
  have terminal : section15FinalScale d steps.length ≤ rank steps.length := by
    have scale := (section15FinalScale_strictMono d dimension).monotone
      (show steps.length ≤ section15FinalD d - 1 from by omega)
    have actual := M.recollisionNumber_eq_natCast_toNat h Finset.univ
    dsimp [rank]
    rw [chain.index_terminal]
    omega
  obtain ⟨i, hi, previous, crossing⟩ :=
    section15FinalScale_first_crossing d rank steps.length initial terminal
  obtain ⟨before, after⟩ := chain.index_entry i hi
  have previousInt (j : ℕ) (hj : j ≤ i) :
      M.recollisionNumber h (section15FinalGrowthBase A steps j) <
        (section15FinalScale d j : ℤ) := by
    rw [M.recollisionNumber_eq_natCast_toNat]
    exact_mod_cast previous j hj
  have rankSmall : M.recollisionNumber h steps[i].1 < (section15FinalScale d i : ℤ) := by
    rw [← before]
    exact previousInt i le_rfl
  have nextLarge : (section15FinalScale d (i + 1) : ℤ) ≤ M.recollisionNumber h steps[i].2.1 := by
    rw [← after, M.recollisionNumber_eq_natCast_toNat]
    exact_mod_cast crossing
  have geometry := chain.entry_geometry acyclic top bottom nonempty connected transversal
    steps[i] (List.getElem_mem hi)
  have actualRank := geometry.2.2.2.2.2.1
  have jump := geometry.2.2.2.2.2.2
  have rankSmallReal : (M.recollisionNumber h steps[i].1 : ℝ) < (section15FinalScale d i : ℝ) := by
    exact_mod_cast rankSmall
  have jumpReal : (section15FinalScaleNext d (section15FinalScale d i) : ℝ) ≤
      (M.recollisionNumber h steps[i].1 : ℝ) + 10 * (M.section15X h steps[i].1).card := by
    have integer : (section15FinalScaleNext d (section15FinalScale d i) : ℤ) ≤
        M.recollisionNumber h steps[i].1 + 10 * ((M.section15X h steps[i].1).card : ℤ) :=
      nextLarge.trans jump
    exact_mod_cast integer
  have size := section15FinalScale_rank_jump d (section15FinalScale d i) dimension
    (section15FinalScale_positive d dimension i) _ _ rankSmallReal jumpReal
  have side : (section15FinalScale d (i + 1) : ℝ) / 40 ≤ (M.section15XPlus h steps[i].1).card ∨
      (section15FinalScale d (i + 1) : ℝ) / 40 ≤ (M.section15XMinus h steps[i].1).card := by
    rcases section15FinalGrowth_closure_half h top bottom geometry.2.1 with hp | hm
    · left
      exact section15FinalScale_large_side d (section15FinalScale d i) dimension
        (section15FinalScale_positive d dimension i) _ _ _ rankSmallReal jumpReal (by exact_mod_cast hp)
    · right
      exact section15FinalScale_large_side d (section15FinalScale d i) dimension
        (section15FinalScale_positive d dimension i) _ _ _ rankSmallReal jumpReal (by exact_mod_cast hm)
  exact ⟨i, hi, before, after, previousInt, rankSmall, nextLarge, actualRank, size, side⟩

end
end Boltzmann.Molecule.RawIncidence
