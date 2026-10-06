module

public import Boltzmann.Molecule.Cutting.Section15FinalGrowthCasesCollision
public import Boltzmann.Molecule.Cutting.Section15WeakProfileRestriction

/-!
# Original side and algorithm-threshold selection at the first crossing

Source: arXiv:2408.07818v3, page186, the TRANS / MAINTR Option1 / MAINTR
Option2 alternatives. Top means original XPlus and the UP variants; bottom
means original XMinus and the DOWN variants. The connecting edge identities
are retained. The source weak marks Y1 come from restricting ONE full weak
profile to the actual entry base, with a proved common-cell inclusion.

Only branch qualifications are selected here. This does not supply an
executor's goodness, a source-history realization, or a subcase count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

def section15FinalGrowthConnections (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : Side → Finset M.Edge
  | .top => M.section15UpperConnections h A
  | .bottom => M.section15LowerConnections h A

def section15FinalGrowthActivation (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : Side → Finset M.Atom
  | .top => M.section15XPlusZero h A
  | .bottom => M.section15XMinusZero h A

/-- No independently chosen profile is attached to the selected base. -/
def section15FinalGrowthRestrictedProfile (h : M.BondOrientationWellFormed)
    (profile : M.Section15WeakTest h Finset.univ → Bool) (A : Finset M.Atom) :
    M.Section15WeakTest h A → Bool :=
  profile ∘ M.section15WeakTestInclusion h (Finset.subset_univ A)

theorem section15FinalGrowth_common_weak_cell (h : M.BondOrientationWellFormed)
    (profile : M.Section15WeakTest h Finset.univ → Bool) (A : Finset M.Atom)
    (d : ℕ) (epsilon : ℝ) :
    M.section15WeakCell h d epsilon profile ⊆
      M.section15WeakCell h d epsilon (M.section15FinalGrowthRestrictedProfile h profile A) :=
  M.section15WeakCell_subset_restrict h (Finset.subset_univ A) d epsilon profile

/-- In order: TRANS, MAINTR Option1, or MAINTR Option2, on the indicated
original side. These are exact source branch qualifications, not output
conclusions or assumptions about physical good molecules. -/
def Section15FinalGrowthAlgorithmCases (h : M.BondOrientationWellFormed)
    (d k : ℕ) (A : Finset M.Atom)
    (profile : M.Section15WeakTest h Finset.univ → Bool) (side : Side) : Prop :=
  section15FinalScaleParticle d k < (M.section15FinalGrowthConnections h A side).card ∧
  section15FinalD d * k < (M.section15FinalGrowthConnections h A side).card ∧
  (section15FinalT d * k ≤ (M.section15FinalGrowthActivation h A side).card ∨
    section15FinalT d * k ≤
      (M.section15WeakMarks h (M.section15FinalGrowthRestrictedProfile h profile A)).card ∨
    ((M.section15FinalGrowthActivation h A side).card ≤ section15FinalT d * k ∧
      (M.section15WeakMarks h (M.section15FinalGrowthRestrictedProfile h profile A)).card ≤
        section15FinalT d * k))

theorem section15FinalGrowth_algorithm_cases (h : M.BondOrientationWellFormed)
    (d k : ℕ) (A : Finset M.Atom)
    (profile : M.Section15WeakTest h Finset.univ → Bool) (side : Side)
    (strong : section15FinalScaleParticle d k < (M.section15FinalGrowthConnections h A side).card)
    (large : section15FinalD d * k < (M.section15FinalGrowthConnections h A side).card) :
    M.Section15FinalGrowthAlgorithmCases h d k A profile side := by
  refine ⟨strong, large, ?_⟩
  by_cases active : section15FinalT d * k ≤ (M.section15FinalGrowthActivation h A side).card
  · exact Or.inl active
  right
  by_cases weak : section15FinalT d * k ≤
      (M.section15WeakMarks h (M.section15FinalGrowthRestrictedProfile h profile A)).card
  · exact Or.inl weak
  · exact Or.inr ⟨by omega, by omega⟩

/-- A selected algorithm case on a real first-crossing entry, with its
original carrier, actual transversal witness and preceding rank bounds. -/
def Section15FinalGrowthSelectedCase (h : M.BondOrientationWellFormed)
    (d : ℕ) (A : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom × List M.Atom))
    (profile : M.Section15WeakTest h Finset.univ → Bool) : Prop :=
  ∃ (i : ℕ) (hi : i < steps.length),
    section15FinalGrowthBase A steps i = steps[i].1 ∧
    section15FinalGrowthBase A steps (i + 1) = steps[i].2.1 ∧
    (∀ j ≤ i, M.recollisionNumber h (section15FinalGrowthBase A steps j) <
      (section15FinalScale d j : ℤ)) ∧
    steps[i].1.Nonempty ∧ (M.bondSimpleGraph steps[i].1).Preconnected ∧
    M.section15SourceXZero steps[i].1 ≠ ∅ ∧
    M.recollisionNumber h steps[i].1 < (section15FinalScale d i : ℤ) ∧
    ∃ w : M.Section15TransversalWitness steps[i].1,
      M.section15XPlus h steps[i].1 = M.section15SourceX steps[i].1 ∩ w.plus ∧
      M.section15XMinus h steps[i].1 = M.section15SourceX steps[i].1 ∩ w.minus ∧
      ∃ side, M.Section15FinalGrowthAlgorithmCases h d (section15FinalScale d i)
        steps[i].1 profile side

theorem Section15FinalGrowthConnectionCase.select
    {h : M.BondOrientationWellFormed} {d : ℕ} {A : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)}
    (connection : M.Section15FinalGrowthConnectionCase h d A steps)
    (profile : M.Section15WeakTest h Finset.univ → Bool) :
    M.Section15FinalGrowthSelectedCase h d A steps profile := by
  obtain ⟨i, hi, before, after, previous, ne, conn, active, small, w, plus, minus, side⟩ := connection
  refine ⟨i, hi, before, after, previous, ne, conn, active, small, w, plus, minus, ?_⟩
  rcases side with upper | lower
  · exact ⟨.top, M.section15FinalGrowth_algorithm_cases h d _ _ profile .top upper.1 upper.2⟩
  · exact ⟨.bottom, M.section15FinalGrowth_algorithm_cases h d _ _ profile .bottom lower.1 lower.2⟩

end
end Boltzmann.Molecule.RawIncidence
