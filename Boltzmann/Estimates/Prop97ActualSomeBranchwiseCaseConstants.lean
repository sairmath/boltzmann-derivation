module

public import Boltzmann.Estimates.Prop97QualifiedInterface

/-!
# Keep the selected constants and pay the actual SOME branchwise cases

The existing E/sparse common numerical choice is reused. Only its caseBase
is raised to the actual branchwise fee 2^36. The update is made before the
E/sparse epsilon choice and does not select K, C12, C13, Cstar, a tally,
a classifier, a profile, a program or a Word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Boltzmann.Molecule

/-- Preserve the already selected numerical packet and include the real
SOME fee. The maximum also keeps any larger shared large-root case base. -/
def q97ActualSomeBranchwiseCaseConstants (constants : CombinationConstants) :
    CombinationConstants :=
  { constants with
    caseBase := max constants.caseBase (68719476736 : ℝ)
    caseBase_one := constants.caseBase_one.trans (le_max_left _ _) }

/-- Exact scalar fields for the final mixed program table. Its actual fee
can read 2^36<=caseBase; kappaE, all gain/root payments and the logarithmic
fee continue to read the identical C12/C13/Cstar values. -/
theorem q97_actual_some_branchwise_case_constants_readback
    (constants : CombinationConstants) :
    let next := q97ActualSomeBranchwiseCaseConstants constants
    constants.caseBase ≤ next.caseBase ∧
      (68719476736 : ℝ) ≤ next.caseBase ∧
      next.cTwelve = constants.cTwelve ∧
      next.cThirteen = constants.cThirteen ∧
      next.cStar = constants.cStar := by
  exact ⟨le_max_left _ _, le_max_right _ _, rfl, rfl, rfl⟩

/-- With the published half E/sparse base, the new base is literally 2^36,
independent of L. No new choice of the other constants is performed. -/
theorem q97_actual_some_branchwise_case_constants_fixed_base
    (constants : CombinationConstants) (original : constants.caseBase = (268435456 : ℝ)) :
    (q97ActualSomeBranchwiseCaseConstants constants).caseBase = (68719476736 : ℝ) := by
  have paid : constants.caseBase ≤ (68719476736 : ℝ) := by
    rw [original]
    norm_num
  exact max_eq_right paid

/-- The actual original-atom fee from the branchwise consumer is paid by
this SAME updated counting base; no Word/cardinal bound is a premise. -/
theorem q97_actual_some_branchwise_case_constants_fee
    (constants : CombinationConstants) (source : InitialGainMolecule) (epsilon : ℝ) :
    (68719476736 : ℝ) ^ source.molecule.data.incidence.atomCount *
        |Real.log epsilon| ^ (constants.cStar * (source.definition71Rho : ℝ)) ≤
      (q97ActualSomeBranchwiseCaseConstants constants).caseBase ^
          source.molecule.data.incidence.atomCount *
        |Real.log epsilon| ^
          ((q97ActualSomeBranchwiseCaseConstants constants).cStar * (source.definition71Rho : ℝ)) := by
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 68719476736)
      (le_max_right _ _) source.molecule.data.incidence.atomCount)
    (Real.rpow_nonneg (abs_nonneg _) _)

/-- The true estimate is definitionally unchanged for both genuine factor
families. Raising the counting base changes neither errorLoss nor Nine. -/
theorem q97_actual_some_branchwise_case_constants_nine
    (constants : CombinationConstants)
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    NineFiftyOne (q97ActualSomeBranchwiseCaseConstants constants).toConstants input word leaf ↔
      NineFiftyOne constants.toConstants input word leaf := Iff.rfl

end Boltzmann.HardSphere.Proposition97Qualified
