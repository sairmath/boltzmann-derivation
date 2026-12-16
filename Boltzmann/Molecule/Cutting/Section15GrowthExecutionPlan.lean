module

public import Boltzmann.Molecule.Cutting.Section15GrowthExecutionSingleton

/-!
# A constructed complete growth/cleanup plan

Locked source context: arXiv:2408.07818v3, Proposition 15.1 case (1),
pages 185--186. The plan uses the already constructed Figure 68 chain,
retains each actual one-bond order and chooses real X-zero partners.
Closure cleanup remains explicitly order-qualified (upper-lowest, then
lower-highest). Terminal growth has no fabricated exterior partner.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- A complete plan after closure of the indexed original base. All
stored fields are geometry or legal choices; no output conclusions occur. -/
inductive Section15GrowthExecutionPlan (M : RawIncidence) (h : M.BondOrientationWellFormed) :
    Finset M.Atom → Type
  | finish {A : Finset M.Atom} (added : List M.Atom)
      (growth : M.Section15OneBondGrowth h (M.section15X h A ∪ A) added Finset.univ) :
      Section15GrowthExecutionPlan M h A
  | active {A B : Finset M.Atom} (added : List M.Atom)
      (growth : M.Section15OneBondGrowth h (M.section15X h A ∪ A) added B)
      (w : M.Section15TransversalWitness B) (m : M.Atom)
      (activation : m ∈ M.section15XZero h B)
      (tail : Section15GrowthExecutionPlan M h B) :
      Section15GrowthExecutionPlan M h A

/-- Number of later actual paired growth phases (excluding the initial tree). -/
def Section15GrowthExecutionPlan.activeCount {h : M.BondOrientationWellFormed} {A : Finset M.Atom} :
    M.Section15GrowthExecutionPlan h A → ℕ
  | .finish _ _ => 0
  | .active _ _ _ _ _ tail => 1 + tail.activeCount

/-- Geometric expected two-count from the exact closure atom sets. -/
def Section15GrowthExecutionPlan.twoCount {h : M.BondOrientationWellFormed} {A : Finset M.Atom} :
    M.Section15GrowthExecutionPlan h A → ℕ
  | .finish _ _ => 0
  | .active (B := B) _ _ _ _ _ tail =>
      (M.section15X h B).card - 1 + tail.twoCount

/-- Geometric expected three-count from the same one-bond insertion orders. -/
def Section15GrowthExecutionPlan.threeCount {h : M.BondOrientationWellFormed} {A : Finset M.Atom} :
    M.Section15GrowthExecutionPlan h A → ℕ
  | .finish added _ => added.length
  | .active added _ _ _ _ tail => added.length - 1 + tail.threeCount

/-- The existing exact Figure 68 chain constructs the complete qualified
plan, with the precise number of active stages. No plan is an input. -/
theorem Section15ClosureGrowth.exists_executionPlan
    {h : M.BondOrientationWellFormed}
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A D : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)}
    (chain : M.Section15ClosureGrowth h A steps D) (terminal : D = Finset.univ)
    (w : M.Section15TransversalWitness A) :
    ∃ plan : M.Section15GrowthExecutionPlan h A,
      plan.activeCount + (if A = Finset.univ then 0 else 1) = steps.length := by
  induction chain with
  | nil A =>
      subst A
      have growth : M.Section15OneBondGrowth h (M.section15X h Finset.univ ∪ Finset.univ)
          [] Finset.univ := by
        have closed : M.section15X h Finset.univ ∪ Finset.univ = Finset.univ :=
          Finset.Subset.antisymm (Finset.subset_univ _) Finset.subset_union_right
        rw [closed]
        exact Section15OneBondGrowth.nil Finset.univ
      exact ⟨.finish [] growth, by simp [Section15GrowthExecutionPlan.activeCount]⟩
  | @cons A B D added steps active growth tail ih =>
      have transversal := growth.transversal (M.section15X_union_transversal h top bottom ⟨w⟩)
      obtain ⟨nextWitness⟩ := transversal
      have notFull : A ≠ Finset.univ := by
        intro equal
        obtain ⟨n, member⟩ := Finset.nonempty_iff_ne_empty.mpr active
        have outside := ((M.mem_section15XZero h A n).mp member).1
        exact outside (equal.symm ▸ Finset.mem_univ n)
      by_cases full : B = Finset.univ
      · have finishedGrowth : M.Section15OneBondGrowth h (M.section15X h A ∪ A) added
            Finset.univ := full ▸ growth
        have bound := tail.length_le
        rw [full, terminal] at bound
        have emptyLength : steps.length = 0 := by omega
        exact ⟨.finish added finishedGrowth, by
          simp only [Section15GrowthExecutionPlan.activeCount, ite_eq_right notFull,
            List.length_cons, emptyLength]⟩
      · have nextActive : M.section15XZero h B ≠ ∅ := by
          cases tail with
          | nil => exact False.elim (full terminal)
          | cons activation _ _ => exact activation
        obtain ⟨m, activation⟩ := Finset.nonempty_iff_ne_empty.mpr nextActive
        obtain ⟨nextPlan, count⟩ := ih terminal nextWitness
        refine ⟨.active added growth nextWitness m activation nextPlan, ?_⟩
        simp only [Section15GrowthExecutionPlan.activeCount, ite_eq_right notFull, List.length_cons]
        rw [ite_eq_right full] at count
        omega

end
end Boltzmann.Molecule.RawIncidence
