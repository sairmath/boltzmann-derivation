module

public import Boltzmann.Molecule.Cutting.Section15InitialCutActual

/-!
# Constructed lowest initial tree and its active cutting branch

Locked source: arXiv:2408.07818v3, Proposition 15.1 proof, pages 185--186.
The lowest atom and one-bond insertion order are chosen from the already
proved initial-tree construction, not supplied as output certificates.
For a chosen activation atom in X0(A1), the actual original executor emits
exactly one {4} and one {33A}, with exact remaining original carrier.
The active-case and full-working-carrier qualifications remain explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

/-- Choose the actual lowest-rooted tree and its existing recorded order.
All geometric properties follow from the source construction theorem. -/
def section15InitialCutTree (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (acyclic : M.ParentAcyclic)
    (connected : (M.bondSimpleGraph Finset.univ).Preconnected)
    (nonempty : (Finset.univ : Finset M.Atom).Nonempty) :
    M.Atom × List M.Atom × Finset M.Atom :=
  let existsTree := M.section15_exists_initial_tree orientation acyclic connected nonempty
  (Classical.choose existsTree,
    Classical.choose (Classical.choose_spec existsTree),
    Classical.choose (Classical.choose_spec (Classical.choose_spec existsTree)))

/-- The selected atom, list, and tree are the same witnesses throughout. -/
theorem section15InitialCutTree_spec (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (acyclic : M.ParentAcyclic)
    (connected : (M.bondSimpleGraph Finset.univ).Preconnected)
    (nonempty : (Finset.univ : Finset M.Atom).Nonempty) :
    let chosen := M.section15InitialCutTree orientation acyclic connected nonempty
    M.IsLowestIn Finset.univ chosen.1 ∧
      M.Section15OneBondGrowth orientation {chosen.1} chosen.2.1 chosen.2.2 ∧
      chosen.2.2.Nonempty ∧ M.Section15IsTransversal chosen.2.2 ∧
      (M.bondSimpleGraph chosen.2.2).Preconnected ∧
      M.recollisionNumber orientation chosen.2.2 = 0 ∧
      chosen.2.2.card = 1 + chosen.2.1.length ∧
      (chosen.2.2 = Finset.univ ∨ M.section15XZero orientation chosen.2.2 ≠ ∅) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (M.section15_exists_initial_tree orientation acyclic connected nonempty)))

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical

/-- The actual lowest-rooted initial-tree choice has the exact initial
case-(1) counts whenever that chosen tree has the supplied real activation.
The full-state qualification is not silently added to Proposition 15.1. -/
theorem section15InitialCut_chosen_active_counts (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (orientation : data.incidence.BondOrientationWellFormed)
    (connected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected)
    (nonempty : (Finset.univ : Finset data.incidence.Atom).Nonempty) :
    let chosen := data.incidence.section15InitialCutTree orientation wf.parentAcyclic connected nonempty
    data.incidence.IsLowestIn Finset.univ chosen.1 ∧
      data.incidence.recollisionNumber orientation chosen.2.2 = 0 ∧
      ∀ m ∈ data.incidence.section15XZero orientation chosen.2.2,
        RawIncidence.section15ActualOutputCount
          (fun N => N.PieceIsThirtyThreeA Finset.univ Finset.univ)
          (data.section15InitialCut wf allC chosen.1 m chosen.2.1).outputs = 1 ∧
        RawIncidence.section15ActualOutputCount (fun N => N.PieceIsFour Finset.univ Finset.univ)
          (data.section15InitialCut wf allC chosen.1 m chosen.2.1).outputs = 1 ∧
        (data.incidence.section15GrowthCutPhase m Finset.univ (chosen.1 :: chosen.2.1)).2 =
          Finset.univ \ insert m chosen.2.2 := by
  obtain ⟨lowest, growth, _, transversal, _, rank, _, _⟩ :=
    data.incidence.section15InitialCutTree_spec orientation wf.parentAcyclic connected nonempty
  refine ⟨lowest, rank, ?_⟩
  intro m active
  obtain ⟨w⟩ := transversal
  have counts := data.section15InitialCut_exact_counts wf allC full noTwo orientation growth w active
  exact ⟨counts.1, counts.2, growth.initialCut_exact_remaining wf.linePathWellFormed wf.parentAcyclic
    allC full wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo active⟩

end
end Boltzmann.Molecule.MoleculeData
