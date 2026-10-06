module

public import Boltzmann.Molecule.Cutting.Section15FinalGrowthCasesSelection
public import Boltzmann.Molecule.Cutting.Section15FinalGrowthCasesSelectionGrowth

/-!
# Constructed long execution or selected first-crossing case on one E history

Source: arXiv:2408.07818v3, pages185–186, Proposition15.1's two cases.
The long branch supplies the actual original complete growth execution;
the short branch supplies the same original first-crossing entry, genuine
large connection side, and original TRANS / MAINTR threshold alternatives.

Scope: full original working carrier, explicit structural NoTwo, and an
explicit same-E prescribed reduction/particle-label agreement. Obtaining
that realization from the source-supported molecule remains INTERNAL open
work, not an external axiom. The pointwise subsystem BFK input is explicit.
The long margin concerns shapes, not physical good/bad classes. The short
branch is selection only, not an executor-goodness or subcase-count result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open RawIncidence

/-- The selected cases retain their actual constructed lowest atom, initial
growth, full chain and its size bound. The long output is not arbitrary. -/
def Section15FinalGrowthActualCases (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (h : data.incidence.BondOrientationWellFormed) (d : ℕ)
    (profile : data.incidence.Section15WeakTest h Finset.univ → Bool) : Prop :=
  ∃ (n : data.incidence.Atom) (added : List data.incidence.Atom)
    (A : Finset data.incidence.Atom)
    (steps : List (Finset data.incidence.Atom × Finset data.incidence.Atom × List data.incidence.Atom))
    (growth : data.incidence.Section15OneBondGrowth h {n} added A)
    (w : data.incidence.Section15TransversalWitness A),
    data.incidence.IsLowestIn Finset.univ n ∧ A.Nonempty ∧
    data.incidence.recollisionNumber h A = 0 ∧
    data.incidence.Section15ClosureGrowth h A steps Finset.univ ∧
    added.length + steps.length + 1 ≤ data.incidence.atomCount ∧
    (data.Section15FinalGrowthLongOutput wf allC full noTwo growth w d steps.length ∨
      data.incidence.Section15FinalGrowthSelectedCase h d A steps profile)

end
end Boltzmann.Molecule.MoleculeData

namespace Boltzmann.HardSphere.Section15
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

theorem section15FinalGrowth_sameE_cases
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (sameTrajectory : certificate.trajectory = gamma)
    (input : SubintervalSubsystemBFKInput)
    (full : view.data.incidence.IsFull) (noTwo : view.data.incidence.NoTwoOvSegments)
    (orientation : view.data.incidence.BondOrientationWellFormed)
    (construction : view.data.incidence.Section15FinalGrowthSourceConstruction orientation d)
    (profile : view.data.incidence.Section15WeakTest orientation Finset.univ → Bool) :
    view.data.Section15FinalGrowthActualCases view.wellFormed view.isCMolecule full noTwo
      orientation d profile := by
  obtain ⟨n, added, A, steps, lowest, growth, ne, trans, _, rank, chain, bound, branch⟩ := construction
  obtain ⟨w⟩ := trans
  refine ⟨n, added, A, steps, growth, w, lowest, ne, rank, chain, bound, ?_⟩
  rcases branch with long | crossing
  · exact Or.inl (view.data.section15FinalGrowth_long_actual view.wellFormed view.isCMolecule
      full noTwo growth w chain d reduction.dimension_at_least_two long)
  · exact Or.inr ((section15FinalGrowth_crossing_connections view reduction labels certificate
      sameTrajectory input orientation crossing).select profile)

/-- From the actual source rank window and unchanged chosen gamma, construct
the original graph chain and resolve the two cases on the same E history. -/
theorem section15FinalGrowth_sameE_cases_of_gamma
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (sameTrajectory : certificate.trajectory = gamma)
    (input : SubintervalSubsystemBFKInput)
    (full : view.data.incidence.IsFull) (noTwo : view.data.incidence.NoTwoOvSegments)
    (orientation : view.data.incidence.BondOrientationWellFormed)
    (connected : (view.data.incidence.bondSimpleGraph Finset.univ).Preconnected)
    (nonempty : (Finset.univ : Finset view.data.incidence.Atom).Nonempty)
    (Gamma : ℕ)
    (gammaLarge : section15FinalD d * section15FinalScale d (section15FinalD d - 1) < Gamma)
    (rankWindow : (Gamma : ℤ) < view.data.incidence.recollisionNumber orientation Finset.univ ∧
      view.data.incidence.recollisionNumber orientation Finset.univ ≤ 2 * (Gamma : ℤ))
    (profile : view.data.incidence.Section15WeakTest orientation Finset.univ → Bool) :
    view.data.Section15FinalGrowthActualCases view.wellFormed view.isCMolecule full noTwo
      orientation d profile := by
  have construction := view.data.incidence.section15FinalGrowth_source_cases_of_gamma
    orientation view.wellFormed.parentAcyclic view.wellFormed.atomsHaveTwoTopPorts
    view.wellFormed.atomsHaveTwoBottomPorts view.isCMolecule noTwo connected nonempty
    d Gamma reduction.dimension_at_least_two gammaLarge rankWindow
  exact section15FinalGrowth_sameE_cases view reduction labels certificate sameTrajectory
    input full noTwo orientation construction profile

end
end Boltzmann.HardSphere.Section15
