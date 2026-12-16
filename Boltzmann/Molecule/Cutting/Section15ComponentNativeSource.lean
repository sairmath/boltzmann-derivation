module

public import Boltzmann.Molecule.Cutting.Section15ComponentFinalGrowth
public import Boltzmann.Molecule.Cutting.Section15FinalNativeSelection
public import Boltzmann.Molecule.Section15ComponentQualification
public import Boltzmann.Molecule.Section15PhysicalNoTwoPrescribed

/-!
# Actual native cell gain for one original complete component

Source: Proposition 15.1 and the connected-component selection in (5.96).
The target is the existing canonical SINGLE complete-component restriction.
Its full, C-only, NoTwo and native-connected properties are derived from the
original source and actual restriction. Its closure collision bounds use
the SAME original ambient E trajectory, including all discarded components.

Neither ambient native connectedness nor a target trajectory reduction or
target E-certificate is assumed. The gamma endpoint constructs the original
graph alternatives and actual tree, rather than taking a gain/case premise.
This is not yet a top-layer/window restriction or exact-root (3.20) bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15
open Boltzmann.Molecule RawIncidence ComponentRestrictionConstruction
open scoped NNReal
noncomputable section
open Classical

variable {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N} {tau terminal : ℝ≥0}
  (view : Definition43PositiveCMoleculePrefixView N)
  (reduction : PrescribedTopologicalReduction view.data epsilon trajectory tau terminal)
  (labels : Definition43PositiveParticleLabelAgreement view reduction)
  {initial : Configuration d N} (certificate : ExtendedDynamicsCertificate epsilon initial)
  (sameTrajectory : certificate.trajectory = trajectory) (input : SubintervalSubsystemBFKInput)
  (full : view.data.incidence.IsFull) (component : view.data.incidence.MoleculeComponent)

local notation "target" => componentRestrictionData view.data view.wellFormed (Singleton.singleton component)
local notation "actual" => canonicalComponentRestrictionRealization view.wellFormed (Singleton.singleton component)

include view reduction labels certificate sameTrajectory input full component

/-- Actual primitive, long-growth or crossing execution on the exact target
cell, with crossings controlled in the unchanged ambient E-history. -/
theorem section15ComponentNativeSource
    (orientation : (target).incidence.BondOrientationWellFormed)
    (profile : (target).incidence.Section15CombinedProfile orientation)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d (target).incidence))
    (contained : support ⊆ (target).incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, (target).incidence.Parent a b → z.2 b ≤ z.2 a)
    (construction : (target).incidence.Section15FinalGrowthSourceConstruction orientation d) :
    Section15NativeCellGain target d epsilon support := by
  have allC := section15Component_allC view.wellFormed {component} view.isCMolecule
  have targetFull := section15Component_full view.wellFormed {component} full
  have noTwo := section15Component_noTwo view.wellFormed {component}
    (reduction.section15PhysicalNoTwo view.isCMolecule)
  have native := section15Component_singleton_native view.wellFormed component
  by_cases primitive : (target).Section15StrongProfileHasPrimitive
      (actual).targetWellFormed orientation profile.1
  · exact (target).section15CombinedCell_primitive_cell_gain (actual).targetWellFormed allC
      targetFull noTwo native orientation profile primitive d epsilon support contained
  obtain ⟨n, added, A, steps, _, growth, _, transversal, _, _, chain, _, alternatives⟩ := construction
  rcases alternatives with long | crossing
  · obtain ⟨w⟩ := transversal
    obtain ⟨inventory, tree, leaves, noEmpty, classification, _, _, gain⟩ :=
      (target).section15CombinedCell_long_growth_native_gain (actual).targetWellFormed allC
        targetFull noTwo native orientation profile primitive growth w chain d
        reduction.dimension_at_least_two long epsilon support contained ordered
    exact ⟨inventory, tree, leaves, noEmpty, classification, gain⟩
  · have connections := section15ComponentFinalGrowth_crossing_connections view reduction labels
      certificate sameTrajectory input actual orientation crossing
    exact (target).section15FinalGrowthSelectedCase_native_gain (actual).targetWellFormed allC
      targetFull noTwo native orientation profile primitive d reduction.dimension_at_least_two
      epsilon support contained ordered (connections.select profile.2)

/-- The original rank window constructs a nonempty connected target graph
and every algorithm alternative. No atom is chosen in the ambient spectators. -/
theorem section15ComponentNativeSource_of_gamma
    (orientation : (target).incidence.BondOrientationWellFormed)
    (profile : (target).incidence.Section15CombinedProfile orientation)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d (target).incidence))
    (contained : support ⊆ (target).incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, (target).incidence.Parent a b → z.2 b ≤ z.2 a)
    (Gamma : ℕ)
    (gammaLarge : section15FinalD d * section15FinalScale d (section15FinalD d - 1) < Gamma)
    (rankWindow : (Gamma : ℤ) < (target).incidence.recollisionNumber orientation Finset.univ ∧
      (target).incidence.recollisionNumber orientation Finset.univ ≤ 2 * (Gamma : ℤ)) :
    Section15NativeCellGain target d epsilon support := by
  have allC := section15Component_allC view.wellFormed {component} view.isCMolecule
  have noTwo := section15Component_noTwo view.wellFormed {component}
    (reduction.section15PhysicalNoTwo view.isCMolecule)
  have native := section15Component_singleton_native view.wellFormed component
  have connected := (target).section15OptionOne_native_bond_preconnected
    (actual).targetWellFormed allC native
  have nonempty : (Finset.univ : Finset (target).incidence.Atom).Nonempty := by
    by_contra empty
    have emptySet : (Finset.univ : Finset (target).incidence.Atom) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp empty
    have zero : (target).incidence.recollisionNumber orientation Finset.univ = 0 := by
      rw [emptySet]
      simp [recollisionNumber, bondNumberWithin, bondsWithin,
        (target).incidence.toy_bondComponentNumber_empty]
    have positive := rankWindow.1
    rw [zero] at positive
    omega
  have construction := (target).incidence.section15FinalGrowth_source_cases_of_gamma orientation
    (actual).targetWellFormed.parentAcyclic (actual).targetWellFormed.atomsHaveTwoTopPorts
    (actual).targetWellFormed.atomsHaveTwoBottomPorts allC noTwo connected nonempty
    d Gamma reduction.dimension_at_least_two gammaLarge rankWindow
  exact section15ComponentNativeSource view reduction labels certificate sameTrajectory input
    full component orientation profile support contained ordered construction

end
end Boltzmann.HardSphere.Section15
