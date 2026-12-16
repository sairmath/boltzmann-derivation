module

public import Boltzmann.Molecule.Cutting.Section15FinalNativeSelection

/-!
# Same-E source construction gives one actual native cell gain

Source: arXiv:2408.07818v3, Proposition 15.1, pages 177 and 185--186.
The original initial tree and closure-growth chain select the actual long
case or an actual first scale crossing. The latter uses the same original
physical trajectory, particle labels and event realization in Proposition
15.2 before selecting one of the genuine TRANS / MAINTR executors. No
final algorithm case, tree, native classification or Good/Bad count is an
input. The long branch retains the actual D <= steps.length witness.

The prescribed topological reduction, label agreement and same-E
certificate remain explicit INTERNAL source-realization dependencies.
Only the independent pointwise subsystem BFK input is a named external
input. Fullness, NoTwo, native connectedness and the order of the original
physical support are qualified here, not derived from bare Proposition
15.1. The wrapper neither asserts the unrestricted source proposition
nor supplies finite splitting or the exact-root equation (3.20) bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15
open Boltzmann.Molecule
open RawIncidence
open scoped NNReal
noncomputable section
open Classical

/-- Every branch is chosen from the same constructed original growth
chain and the same actual E-history bounds, on one unchanged combined
support cell. In particular the actual long-chain witness is not erased. -/
theorem section15FinalNativeSource
    {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N} {tau terminal : ℝ≥0}
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon trajectory tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (sameTrajectory : certificate.trajectory = trajectory)
    (input : SubintervalSubsystemBFKInput)
    (full : view.data.incidence.IsFull)
    (noTwo : view.data.incidence.NoTwoOvSegments)
    (native : Subsingleton view.data.incidence.MoleculeComponent)
    (orientation : view.data.incidence.BondOrientationWellFormed)
    (profile : view.data.incidence.Section15CombinedProfile orientation)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d view.data.incidence))
    (contained : support ⊆ view.data.incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, view.data.incidence.Parent a b → z.2 b ≤ z.2 a)
    (construction : view.data.incidence.Section15FinalGrowthSourceConstruction orientation d) :
    Section15NativeCellGain view.data d epsilon support := by
  by_cases primitive : view.data.Section15StrongProfileHasPrimitive
      view.wellFormed orientation profile.1
  · exact view.data.section15CombinedCell_primitive_cell_gain view.wellFormed view.isCMolecule
      full noTwo native orientation profile primitive d epsilon support contained
  obtain ⟨n, added, A, steps, _, growth, _, transversal, _, _, chain, _, alternatives⟩ := construction
  rcases alternatives with long | crossing
  · obtain ⟨w⟩ := transversal
    obtain ⟨inventory, tree, leaves, noEmpty, classification, _, _, gain⟩ :=
      view.data.section15CombinedCell_long_growth_native_gain view.wellFormed view.isCMolecule
        full noTwo native orientation profile primitive growth w chain d
        reduction.dimension_at_least_two long epsilon support contained ordered
    exact ⟨inventory, tree, leaves, noEmpty, classification, gain⟩
  · have connections := section15FinalGrowth_crossing_connections view reduction labels
      certificate sameTrajectory input orientation crossing
    exact view.data.section15FinalGrowthSelectedCase_native_gain view.wellFormed
      view.isCMolecule full noTwo native orientation profile primitive d
      reduction.dimension_at_least_two epsilon support contained ordered
      (connections.select profile.2)

/-- The printed gamma/rank window constructs the whole graph chain before
the all-case proof. Native connectedness supplies actual atom-bond
connectedness, and positive original rank supplies a nonempty atom carrier.
No size-to-rank implication or additional nonempty hypothesis is used. -/
theorem section15FinalNativeSource_of_gamma
    {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N} {tau terminal : ℝ≥0}
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon trajectory tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (sameTrajectory : certificate.trajectory = trajectory)
    (input : SubintervalSubsystemBFKInput)
    (full : view.data.incidence.IsFull)
    (noTwo : view.data.incidence.NoTwoOvSegments)
    (native : Subsingleton view.data.incidence.MoleculeComponent)
    (orientation : view.data.incidence.BondOrientationWellFormed)
    (profile : view.data.incidence.Section15CombinedProfile orientation)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d view.data.incidence))
    (contained : support ⊆ view.data.incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, view.data.incidence.Parent a b → z.2 b ≤ z.2 a)
    (Gamma : ℕ)
    (gammaLarge : section15FinalD d * section15FinalScale d (section15FinalD d - 1) < Gamma)
    (rankWindow : (Gamma : ℤ) < view.data.incidence.recollisionNumber orientation Finset.univ ∧
      view.data.incidence.recollisionNumber orientation Finset.univ ≤ 2 * (Gamma : ℤ)) :
    Section15NativeCellGain view.data d epsilon support := by
  let M := view.data.incidence
  have connected := view.data.section15OptionOne_native_bond_preconnected
    view.wellFormed view.isCMolecule native
  have nonempty : (Finset.univ : Finset M.Atom).Nonempty := by
    by_contra empty
    have emptySet : (Finset.univ : Finset M.Atom) = ∅ := Finset.not_nonempty_iff_eq_empty.mp empty
    have zero : M.recollisionNumber orientation Finset.univ = 0 := by
      rw [emptySet]
      simp [recollisionNumber, bondNumberWithin, bondsWithin, M.toy_bondComponentNumber_empty]
    have positive := rankWindow.1
    change (Gamma : ℤ) < M.recollisionNumber orientation Finset.univ at positive
    rw [zero] at positive
    omega
  have construction := M.section15FinalGrowth_source_cases_of_gamma orientation
    view.wellFormed.parentAcyclic view.wellFormed.atomsHaveTwoTopPorts
    view.wellFormed.atomsHaveTwoBottomPorts view.isCMolecule noTwo connected nonempty
    d Gamma reduction.dimension_at_least_two gammaLarge rankWindow
  exact section15FinalNativeSource view reduction labels certificate sameTrajectory input
    full noTwo native orientation profile support contained ordered construction

end
end Boltzmann.HardSphere.Section15
