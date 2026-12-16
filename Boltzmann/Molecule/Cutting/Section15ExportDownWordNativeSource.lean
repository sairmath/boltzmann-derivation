module

public import Boltzmann.Molecule.Cutting.Section15WordNativeSource
public import Boltzmann.Molecule.Cutting.Section15ExportDownSelection
public import Boltzmann.Molecule.Cutting.Section15ExportDownNoBPrimitive
public import Boltzmann.Molecule.Cutting.Section15ExportDownNoBLongGrowth

/-!
# Section 15 DOWN exports: Proposition 15.1 on the word component with the (9.23) gaps

Locked arXiv:2408.07818v3: Proposition 15.1 on the actual component selected in
(5.96) (printed p. 177), Proposition 15.10(2) (printed p. 185: "all {33B}
molecules are good"); the lower gaps (9.23) of Proposition 9.3(2) (printed
pp. 78–82).

`section15WordComponent_native_gain_strong` is the twin of
`section15WordComponent_native_gain`, with the same binders and the same
dispatch (primitive profile, long growth, selected crossing case) and the
conclusion `Section15NativeCellGainStrong`: on every combined profile cell of
the actual E-word component, the native tree of Proposition 15.1 has the full
`SeparatedAt` on every `{33B}` leaf.

Nonclaims: nothing about the class molecule, a word or Proposition 6.3 is
asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15
noncomputable section
open Classical Boltzmann.Molecule RawIncidence ComponentRestrictionConstruction
open scoped NNReal

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ExtendedDynamicsCertificate epsilon initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (queryBound : query ≤ (ell : ℝ≥0) * tau.1)
  (noTerminal : ¬ CollisionAt epsilon certificate.trajectory query)
  (input : SubintervalSubsystemBFKInput)

include certificate regular ell ellPositive tau queryBound noTerminal input

local notation "source" => regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound
local notation "wf" => regular.strictPastCollisionWordMoleculeData_wellFormed ell ellPositive tau queryBound

variable (component :
  (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound).incidence.MoleculeComponent)
local notation "target" => componentRestrictionData source wf (Singleton.singleton component)
local notation "actual" => canonicalComponentRestrictionRealization wf (Singleton.singleton component)

/-- **Every native cell of the exact word component, with the full (9.23) gaps on
every `{33B}` leaf.** -/
theorem section15WordComponent_native_gain_strong
    (profile : (target).incidence.Section15CombinedProfile (actual).targetWellFormed.bondOrientation)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d (target).incidence))
    (contained : support ⊆ (target).incidence.section15CombinedCell
      (actual).targetWellFormed.bondOrientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, (target).incidence.Parent a b → z.2 b ≤ z.2 a)
    (Gamma : ℕ)
    (gammaLarge : section15FinalD d * section15FinalScale d (section15FinalD d - 1) < Gamma)
    (rankWindow : (Gamma : ℤ) < (target).incidence.recollisionNumber
        (actual).targetWellFormed.bondOrientation Finset.univ ∧
      (target).incidence.recollisionNumber (actual).targetWellFormed.bondOrientation Finset.univ ≤
        2 * (Gamma : ℤ)) :
    Section15NativeCellGainStrong target d epsilon support := by
  have allC := section15Component_allC wf {component}
    (physicalCollisionWordRawIncidence_isCMolecule regular.strictPastCollisionOrderedPairs)
  have full := section15Component_full wf {component}
    (physicalCollisionWordRawIncidence_isFull regular.strictPastCollisionOrderedPairs)
  have noTwo := section15Component_noTwo wf {component}
    (section15Word_noTwo certificate regular ell ellPositive tau queryBound)
  have native := section15Component_singleton_native wf component
  let orientation := (actual).targetWellFormed.bondOrientation
  by_cases primitive : (target).Section15StrongProfileHasPrimitive
      (actual).targetWellFormed orientation profile.1
  · obtain ⟨inventory, tree, leaves, noEmpty, classified, gain, noB⟩ :=
      (target).section15CombinedCell_primitive_cell_gain_noB (actual).targetWellFormed allC
        full noTwo native orientation profile primitive d epsilon support contained
    exact section15NativeCellGainStrong_of_noB inventory tree leaves noEmpty classified gain noB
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
    d Gamma certificate.dimension_at_least_two gammaLarge rankWindow
  obtain ⟨n, added, A, steps, _, growth, _, transversal, _, _, chain, _, alternatives⟩ := construction
  rcases alternatives with long | crossing
  · obtain ⟨w⟩ := transversal
    obtain ⟨inventory, tree, leaves, noEmpty, classification, _, _, gain, noB⟩ :=
      (target).section15CombinedCell_long_growth_native_gain_noB (actual).targetWellFormed allC
        full noTwo native orientation profile primitive growth w chain d
        certificate.dimension_at_least_two long epsilon support contained ordered
    exact section15NativeCellGainStrong_of_noB inventory tree leaves noEmpty classification gain noB
  · have connections := section15WordComponent_crossing_connections certificate regular
      ell ellPositive tau queryBound noTerminal input actual orientation crossing
    exact (target).section15FinalGrowthSelectedCase_native_gain_strong (actual).targetWellFormed allC
      full noTwo native orientation profile primitive d certificate.dimension_at_least_two
      epsilon support contained ordered (connections.select profile.2)


end
end Boltzmann.HardSphere.Section15
