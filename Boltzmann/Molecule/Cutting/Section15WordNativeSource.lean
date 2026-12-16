module

public import Boltzmann.HardSphere.Section15WordCollisionBound
public import Boltzmann.Molecule.Cutting.Section15ComponentNativeSource

/-!
# Native all-case gain for a genuine nongrid word component

Source: Proposition 15.1 on the actual component selected in (5.96).
Every graph, source alternative and cutting tree below is constructed on
the existing canonical complete-component restriction. Fullness, C-only,
NoTwo and native connectedness are derived, not source-oracle inputs.
The original E history supplies both closure bounds at its genuine query;
the chosen closed layer horizon may be larger. No positive prescribed
source at a nongrid horizon, target E certificate, or Q-to-E implication
is introduced.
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

/-- Actual original-history closure bounds imply the source crossing
alternative without postulating a connection count or final gain. -/
theorem section15WordComponent_crossing_connections
    {target : MoleculeData} {components : Finset (source).incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (orientation : target.incidence.BondOrientationWellFormed)
    {A : Finset target.incidence.Atom}
    {steps : List (Finset target.incidence.Atom × Finset target.incidence.Atom × List target.incidence.Atom)}
    (crossing : target.incidence.Section15FinalGrowthSourceCrossing orientation d A steps) :
    target.incidence.Section15FinalGrowthConnectionCase orientation d A steps := by
  obtain ⟨i, hi, before, after, previous, ne, _, conn, active, _, small, _, _, _, _,
    w, plus, minus, side⟩ := crossing
  refine ⟨i, hi, before, after, previous, ne, conn, active, small, w, plus, minus, ?_⟩
  have dimension := certificate.dimension_at_least_two
  have positive := section15FinalScale_positive d dimension i
  rcases side with upper | lower
  · left
    have collision := section15Word_component_upperClosure_card_le_G_connections certificate
      regular ell ellPositive tau queryBound R noTerminal input orientation w
    have strong := section15FinalScale_connection_gt_particle d (section15FinalScale d i)
      _ dimension positive _ upper collision
    exact ⟨strong, (section15FinalScaleParticle_ge d _ dimension positive).trans_lt strong⟩
  · right
    have collision := section15Word_component_lowerClosure_card_le_G_connections certificate
      regular ell ellPositive tau queryBound R noTerminal input orientation w
    have strong := section15FinalScale_connection_gt_particle d (section15FinalScale d i)
      _ dimension positive _ lower collision
    exact ⟨strong, (section15FinalScaleParticle_ge d _ dimension positive).trans_lt strong⟩

variable (component :
  (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound).incidence.MoleculeComponent)
local notation "target" => componentRestrictionData source wf (Singleton.singleton component)
local notation "actual" => canonicalComponentRestrictionRealization wf (Singleton.singleton component)

/-- Construct every native cell's actual tree on the exact word component.
The rank window is the original input window, not a gain-shaped premise. -/
theorem section15WordComponent_native_gain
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
    Section15NativeCellGain target d epsilon support := by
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
  · exact (target).section15CombinedCell_primitive_cell_gain (actual).targetWellFormed allC
      full noTwo native orientation profile primitive d epsilon support contained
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
    obtain ⟨inventory, tree, leaves, noEmpty, classification, _, _, gain⟩ :=
      (target).section15CombinedCell_long_growth_native_gain (actual).targetWellFormed allC
        full noTwo native orientation profile primitive growth w chain d
        certificate.dimension_at_least_two long epsilon support contained ordered
    exact ⟨inventory, tree, leaves, noEmpty, classification, gain⟩
  · have connections := section15WordComponent_crossing_connections certificate regular
      ell ellPositive tau queryBound noTerminal input actual orientation crossing
    exact (target).section15FinalGrowthSelectedCase_native_gain (actual).targetWellFormed allC
      full noTwo native orientation profile primitive d certificate.dimension_at_least_two
      epsilon support contained ordered (connections.select profile.2)

end
end Boltzmann.HardSphere.Section15
