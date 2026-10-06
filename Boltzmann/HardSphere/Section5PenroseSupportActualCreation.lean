module

public import Boltzmann.HardSphere.Section5ActualChronologicalCreation
public import Boltzmann.HardSphere.Section5ActualPenroseClassExpansion

/-!
# Nonzero actual Penrose terms construct original physical sources

Read the component and selected-edge indicators of the existing complete
forest weight. Their actual support invokes the proved chronological
construction on the normalized original C carrier. Its trace is packaged
in the existing physical source carrier, without another quotient or sum.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

/-- Nonzero FULL forest weight supplies every actual component event and
every selected original positive interaction. The AL factor is retained. -/
theorem actualPenroseForestWeight_ne_zero_support
    {d N ell s Lambda Gamma : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (s_le_N : s ≤ N) (two : 2 ≤ Lambda)
    (forest : Definition510SelectionForest base s_le_N Lambda)
    {initial : Definition51FullConfiguration d N}
    (supported : actualPenroseForestWeight base hd positive Lambda Gamma tau s_le_N two forest initial ≠ 0) :
    (∀ index : Definition55ComponentLabel (definition55AmbientComponentCount base),
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
        ((definition55CanonicalIndexedComponentFamily base).component index) initial) ∧
      ∀ overlap ∈ forest.1, PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial := by
  have components := (mul_ne_zero_iff.mp supported).1
  have selected := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp supported).2).1).2
  constructor
  · intro index
    have factor := (Finset.prod_ne_zero_iff.mp components) index (Finset.mem_univ index)
    by_contra absent
    exact factor (ite_eq_right absent)
  · intro overlap member
    have factor := (Finset.prod_ne_zero_iff.mp selected) overlap member
    by_contra absent
    exact factor ((definition57PropositionIndicator_eq_zero_iff _).mpr absent)

/-- The constructed genuine trace inhabits the EXISTING original physical
source carrier, retaining the exact base, forest and literal created target. -/
def ActualChronologicalCreation.physicalSource
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (base : Definition510Equation525PhysicalBase N ell parameters)
    (forest : Definition510SelectionForest (definition510Equation525PhysicalUnderlyingBase base) s_le_N parameters.Lambda)
    {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon} {tau : PositiveLayerWidth}
    {initial : Definition51FullConfiguration d N}
    {witnesses : (index : Definition55ComponentLabel
        (definition55AmbientComponentCount (definition510Equation525PhysicalUnderlyingBase base))) →
      ActualMoleculeWitness hd positive parameters.Lambda parameters.Gamma tau.1
        ((definition55CanonicalIndexedComponentFamily (definition510Equation525PhysicalUnderlyingBase base)).component index) initial}
    (created : ActualChronologicalCreation (definition510Equation525PhysicalUnderlyingBase base)
      hd positive parameters.Lambda parameters.Gamma tau initial witnesses forest.1) :
    Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N :=
  ⟨base, forest, ⟨created.target, created.overlapSchedule, ⟨created.trace⟩⟩⟩

/-- The actual complete forest term, on ONE original-input conull set,
constructs its chronological target and original physical source. This is
existence on nonzero support, prior to paper-weight equality or summation. -/
theorem ae_nonzeroPenroseForest_actualCreation
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (base : NormalizedPhysicalCRepresentative N ell parameters.Lambda parameters.Gamma)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (s_le_N : s ≤ N) (two : 2 ≤ parameters.Lambda) :
    let original := definition510Equation525PhysicalUnderlyingBase base.1
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ forest : Definition510SelectionForest original s_le_N parameters.Lambda,
        actualPenroseForestWeight original hd positive parameters.Lambda parameters.Gamma tau s_le_N two forest initial ≠ 0 →
          ∃ witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount original)) →
            ActualMoleculeWitness hd positive parameters.Lambda parameters.Gamma tau.1
              ((definition55CanonicalIndexedComponentFamily original).component index) initial,
            Nonempty (ActualChronologicalCreation original hd positive parameters.Lambda parameters.Gamma
              tau initial witnesses forest.1) := by
  dsimp only
  let original := definition510Equation525PhysicalUnderlyingBase base.1
  filter_upwards [ae_exists_actualChronologicalCreation original hd positive parameters.Lambda parameters.Gamma tau
    base.2.1 (definition510Equation525PhysicalUnderlyingBase_linkCount_eq_zero base.1) base.2.2]
    with initial creates
  intro forest supported
  obtain ⟨components, interactions⟩ := actualPenroseForestWeight_ne_zero_support original hd positive tau
    s_le_N two forest supported
  let witnesses := fun index => Classical.choice (components index)
  exact ⟨witnesses, creates witnesses forest.1 interactions⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
