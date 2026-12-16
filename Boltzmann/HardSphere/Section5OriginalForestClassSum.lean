module

public import Boltzmann.HardSphere.Section5OriginalForestClassWeight

/-!
# Complete original created-class sum over each actual Penrose forest

Actual chronological creation provides a supported class; actual original
contact uniqueness excludes every other supported class over that forest.
The existing physical created-class carrier is finite. Thus the COMPLETE
class sum equals the original full forest weight with coefficient one.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (base : NormalizedPhysicalCRepresentative N ell parameters.Lambda parameters.Gamma)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)

private theorem ae_supportedOrderedTarget_physicalIso_actualCreation :
    let original := definition510Equation525PhysicalUnderlyingBase base.1
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (forest : Definition510SelectionForest original s_le_N parameters.Lambda)
        (witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount original)) →
          ActualMoleculeWitness hd positive parameters.Lambda parameters.Gamma tau.1
            ((definition55CanonicalIndexedComponentFamily original).component index) initial)
        (created : ActualChronologicalCreation original hd positive parameters.Lambda parameters.Gamma
          tau initial witnesses forest.1)
        (target : Definition510Equation525PhysicalOrderedCreationTarget base.1 s_le_N forest),
        physicalSourceWeight hd positive two tau.1 ⟨base.1, forest, target⟩ initial ≠ 0 →
          Nonempty (PhysicalLabeledMoleculeIso target.1 created.target) := by
  dsimp only
  let original := definition510Equation525PhysicalUnderlyingBase base.1
  filter_upwards [ae_supportedTrace_physicalIso_actualCreation original base.2.1
    (definition510Equation525PhysicalUnderlyingBase_linkCount_eq_zero base.1) base.2.2
    hd positive parameters.Lambda parameters.Gamma tau] with initial unique
  intro forest witnesses created target supported
  let represented := definition510Equation525PhysicalForget ⟨base.1, forest, target⟩
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule represented
  let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary represented
  let indexing := definition510PhysicalCreatedPaperOAtomIndexing two represented
  obtain ⟨schedule, ⟨trace⟩⟩ := target.2
  have paper : paperWeight M boundary.toExactBoundary hd positive parameters.Lambda parameters.Gamma
      tau.1 initial indexing ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp supported).1).2
  rw [definition510PhysicalCreatedCanonicalCarrierBoundary_eq_of_labels represented
    (definition510CreationTrace_labelBounds M trace)] at paper
  exact unique witnesses forest.1 created M schedule trace boundary.clusters.globalDeletion indexing paper

/-- At a nonzero original forest term, exactly one of the EXISTING physical
created classes over that forest carries its complete original weight. -/
theorem ae_originalForestCreatedClassWeight_unique :
    let original := definition510Equation525PhysicalUnderlyingBase base.1
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ forest : Definition510SelectionForest original s_le_N parameters.Lambda,
        actualPenroseForestWeight original hd positive parameters.Lambda parameters.Gamma
          tau s_le_N two forest initial ≠ 0 →
        ∃ cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
          originalForestCreatedClassWeight hd positive two tau.1 base.1 forest cls initial =
            actualPenroseForestWeight original hd positive parameters.Lambda parameters.Gamma
              tau s_le_N two forest initial ∧
          ∀ other, other ≠ cls →
            originalForestCreatedClassWeight hd positive two tau.1 base.1 forest other initial = 0 := by
  dsimp only
  filter_upwards [ae_nonzeroPenroseForest_representedByPhysicalSource (s_le_N := s_le_N) base hd positive two tau,
    ae_originalForestCreatedClassWeight_read (s_le_N := s_le_N) hd positive two tau.1 base.1,
    ae_supportedOrderedTarget_physicalIso_actualCreation (s_le_N := s_le_N) base hd positive two tau]
    with initial existsSource read unique
  intro forest supported
  obtain ⟨witnesses, created, weight⟩ := existsSource forest supported
  let target : Definition510Equation525PhysicalOrderedCreationTarget base.1 s_le_N forest :=
    ⟨created.target, created.overlapSchedule, ⟨created.trace⟩⟩
  let cls := definition510Equation525PhysicalCreatedClass
    (definition510Equation525PhysicalForget ⟨base.1, forest, target⟩)
  refine ⟨cls, (read forest target).trans weight, ?_⟩
  intro other different
  by_contra nonzero
  have member : originalForestCreatedClassHasTrace base.1 forest other := by
    by_contra absent
    exact nonzero (ite_eq_right absent)
  obtain ⟨otherTarget, rfl⟩ := member
  have sourceNonzero : physicalSourceWeight hd positive two tau.1
      ⟨base.1, forest, otherTarget⟩ initial ≠ 0 := by
    rwa [read forest otherTarget] at nonzero
  have iso := unique forest witnesses created otherTarget sourceNonzero
  exact different (Quotient.sound iso)

/-- The COMPLETE original physical created-class sum over each original
forest equals its full signed Penrose weight. Summability follows from the
already proved finite original carrier; no coverage or uniqueness premise
and no additional creation-order sum is supplied. -/
theorem ae_originalForestCreatedClassSum_eq_forestWeight :
    let original := definition510Equation525PhysicalUnderlyingBase base.1
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ forest : Definition510SelectionForest original s_le_N parameters.Lambda,
        Summable (fun cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N =>
          originalForestCreatedClassWeight hd positive two tau.1 base.1 forest cls initial) ∧
        (∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
          originalForestCreatedClassWeight hd positive two tau.1 base.1 forest cls initial) =
            actualPenroseForestWeight original hd positive parameters.Lambda parameters.Gamma
              tau s_le_N two forest initial := by
  dsimp only
  letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  filter_upwards [ae_originalForestCreatedClassWeight_unique (s_le_N := s_le_N) base hd positive two tau,
    ae_originalForestCreatedClassWeight_nonzero_read (s_le_N := s_le_N) hd positive two tau base.1]
    with initial unique nonzeroRead
  intro forest
  refine ⟨Summable.of_finite, ?_⟩
  by_cases absent : actualPenroseForestWeight (definition510Equation525PhysicalUnderlyingBase base.1)
      hd positive parameters.Lambda parameters.Gamma tau s_le_N two forest initial = 0
  · rw [absent]
    have allZero (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) :
        originalForestCreatedClassWeight hd positive two tau.1 base.1 forest cls initial = 0 := by
      by_contra active
      exact active ((nonzeroRead forest cls active).trans absent)
    simp only [allZero, tsum_zero]
  · obtain ⟨cls, weight, outside⟩ := unique forest absent
    rw [tsum_eq_single cls outside]
    exact weight

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
