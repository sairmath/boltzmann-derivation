module

public import Boltzmann.HardSphere.Section5UniformCreatedWeightPresentation

/-!
# Original created classes lying over one original forest

Restrict the existing physical created-class carrier to targets admitting
the original base and forest trace. There is no creation-order sum and no
new quotient. Each retained class carries its existing complete weight.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

/-- The existing created class has a trace over this literal original base and forest. -/
def originalForestCreatedClassHasTrace
    (base : Definition510Equation525PhysicalBase N ell parameters)
    (forest : Definition510SelectionForest (definition510Equation525PhysicalUnderlyingBase base)
      s_le_N parameters.Lambda)
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) : Prop :=
  ∃ target : Definition510Equation525PhysicalOrderedCreationTarget base s_le_N forest,
    definition510Equation525PhysicalCreatedClass (definition510Equation525PhysicalForget ⟨base, forest, target⟩) = cls

/-- The full original weight on the existing class, restricted to this forest's actual targets. -/
def originalForestCreatedClassWeight
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : ℝ≥0)
    (base : Definition510Equation525PhysicalBase N ell parameters)
    (forest : Definition510SelectionForest (definition510Equation525PhysicalUnderlyingBase base)
      s_le_N parameters.Lambda)
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N)
    (initial : Definition51FullConfiguration d N) : ℝ :=
  if originalForestCreatedClassHasTrace base forest cls then
    physicalCreatedWeight hd positive two tau cls.out initial else 0

/-- ONE input conull set reads the class weight through EVERY literal
target over the fixed base and any original forest, including input-dependent targets. -/
theorem ae_originalForestCreatedClassWeight_read
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : ℝ≥0)
    (base : Definition510Equation525PhysicalBase N ell parameters) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (forest : Definition510SelectionForest (definition510Equation525PhysicalUnderlyingBase base)
          s_le_N parameters.Lambda)
        (target : Definition510Equation525PhysicalOrderedCreationTarget base s_le_N forest),
        originalForestCreatedClassWeight hd positive two tau base forest
          (definition510Equation525PhysicalCreatedClass
            (definition510Equation525PhysicalForget ⟨base, forest, target⟩)) initial =
          physicalSourceWeight hd positive two tau ⟨base, forest, target⟩ initial := by
  filter_upwards [ae_physicalCreatedWeight_all_presentations (N := N) (ell := ell) (s_le_N := s_le_N)
    hd positive two tau] with initial comparison
  intro forest target
  let actual := definition510Equation525PhysicalForget ⟨base, forest, target⟩
  let cls := definition510Equation525PhysicalCreatedClass actual
  have member : originalForestCreatedClassHasTrace base forest cls := ⟨target, rfl⟩
  rw [originalForestCreatedClassWeight, ite_eq_left member, physicalSourceWeight_eq_createdWeight]
  exact comparison cls.out actual (Quotient.mk_out
    (s := definition510Equation525PhysicalCreatedRepresentativeSetoid N ell s parameters s_le_N) actual)

/-- Every nonzero class term over this forest has the COMPLETE original
forest weight, on one input conull set before all forests and classes. -/
theorem ae_originalForestCreatedClassWeight_nonzero_read
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    (base : Definition510Equation525PhysicalBase N ell parameters) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (forest : Definition510SelectionForest (definition510Equation525PhysicalUnderlyingBase base)
          s_le_N parameters.Lambda)
        (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N),
        originalForestCreatedClassWeight hd positive two tau.1 base forest cls initial ≠ 0 →
          originalForestCreatedClassWeight hd positive two tau.1 base forest cls initial =
            actualPenroseForestWeight (definition510Equation525PhysicalUnderlyingBase base)
              hd positive parameters.Lambda parameters.Gamma tau s_le_N two forest initial := by
  filter_upwards [ae_originalForestCreatedClassWeight_read hd positive two tau.1 base] with initial read
  intro forest cls supported
  have member : originalForestCreatedClassHasTrace base forest cls := by
    by_contra absent
    exact supported (ite_eq_right absent)
  obtain ⟨target, rfl⟩ := member
  rw [read forest target] at supported ⊢
  exact physicalSourceWeight_ne_zero_eq_forestWeight hd positive two tau ⟨base, forest, target⟩ initial supported

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
