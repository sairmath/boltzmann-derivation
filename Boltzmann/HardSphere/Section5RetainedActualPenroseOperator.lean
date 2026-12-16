module

public import Boltzmann.HardSphere.Section5RetainedCanonicalOperator
public import Boltzmann.HardSphere.Section5RetainedBaseActualFactors
public import Boltzmann.HardSphere.Section5RetainedCanonicalBase

/-!
# Actual regular retained Penrose factorization

The retained factor uses its own complete paper weight, sign and geometric
update. Its entire AL-prime multiplier is recomputed on its actual terminal
C-base. The original discarded operator is retained explicitly for the
subsequent complementary C-molecule summation.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)

/-- Equation (5.29)'s complete weight, evaluated using actual retained
contacts and local actual interactions on the retained terminal C-base. -/
def retainedActualPenroseWeight (initial : Definition51FullConfiguration d N) : ℝ :=
  overlapAtomSign (retainedCanonicalOneLayer split).molecule.data *
    paperWeight (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial (retainedCanonicalIndex split) *
    retainedPhysicalAllowedMultiplier split hd positive tau.1 initial small

/-- Complete raw fibers of the retained molecule's actual geometric update. -/
def retainedActualPenroseOperator (density : Definition51FullConfiguration d N → ℝ)
    (output : Definition51FullConfiguration d N) : ℝ :=
  phaseFiberSumReal (canonicalGeometricUpdate (retainedCanonicalOneLayer split)
    (retainedCanonicalDeletion split) (retainedCanonical_labelBounds split) hd positive tau tau.1)
    (fun initial => retainedActualPenroseWeight hd positive tau split small initial * density initial) output

/-- Pointwise replacement of the full original AL-prime multiplier. -/
theorem retainedActualPenroseWeight_eq_canonical (initial : Definition51FullConfiguration d N) :
    retainedActualPenroseWeight hd positive tau split small initial =
      retainedCanonicalSignedWeight hd positive tau split initial := by
  unfold retainedActualPenroseWeight retainedCanonicalSignedWeight
  rw [retainedPhysicalAllowedMultiplier_eq_original split hd positive tau.1 initial small]

/-- The source's original retained block is the actual retained Penrose
operator on one output conull set that works for every density. -/
theorem ae_sourceRetainedOperator_eq_actualPenrose :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        phaseFiberSumReal (sourceRetainedGeometricFlow hd positive tau split.source tau.1)
          (fun initial => sourceRetainedOrderedFactor hd positive tau split initial * density initial) output =
          retainedActualPenroseOperator hd positive tau split small density output := by
  filter_upwards [ae_sourceRetainedOperator_eq_canonical hd positive tau split] with output compare
  intro density
  rw [compare density]
  unfold retainedActualPenroseOperator
  apply tsum_congr
  intro initial
  exact congrArg (fun weight => weight * density initial.1)
    (retainedActualPenroseWeight_eq_canonical hd positive tau split small initial.1).symm

/-- The full actual source term factors through the retained molecule's
own Penrose operator and the original discarded C-block. All regular
factors and dynamics are constructed, and no transport bridge is assumed. -/
theorem ae_physicalSourceClassOperator_eq_actualRetained_comp_discarded :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        physicalSourceClassOperator hd positive split.two_le_Lambda tau
            (definition510Equation525PhysicalExtensionalSourceClass split.source) density output =
          retainedActualPenroseOperator hd positive tau split small
            (fun intermediate => phaseFiberSumReal
              (sourceDiscardedGeometricFlow hd positive tau split.source tau.1)
              (fun initial => sourceDiscardedForestFactor hd positive tau split.source initial * density initial)
              intermediate) output := by
  filter_upwards [ae_physicalSourceClassOperator_eq_ordered_retained_comp_discarded hd positive tau split small,
    ae_sourceRetainedOperator_eq_actualPenrose hd positive tau split small] with output factor compare
  intro density
  exact (factor density).trans (compare _)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
