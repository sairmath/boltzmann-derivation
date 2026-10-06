module

public import Boltzmann.HardSphere.Section5CanonicalOutputIntegrability
public import Boltzmann.HardSphere.Section5CanonicalDeletedBounds
public import Boltzmann.HardSphere.Section5FullErrorRetainedOperator

/-!
# Complete error-majorant output integrability from input L1

Every full original error class supplies its own printed exact cluster caps.
Its own full chronological paper weight is an actual bounded measurable
multiplier, and its actual geometric transfer has joint L1 output on BODY.
The unchanged complementary T transfer acts on the original absolute input.
No membership in an actual creation image is required for these error terms.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The own chronological paper operator on a canonically presented molecule
has L1 output from input L1 and the original printed structural cluster caps. -/
theorem integrable_integral_canonicalPaperOperator
    {d N ell : ℕ} {parameters : Definition57Parameters}
    (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (clusterBounds : Definition57ExactEveryClusterWithinBounds parameters M.molecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (capPositive : 1 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    (index : Definition57ExactPaperOAtomIndexing M)
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
    let weighted := fun initial => paperWeight M boundary hd positive parameters.Lambda parameters.Gamma
      tau.1 initial index * density initial
    Integrable (phaseFiberSumReal (canonicalGeometricUpdate M deleted bounds hd positive tau tau.1) weighted) volume ∧
      (∫ output, phaseFiberSumReal (canonicalGeometricUpdate M deleted bounds hd positive tau tau.1) weighted output) =
        ∫ initial, weighted initial := by
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
  exact integrable_integral_canonicalWeightedOperator M deleted bounds hd positive parameters.Lambda parameters.Gamma
    tau (canonicalDeleted_componentCaps_of_exactBounds M deleted parameters clusterBounds) capPositive _ density
    (fun initial active => paperWeight_ne_zero_clusterSupport M boundary hd positive parameters.Lambda parameters.Gamma
      tau.1 initial index active)
    (integrable_actualPaperWeight_mul M boundary hd positive parameters.Lambda parameters.Gamma capPositive tau
      index density inputL1)

variable {d N ell s : ℕ} {parameters : Definition57Parameters}
  (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (capPositive : 1 ≤ parameters.Lambda) (tau : PositiveLayerWidth)

include capPositive

/-- Each full original error class, independently of any actual-image
predicate, has an integrable own unsigned output for every L1 input. -/
theorem integrable_fullErrorRetainedUnsignedOperator
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    Integrable (fullErrorRetainedUnsignedOperator retained hd positive tau density) volume :=
  (integrable_integral_canonicalPaperOperator (fullErrorRetainedOneLayer retained)
    (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained)
    (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.2.2.1
    hd positive capPositive tau (fullErrorRetainedIndex retained) density inputL1).1

/-- Every complete full error majorant is L1 from the original signed
input's L1, with the full absolute-density complement operator preserved. -/
theorem integrable_fullErrorRetainedComplementMajorant
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    Integrable (fullErrorRetainedComplementMajorant retained hd positive tau density) volume :=
  integrable_fullErrorRetainedUnsignedOperator retained hd positive capPositive tau _
    (integrable_integral_actualSubsetOperator (fullErrorComplementParticles retained)
      hd positive parameters.Lambda parameters.Gamma capPositive tau.1 _ inputL1.abs).1

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
