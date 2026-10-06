module

public import Boltzmann.HardSphere.Section5ActualMarkedOrbitIntegrable
public import Boltzmann.HardSphere.Definition514IndependentClassChoiceFinite

/-!
# The two actual scalar sums for the next induction layer

These are the original single-class sum and eligible marked-class sum on
each literal root carrier. Their L1 properties follow from the accepted
class contractions and the existing finiteness of those original classes.
The raw marked sum is not yet packaged as a normalized coherent cumulant:
that requires its actual cross-carrier AE law and empty-carrier readback.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition514MarkedExactFAtRootIso
open scoped BigOperators

noncomputable section

/-- The actual next single-particle factor, summing every original T class. -/
def actualNextLayerFactor
    (parameters : Definition57Parameters) (ell : ℕ) (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  ∑' cls : Definition511T parameters ell,
    actualSingleClassOrbitScalar cls two hd positive tau fA phase

/-- The actual raw next cumulant sum, retaining its original literal root
carrier and every eligible AnyRoot marked class. -/
def actualNextLayerRawCumulant
    (parameters : Definition57Parameters) (ell : ℕ) (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (H : Finset ℕ) (z : Definition514RootLabelConfiguration d H) : ℝ :=
  ∑' retained : {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ = H ∧
        Definition514Equation561RetainedClassEligible parameters ell class_},
    actualEligibleMarkedClassOrbitScalar retained two hd positive tau fA cumulant.coherent z

/-- The actual single-class sum is L1 by the genuine finite original class
carrier and the already proved input-to-class L1 theorem. -/
theorem actualNextLayerFactor_integrable
    (parameters : Definition57Parameters) (ell : ℕ) (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA) :
    Integrable (actualNextLayerFactor parameters ell two hd positive tau fA) := by
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  letI : Fintype (Definition511T parameters ell) := Fintype.ofFinite _
  change Integrable (fun phase => ∑' cls : Definition511T parameters ell,
    actualSingleClassOrbitScalar cls two hd positive tau fA phase)
  simp_rw [tsum_fintype]
  exact integrable_finsetSum _ (fun cls _ =>
    actualSingleClassOrbitScalar_integrable cls two hd positive tau f0 finite fA factorL1)

/-- The raw next marked sum is L1 on each original root phase measure,
using exactly the factor and previous-cumulant input L1 premises. -/
theorem actualNextLayerRawCumulant_integrable
    (parameters : Definition57Parameters) (ell : ℕ) (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ H : Finset ℕ, Integrable (cumulant.coherent.value H))
    (H : Finset ℕ) :
    Integrable (actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant H) := by
  letI : Finite {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ = H ∧
        Definition514Equation561RetainedClassEligible parameters ell class_} :=
    definition514Equation561EligibleRetainedClass_finite H
  letI : Fintype {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ = H ∧
        Definition514Equation561RetainedClassEligible parameters ell class_} := Fintype.ofFinite _
  change Integrable (fun z => ∑' retained :
      {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
        definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ = H ∧
          Definition514Equation561RetainedClassEligible parameters ell class_},
    actualEligibleMarkedClassOrbitScalar retained two hd positive tau fA cumulant.coherent z)
  simp_rw [tsum_fintype]
  exact integrable_finsetSum _ (fun retained _ =>
    actualEligibleMarkedClassOrbitScalar_integrable retained two hd positive tau
      f0 finite fA factorL1 cumulant previousL1)

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
