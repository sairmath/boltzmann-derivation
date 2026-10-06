module

public import Boltzmann.HardSphere.Section15FiniteAECanonicalSelection
public import Boltzmann.Molecule.Section15PrescribedAssembledCertificate

/-!
# Actual selected trajectories recover the original associated reduction

Source: arXiv:2408.07818v3, Definitions 3.8, 3.15--3.17 and 3.22.
The selected rule is precisely the computed history Boolean. The ordinary
AE finite-existence input remains explicit and is not proved by the single
geometric construction. Nevertheless, every concrete regular assembled
initial state lies in the selector's good set by its OWN global finite
certificate, not by specializing that AE input to an arbitrary point.

The jointly chosen finite certificate equals the SAME whole assembled
trajectory. The conclusion uses the existing literal
reducesByAssociatedTopologicalReductionCertificate predicate and its
original constructed reduction, not a replacement indicator predicate.

The AE selector is not a legacy total realization, is not identified with
the zero-layer oracle, and is not inserted into moleculeReductionIndicator.
Measurability and the remaining total-versus-AE indicator interface are
separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false

namespace Boltzmann.Molecule.MoleculeData.WellFormed
noncomputable section
open Classical HardSphere MeasureTheory
open scoped NNReal

variable {data : MoleculeData} {d : ℕ}
  (wf : data.WellFormed) (dimension : 2 ≤ d) (lowest : 1 ≤ data.layers.bounds.ellLo)
  (labels : NormalizedLineLabeling data.incidence)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon)
  (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
  (allC : data.IsCMolecule)
  (regularState : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
  (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
  (injective : Function.Injective state.2)
  (input : ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
    ∃ certificate : ModifiedDynamicsCertificate epsilon
      (section15PrescribedHistoryGoverning labels) initial,
      ∀ horizon : ℝ≥0, (collisionTimesUpTo epsilon certificate.trajectory horizon).Finite)

local notation "origin" => ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
local notation "shifted" => (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
local notation "gamma" => wf.linePathWellFormed.definition73AssembledTrajectory
  labels (shifted).1 (shifted).2
local notation "assembly" => wf.section15PrescribedAssembledCertificate
  dimension lowest labels presentations tau positive state allC regularState domain injective
local notation "selection" => section15FiniteAECanonicalSelection input

include dimension lowest presentations positive allC regularState domain injective

/-- The concrete source is pointwise good because its explicit assembled
certificate supplies the required finiteness witness. -/
theorem section15PrescribedSelectedAssembly_initial_not_mem :
    gamma 0 ∉ (selection).exceptional := by
  apply (section15FiniteAECanonicalSelection_not_mem_iff input (gamma 0)).mpr
  exact ⟨assembly, fun horizon =>
    (wf.section15PrescribedAssembledCertificate_regular dimension lowest labels presentations
      tau positive state allC regularState domain injective horizon).collisionTimesFinite⟩

local notation "outside" => wf.section15PrescribedSelectedAssembly_initial_not_mem
  dimension lowest labels presentations tau positive state allC regularState domain injective input
local notation "selected" => (selection).certificate (gamma 0) outside

/-- Every query agrees, hence the selected whole trajectory is literally
the original assembly, not merely an AE or endpoint identity. -/
theorem section15PrescribedSelectedAssembly_trajectory :
    (selected).trajectory = gamma := by
  exact section15FiniteAECanonicalSelection_trajectory_eq input assembly
    (fun horizon =>
      (wf.section15PrescribedAssembledCertificate_regular dimension lowest labels presentations
        tau positive state allC regularState domain injective horizon).collisionTimesFinite) outside

/-- The actual selected raw map at this point has the original output for
every fallback, since the pointwise good-set proof is already constructed. -/
theorem section15PrescribedSelectedAssembly_flowMapWithFallback
    (fallback : ℝ≥0 → Configuration d data.incidence.lineCount →
      Configuration d data.incidence.lineCount) (query : ℝ≥0) :
    (selection).flowMapWithFallback fallback query (gamma 0) = gamma query := by
  rw [(selection).flowMapWithFallback_apply_of_not_mem fallback query (gamma 0) outside,
    wf.section15PrescribedSelectedAssembly_trajectory dimension lowest labels presentations
      tau positive state allC regularState domain injective input]

/-- The EXISTING original associated-reduction predicate holds for the
actual selected trajectory by transporting the genuine completed reduction. -/
theorem section15PrescribedSelectedAssembly_reduces :
    reducesByAssociatedTopologicalReductionCertificate d data epsilon tau
      (selected).trajectory := by
  rw [wf.section15PrescribedSelectedAssembly_trajectory dimension lowest labels presentations
    tau positive state allC regularState domain injective input]
  exact ⟨wf.definition73AssembledAssociatedReduction dimension lowest labels presentations
    tau positive state allC regularState domain injective⟩

end
end Boltzmann.Molecule.MoleculeData.WellFormed
