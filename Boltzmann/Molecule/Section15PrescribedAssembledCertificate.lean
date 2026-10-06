module

public import Boltzmann.Molecule.Section15PrescribedHistoryActual

/-!
# A genuine global certificate of the computed prescribed history rule

Source: arXiv:2408.07818v3, Definitions 3.8, 3.15--3.17 and 7.3.
The SAME inverse-clock assembly of the original regular all-C geometric
state satisfies every field of ModifiedDynamicsCertificate for the
history-computed Boolean. Its collision iff is already proved at every
query; the literal pointwise free-flight law follows from the original
completed-before gate. No chosen solution or existence premise is added.

The original trajectory and its initial configuration are retained
exactly. Global collision finiteness comes from the original finite atom
carrier, not an AE theorem. This does not identify the legacy zero-layer
oracle or selected prescribed flow, and asserts no physical indicator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false

namespace Boltzmann.Molecule.MoleculeData.WellFormed
noncomputable section
open Classical HardSphere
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

local notation "origin" => ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
local notation "shifted" => (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
local notation "gamma" => wf.linePathWellFormed.definition73AssembledTrajectory
  labels (shifted).1 (shifted).2
local notation "regular" => fun query : ℝ≥0 =>
  wf.linePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_clockOrigin_symm
    labels presentations positive state regularState domain.2 injective origin query
local notation "reduction" => wf.definition73AssembledAssociatedReduction dimension lowest labels
  presentations tau positive state allC regularState domain injective

include dimension lowest presentations positive allC regularState domain injective in
/-- The original assembly is itself a global solution of the computed
history rule. In particular, existence of such a solution is not an input. -/
def section15PrescribedAssembledCertificate :
    ModifiedDynamicsCertificate epsilon (section15PrescribedHistoryGoverning labels) (gamma 0) := by
  let admissible : AdmissibleTrajectory epsilon gamma := (regular 0).admissible
  refine
    { dimension_at_least_two := dimension
      diameter_positive := positive
      trajectory := gamma
      admissible := admissible
      initial := rfl
      collision_iff_enabled := ?_
      freeFlight := ?_ }
  · intro query pair
    exact wf.section15PrescribedHistoryGoverning_actual_collision_iff
      dimension lowest labels presentations tau positive state allC regularState domain injective
      admissible query pair
  · intro particle query disabled
    apply wf.originalFreeFlightAt_definition73AssembledTrajectory_of_no_completedBeforeGatePartner
      dimension lowest labels presentations tau positive state allC regularState domain injective
      particle query
    rintro ⟨other, distinct, precontact, enabled⟩
    apply disabled ⟨other, distinct, precontact, ?_⟩
    apply (section15PrescribedHistoryGoverning_eq_true_iff labels
      (admissibleHistoryOfTrajectory gamma admissible query) _).mpr
    refine ⟨(reduction).completedBefore query, ?_, enabled⟩
    exact wf.section15PrescribedHistoryState_actual_eq_completedBefore
      dimension lowest labels presentations tau positive state allC regularState domain injective
      query (admissibleHistoryOfTrajectory gamma admissible query) rfl

local notation "certificate" => wf.section15PrescribedAssembledCertificate
  dimension lowest labels presentations tau positive state allC regularState domain injective

/-- The certificate does not replace or continue the original assembly. -/
theorem section15PrescribedAssembledCertificate_trajectory :
    (certificate).trajectory = gamma := rfl

/-- The certified initial state is literally the same assembled state at
zero, including the simultaneous original clock-origin change. -/
theorem section15PrescribedAssembledCertificate_initial :
    (certificate).trajectory 0 = gamma 0 := rfl

/-- Every closed horizon of this concrete global certificate is regular. -/
theorem section15PrescribedAssembledCertificate_regular (query : ℝ≥0) :
    RegularTrajectoryOn epsilon (certificate).trajectory query := regular query

/-- The entire global collision set is finite because its velocity jumps
come from the original finite atom carrier; no AE input is used. -/
theorem section15PrescribedAssembledCertificate_collisionTimes_finite :
    (collisionTimes epsilon (certificate).trajectory).Finite :=
  wf.linePathWellFormed.collisionTimes_definition73AssembledTrajectory_finite
    labels (shifted).1 (shifted).2 epsilon

end
end Boltzmann.Molecule.MoleculeData.WellFormed
