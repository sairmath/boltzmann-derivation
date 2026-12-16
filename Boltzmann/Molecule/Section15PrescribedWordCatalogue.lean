module

public import Boltzmann.Molecule.Section15PrescribedWordActual
public import Boltzmann.Molecule.Definition73AssembledCompletedBeforeCollisionGate

/-!
# Computed actual words recover the genuine completed-atom gate

Source: arXiv:2408.07818v3, Definitions 3.8, 3.17 and 7.3.
The word is the actual chronological physical word of the inverse-clock
assembly. Its computed consumed set equals completedBefore of the SAME
constructed associated reduction. The existing genuine collision gate
then becomes a gate on the computed word, with no supplied acceptance,
catalogue or governing-oracle equality hypothesis.

Both phases and times undergo the original clock-origin change. This
does not identify the computed rule with the legacy zeroLayer_empty
history oracle or assert a physical indicator; the first-band annotation
ambiguity of Footnote 6 remains a separate source issue.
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

include regularState in
private theorem shifted_regular (atom : data.incidence.Atom) :
    shifted ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
  apply ((presentations atom).definition73RegularContactStateSet_clockOrigin_iff epsilon origin shifted).mp
  simpa only [MeasurableEquiv.apply_symm_apply] using regularState atom

include domain in
private theorem shifted_ordered (parent child : data.incidence.Atom)
    (related : data.incidence.Parent parent child) : (shifted).2 child < (shifted).2 parent :=
  sub_lt_sub_right (domain.2 parent child related) origin

include injective in
private theorem shifted_injective : Function.Injective (shifted).2 := by
  intro first second equal
  apply injective
  exact sub_left_inj.mp equal

include domain in
private theorem shifted_nonnegative (atom : data.incidence.Atom) : 0 ≤ (shifted).2 atom :=
  (definition73AllEdgeClockOrigin_symm_time_mem_localWindows data tau state domain atom).2.1.le

local notation "regularProof" => shifted_regular presentations tau state regularState
local notation "orderProof" => shifted_ordered tau state domain
local notation "injectiveProof" => shifted_injective tau state injective
local notation "nonnegativeProof" => shifted_nonnegative tau state domain
local notation "reduction" => wf.definition73AssembledAssociatedReduction dimension lowest labels
  presentations tau positive state allC regularState domain injective
local notation "gamma" => wf.linePathWellFormed.definition73AssembledTrajectory
  labels (shifted).1 (shifted).2
local notation "regular" => fun query : ℝ≥0 =>
  wf.linePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    labels presentations positive shifted regularProof orderProof injectiveProof query
local notation "pairWord" => fun query : ℝ≥0 => ((regular query).strictPastCollisionOrderedPairs).map
  (fun pair => distinctParticlePair pair.1.1 pair.1.2 pair.2)

/-- Actual computation recovers the actual reduction's strict-past atom
set on the same original carrier, including incoming query endpoints. -/
theorem section15PrescribedWordState_eq_completedBefore (query : ℝ≥0) :
    section15PrescribedWordState labels (pairWord query) = some ((reduction).completedBefore query) := by
  have computed := wf.section15PrescribedWordState_actual_assembly allC labels presentations
    positive shifted regularProof orderProof injectiveProof nonnegativeProof query
  refine computed.trans (congrArg some ?_)
  ext atom
  simp only [AssociatedTopologicalReduction.completedBefore,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

include dimension lowest allC in
/-- The exact original collision catalogue is now expressed by the
computed finite word, with acceptance proved internally. -/
theorem section15PrescribedWord_actual_collision_iff
    (query : ℝ≥0) (pair : DistinctParticlePair data.incidence.lineCount) :
    ParticlePairCollisionAt epsilon gamma query pair ↔
      ParticlePairPrecollisionalAt epsilon gamma query pair ∧
        ∃ completed : AtomSubmolecule data,
          section15PrescribedWordState labels (pairWord query) = some completed ∧
            MoleculePrescribedGate data labels completed pair := by
  have computed := wf.section15PrescribedWordState_eq_completedBefore dimension lowest labels
    presentations tau positive state allC regularState domain injective query
  have gate := wf.particlePairCollisionAt_definition73AssembledTrajectory_iff_completedBeforeGate
    dimension lowest labels presentations tau positive state allC regularState domain injective query pair
  constructor
  · intro collision
    have enabled := gate.mp collision
    exact ⟨enabled.1, (reduction).completedBefore query, computed, enabled.2⟩
  · rintro ⟨pre, completed, accepted, enabled⟩
    have equal := Option.some.inj (computed.symm.trans accepted)
    exact gate.mpr ⟨pre, equal.symm ▸ enabled⟩

end
end Boltzmann.Molecule.MoleculeData.WellFormed
