module

public import Boltzmann.Molecule.Section15PrescribedHistoryGoverning
public import Boltzmann.Molecule.Section15PrescribedWordCatalogue
public import Boltzmann.Molecule.Definition73AssembledClockOriginSourceCriterion

/-!
# The computed history rule on the SAME original assembled source

Source: arXiv:2408.07818v3, Definitions 3.8, 3.15--3.17 and 7.3.
The total Boolean is evaluated on the actual inverse-clock assembly.
Its deterministic word computation recovers the genuine completedBefore
set, so the original physical collision iff is proved without a supplied
acceptance or catalogue premise. A finite actual certificate of THIS rule
and the same initial configuration therefore has the same closed prefix.

No certificate existence, legacy zeroLayer_empty identity, first-band
annotation equivalence, selected flow, or physical indicator is asserted.
The same clock shift acts on all original phases and atom times.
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

/-- The total closed-history computation accepts the actual assembly and
returns the genuine relative atom view on the original carrier. -/
theorem section15PrescribedHistoryState_actual_eq_completedBefore
    (query : ℝ≥0)
    (history : AdmissibleHistory d data.incidence.lineCount epsilon query)
    (same : restrictTrajectory gamma query = history.1) :
    section15PrescribedHistoryState labels history = some ((reduction).completedBefore query) := by
  rw [section15PrescribedHistoryState_eq_regular labels (regular query) history same]
  exact wf.section15PrescribedWordState_eq_completedBefore dimension lowest labels
    presentations tau positive state allC regularState domain injective query

include dimension lowest allC presentations positive regularState domain injective in
/-- Original actual collisions are exactly the enabled contacts for the
computed history Boolean, on every horizon including an incoming endpoint. -/
theorem section15PrescribedHistoryGoverning_actual_collision_iff
    (admissible : AdmissibleTrajectory epsilon gamma)
    (query : ℝ≥0) (pair : DistinctParticlePair data.incidence.lineCount) :
    ParticlePairCollisionAt epsilon gamma query pair ↔
      ModifiedCollisionEnabledAt (section15PrescribedHistoryGoverning labels)
        gamma admissible query pair := by
  change ParticlePairCollisionAt epsilon gamma query pair ↔
    ParticlePairPrecollisionalAt epsilon gamma query pair ∧
      section15PrescribedHistoryGoverning labels query
        (admissibleHistoryOfTrajectory gamma admissible query) pair = true
  rw [section15PrescribedHistoryGoverning_regular_iff labels (regular query)
    (admissibleHistoryOfTrajectory gamma admissible query) rfl pair]
  exact wf.section15PrescribedWord_actual_collision_iff dimension lowest labels
    presentations tau positive state allC regularState domain injective query pair

include dimension lowest allC presentations positive regularState domain injective in
/-- A genuine finite certificate for the computed rule agrees with the
same geometric assembly through the closed query. No global realization
or chosen-flow identity is supplied or concluded. -/
theorem section15PrescribedHistoryGoverning_actual_prefix
    {initial : Configuration d data.incidence.lineCount}
    (source : ModifiedDynamicsCertificate epsilon
      (section15PrescribedHistoryGoverning labels) initial)
    (query : ℝ≥0)
    (sourceRegular : RegularTrajectoryOn epsilon source.trajectory query)
    (initialEq : gamma 0 = initial) :
    TrajectoryPrefixEquivalent query source.trajectory gamma := by
  apply (wf.linePathWellFormed.prefixEquivalent_definition73AssembledTrajectory_clockOrigin_symm_iff_governingCollisionCatalogue
      labels presentations positive state regularState domain.2 injective origin
      source query sourceRegular initialEq).mpr
  intro time _before pair
  have computed := wf.section15PrescribedHistoryGoverning_actual_collision_iff
    dimension lowest labels presentations tau positive state allC regularState domain injective
    (regular query).admissible time pair
  exact computed.symm.trans (wf.linePathWellFormed.particlePairCollisionAt_definition73AssembledTrajectory_iff_exists_collisionAtom
      labels presentations positive shifted
      (by
        intro atom
        apply ((presentations atom).definition73RegularContactStateSet_clockOrigin_iff
          epsilon origin shifted).mp
        simpa only [MeasurableEquiv.apply_symm_apply] using regularState atom)
      (fun parent child related => sub_lt_sub_right (domain.2 parent child related) origin)
      (by
        intro first second equal
        apply injective
        exact sub_left_inj.mp equal)
      time pair)

end
end Boltzmann.Molecule.MoleculeData.WellFormed
