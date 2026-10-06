module

public import Boltzmann.Molecule.Definition73ActualReductionFinalCoordinates
public import Boltzmann.Molecule.AssociatedReductionInitialBottomPhases
public import Boltzmann.Molecule.Equation593InitialInputShear
public import Boltzmann.Molecule.Equation593NonrootShear

/-!
# Actual trajectory phases before birth and after the last physical layer

Locked source: (5.93)--(5.94) and footnote 9, printed pages 58--59 of
arXiv:2408.07818v3. The genuine associated reduction's event times, line
incidence, and trajectory recovery prove the two outer free-flight pieces
in (5.94). Initial T1 is evaluated at the original start-layer time. Final
T2 starts at the last physical layer; the root sentinel is clipped only
for that physical query, while its original positive-part duration is zero.

The same original particle, trajectory, local clock and initial phase are
retained. The whole actual strict domain excludes a collision exactly at
a finish boundary, where the incoming-value convention would matter.
There is no chosen layer-flow equality, supplied free-flight premise, new
trajectory or claim of the middle flow composition in (5.94).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction
open Classical Set Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth}
  {gamma : RawTrajectory d data.incidence.lineCount}
  (r : AssociatedTopologicalReduction data epsilon gamma tau.1)
  (lowest : data.layers.bounds.ellLo = 1)
  (domain : r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain data.layers tau)

include lowest in
private theorem horizon_eq : associatedTransportTime data tau.1 =
    (data.layers.bounds.ellHi : ℝ≥0) * tau.1 := by
  have positive : 1 ≤ data.layers.bounds.ellHi := lowest ▸ data.layers.bounds.nonempty
  simp only [associatedTransportTime, associatedLayerCount, lowest, Nat.sub_add_cancel positive]

include lowest domain in
private theorem event_bounds (atom : data.incidence.Atom) :
    (((data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) <
        (r.events.eventTime atom : ℝ) ∧
      (r.events.eventTime atom : ℝ) < ((data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) := by
  simpa only [absoluteClockAtomTimes, realClockOrigin, lowest, Nat.cast_one,
    sub_self, zero_mul, add_zero] using domain.1 atom

private theorem onLine_of_incidence {atom : data.incidence.Atom}
    {side : Side} {edge : data.incidence.Edge}
    (incident : data.incidence.EdgeAtAtomOnSide atom side edge) :
    data.incidence.AtomOnLine atom (data.incidence.lineOfEdge edge) := by
  obtain ⟨port, atAtom, _, atEdge⟩ :=
    (data.incidence.edgeAtAtomOnSide_iff atom side edge).mp incident
  exact ⟨port, atAtom, by rw [atEdge]⟩

private theorem phase_of_edgeCell
    (line : data.incidence.Line) (edge : data.incidence.Edge)
    (owner : data.incidence.lineOfEdge edge = line)
    (query : ℝ≥0) (bound : query ≤ associatedTransportTime data tau.1)
    (cell : query ∈ definition73EdgeTimeCell (fun atom => (r.events.eventTime atom : ℝ)) edge) :
    gamma query (r.lineParticleEquiv line) =
      Kinetic.freeTransport (query : ℝ) (r.localClockEdgePhase edge) := by
  have order : ∀ parent child, data.incidence.Parent parent child →
      (r.events.eventTime child : ℝ) < (r.events.eventTime parent : ℝ) := by
    intro parent child related
    exact NNReal.coe_lt_coe.mpr (r.parent_time_order related)
  have recovered := congrFun
    (r.eqOn_definition73AssembledTrajectory_localClock ⟨zero_le, bound⟩)
    (r.lineParticleEquiv line)
  have assembled := r.moleculeWellFormed.linePathWellFormed.definition73AssembledTrajectory_of_mem_edgeTimeCell
    r.lineParticleEquiv r.localClockEdgePhase (fun atom => (r.events.eventTime atom : ℝ))
    order edge query cell
  rw [owner] at assembled
  exact recovered.trans assembled

include lowest domain in
private theorem phase_at_birth (line : data.incidence.Line) :
    gamma (associatedInputStartTime (by omega) tau line) (r.lineParticleEquiv line) =
      Kinetic.freeTransport (equation593InitialShearDuration data (tau.1 : ℝ) line)
        (gamma 0 (r.lineParticleEquiv line)) := by
  let query := associatedInputStartTime (by omega) tau line
  let bottom := r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line
  have owner : data.incidence.lineOfEdge bottom.1 = line :=
    r.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line
  have bound : query ≤ associatedTransportTime data tau.1 := by
    rw [horizon_eq lowest]
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast (Nat.sub_le (data.layers.startLayer line).1 1).trans
      (AtomLayer.le_upper (data.layers.startLayer line))
  have timeReal : (query : ℝ) = equation593InitialShearDuration data (tau.1 : ℝ) line :=
    (equation593InitialShearDuration_eq_associatedInputStartTime (by omega) tau line).symm
  have cell : query ∈ definition73EdgeTimeCell (fun atom => (r.events.eventTime atom : ℝ)) bottom.1 := by
    constructor
    · intro atom incident
      by_cases empty : data.incidence.edgeForm bottom.1 = .emptyEnd
      · exact False.elim (r.moleculeWellFormed.linePathWellFormed.not_edgeAtAtomOnSide_of_emptyEnd
          empty atom .top incident)
      · exact False.elim (r.moleculeWellFormed.linePathWellFormed.not_edgeAtAtomOnSide_top_of_bottomEnd
          bottom.2 empty atom incident)
    · intro atom incident
      have onLine := onLine_of_incidence incident
      rw [owner] at onLine
      have starts := (r.moleculeWellFormed.layerWellFormed.atomsWithinLifespans onLine).1
      rw [timeReal]
      apply le_trans _ (event_bounds r lowest domain atom).1.le
      unfold equation593InitialShearDuration
      apply mul_le_mul_of_nonneg_right _ (NNReal.coe_nonneg _)
      exact sub_le_sub_right (by exact_mod_cast starts) 1
  have readback := phase_of_edgeCell r line bottom.1 owner query bound cell
  rw [timeReal, r.localClockEdgePhase_bottomEndOf_eq_initial] at readback
  exact readback

private def finishQuery (line : data.incidence.Line) : ℝ≥0 :=
  (min (data.layers.finishLayer line).endpointIndex data.layers.bounds.ellHi : ℕ) * tau.1

include lowest in
private theorem finishQuery_bound (line : data.incidence.Line) :
    finishQuery (tau := tau) line ≤ associatedTransportTime data tau.1 := by
  rw [horizon_eq lowest]
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact_mod_cast min_le_right (data.layers.finishLayer line).endpointIndex data.layers.bounds.ellHi

include lowest domain in
private theorem phase_at_finish (line : data.incidence.Line) :
    gamma (finishQuery (tau := tau) line) (r.lineParticleEquiv line) =
      Kinetic.freeTransport (finishQuery (tau := tau) line : ℝ)
        (r.localClockEdgePhase (r.moleculeWellFormed.lineEndWellFormed.topEndOf line).1) := by
  let top := r.moleculeWellFormed.lineEndWellFormed.topEndOf line
  have owner : data.incidence.lineOfEdge top.1 = line :=
    r.moleculeWellFormed.lineEndWellFormed.lineOfEdge_topEndOf line
  apply phase_of_edgeCell r line top.1 owner _ (finishQuery_bound lowest line)
  constructor
  · intro atom incident
    have onLine := onLine_of_incidence incident
    rw [owner] at onLine
    have last := (FinishLayer.contains_iff_le_endpointIndex _ _).mp
      (r.moleculeWellFormed.layerWellFormed.atomsWithinLifespans onLine).2
    have atomBefore : (data.layers.atomLayer atom).1 ≤
        min (data.layers.finishLayer line).endpointIndex data.layers.bounds.ellHi :=
      le_min last (AtomLayer.le_upper (data.layers.atomLayer atom))
    apply lt_of_lt_of_le (event_bounds r lowest domain atom).2
    change ((data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) ≤
      (((min (data.layers.finishLayer line).endpointIndex data.layers.bounds.ellHi : ℕ) : ℝ≥0) * tau.1 : ℝ≥0)
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast atomBefore) (NNReal.coe_nonneg _)
  · intro atom incident
    by_cases empty : data.incidence.edgeForm top.1 = .emptyEnd
    · exact False.elim (r.moleculeWellFormed.linePathWellFormed.not_edgeAtAtomOnSide_of_emptyEnd
        empty atom .bottom incident)
    · exact False.elim (r.moleculeWellFormed.linePathWellFormed.not_edgeAtAtomOnSide_bottom_of_topEnd
        top.2 empty atom incident)

include lowest in
private theorem finalDuration_add_finishQuery (line : data.incidence.Line) :
    equation593FinalShearDuration data (tau.1 : ℝ) line +
      (finishQuery (tau := tau) line : ℝ) = (associatedTransportTime data tau.1 : ℝ) := by
  rw [horizon_eq lowest]
  simp only [equation593FinalShearDuration, finishQuery, NNReal.coe_mul, NNReal.coe_natCast]
  by_cases le : (data.layers.finishLayer line).endpointIndex ≤ data.layers.bounds.ellHi
  · rw [min_eq_left le, max_eq_left (sub_nonneg.mpr (by exact_mod_cast le))]
    ring
  · have ge := Nat.le_of_lt (Nat.lt_of_not_ge le)
    rw [min_eq_right ge, max_eq_right (sub_nonpos.mpr (by exact_mod_cast ge))]
    ring

include lowest domain in
/-- The SAME actual trajectory supplies both free outer factors of (5.94).
T1 reads the actual particle at birth; T2 carries its last physical-layer
value to the original final horizon. Middle layer-flow composition remains
separate. The root sentinel and the incoming collision convention are kept. -/
theorem actualReduction_initial_and_final_lifespan_shears :
    ∀ line : data.incidence.Line,
      gamma (associatedInputStartTime (by omega) tau line) (r.lineParticleEquiv line) =
        Kinetic.freeTransport (equation593InitialShearDuration data (tau.1 : ℝ) line)
          (gamma 0 (r.lineParticleEquiv line)) ∧
      gamma (associatedTransportTime data tau.1) (r.lineParticleEquiv line) =
        Kinetic.freeTransport (equation593FinalShearDuration data (tau.1 : ℝ) line)
          (gamma (((min (data.layers.finishLayer line).endpointIndex data.layers.bounds.ellHi : ℕ) : ℝ≥0) * tau.1)
            (r.lineParticleEquiv line)) := by
  intro line
  refine ⟨phase_at_birth r lowest domain line, ?_⟩
  have final := r.finalPhase_eq_freeTransport_absoluteTop_of_mem_realAssociatedTimeDomain domain line
  rw [r.freeTransport_absoluteClockEdgePhase] at final
  change gamma (associatedTransportTime data tau.1) (r.lineParticleEquiv line) =
    Kinetic.freeTransport (equation593FinalShearDuration data (tau.1 : ℝ) line)
      (gamma (finishQuery (tau := tau) line) (r.lineParticleEquiv line))
  rw [phase_at_finish r lowest domain line]
  rw [← Kinetic.freeTransport_add, finalDuration_add_finishQuery lowest line]
  exact final

end
end Boltzmann.Molecule.AssociatedTopologicalReduction
