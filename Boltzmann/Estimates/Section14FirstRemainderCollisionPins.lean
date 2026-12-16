module

public import Boltzmann.Estimates.Section14FirstCutAllFixedSource
public import Boltzmann.Estimates.Section14FirstCutComplementVolume
public import Boltzmann.Estimates.Section14FirstCutFrozenLines
public import Boltzmann.Molecule.Definition73BackwardPrefixSuccessor

/-!
# The concrete first remainder retains its fixed-bottom input at a C step

The next cut consumes the SAME actual ALL-fixed remainder source. Its
inherited fixed bottoms cannot be initialized from an independent tuple:
the original native chart fixes their phases, and EVERY draw of the actual
C reverse step preserves them. Both updated owners are actual C ports and
therefore avoid these pure-O fixed-bottom fragments. This is the necessary
source pin for the continued physical 14.28 cut, with the original signed
clock and all unmodified live coordinates retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstRemainderCollisionPins

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open Section14FirstCutAllFixedSource Section14FirstCutFrozenLines
open BackwardPrefixSuccessor LiveLineJointReversal
open scoped ENNReal ProbabilityTheory

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "R" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "rPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection false)

variable {d : ℕ}

private theorem native_fixed_readback
    (fixed : Definition73FixedPhaseConfiguration d (R))
    (other : Section14FirstCutComplementVolume.OtherPhase data wf schedule last d)
    (edge : Definition73FixedEdge (R)) :
    ((allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other))
      ((R).lineOfEdge edge.val) = fixed edge := by
  have read := (allFixedSplit (d := d) data wf schedule last hlast fixedAreTop).apply_symm_apply
    (fixed, other)
  rw [allFixedSplit_apply] at read
  exact congrArg (fun pair => pair.1 edge) read

private theorem two_update_fixed_bottom
    (rSchedule : (R).Definition73AtomLinearization)
    (presentations : (R).Definition73AtomBranchPresentationFamily)
    (index : Fin (R).atomCount) (kind : (R).atomKind (rSchedule.atomAt index) = .C)
    (fixed : Definition73FixedPhaseConfiguration d (R))
    (other : Section14FirstCutComplementVolume.OtherPhase data wf schedule last d)
    (first second : PhasePoint d)
    (edge : Definition73FixedEdge (R)) (bottom : (R).IsBottomEnd edge.val) :
    let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other)
    let owners := actualBottomOwnerPair rSchedule presentations index
    Function.update (Function.update top owners.1 first) owners.2 second
      ((R).lineOfEdge edge.val) = fixed edge := by
  let p := presentations (rSchedule.atomAt index)
  have firstKind : (R).atomKind ((R).portAtom p.bottomFirst) = .C :=
    (congrArg (R).atomKind (((R).mem_bottomPortsAt _ _).mp p.bottomFirst_mem).1).trans kind
  have secondKind : (R).atomKind ((R).portAtom p.bottomSecond) = .C :=
    (congrArg (R).atomKind (((R).mem_bottomPortsAt _ _).mp p.bottomSecond_mem).1).trans kind
  have offFirst := actual_collision_port_avoids_fixed_bottom data wf schedule last hlast fixedAreTop
    edge bottom p.bottomFirst firstKind
  have offSecond := actual_collision_port_avoids_fixed_bottom data wf schedule last hlast fixedAreTop
    edge bottom p.bottomSecond secondKind
  dsimp only [actualBottomOwnerPair]
  rw [Function.update_of_ne offSecond.symm, Function.update_of_ne offFirst.symm]
  exact native_fixed_readback data wf schedule last hlast fixedAreTop fixed other edge

private theorem measurableSet_step_fixed_bottom
    (fixed : Definition73FixedPhaseConfiguration d (R)) :
    MeasurableSet {step : ℝ × Definition73LinePhaseConfiguration d (R) |
      ∀ edge : Definition73FixedEdge (R), (R).IsBottomEnd edge.val →
        step.2 ((R).lineOfEdge edge.val) = fixed edge} := by
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  apply MeasurableSet.iInter
  intro bottom
  exact measurableSet_eq_fun
    ((measurable_pi_apply ((R).lineOfEdge edge.val)).comp measurable_snd) measurable_const

/-- EACH supplied concrete ALL-fixed native input retains its inherited
fixed-bottom phases under the SAME actual remainder C reverse source.
The pin is derived from that source, with no caller pin premise. -/
theorem ae_first_remainder_C_fixed_bottom
    (rSchedule : (R).Definition73AtomLinearization)
    (presentations : (R).Definition73AtomBranchPresentationFamily)
    (index : Fin (R).atomCount) (kind : (R).atomKind (rSchedule.atomAt index) = .C)
    (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d (R))
    (other : Section14FirstCutComplementVolume.OtherPhase data wf schedule last d) :
    ∀ᵐ step ∂actualReverseLiveKernel rSchedule rPath presentations index epsilon
      ((allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other)),
      ∀ edge : Definition73FixedEdge (R), (R).IsBottomEnd edge.val →
        step.2 ((R).lineOfEdge edge.val) = fixed edge := by
  let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other)
  let owners := actualBottomOwnerPair rSchedule presentations index
  have hreader : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
    (output.1, Function.update (Function.update top owners.1 output.2.1) owners.2 output.2.2)) := by
    fun_prop
  have hset := measurableSet_step_fixed_bottom data wf schedule last fixed
  rw [actualReverseLiveKernel_of_C rSchedule rPath presentations index epsilon kind,
    reverseCollisionLiveLineKernel_apply]
  apply (ae_map_iff hreader.aemeasurable hset).mpr
  exact Filter.Eventually.of_forall fun output edge bottom =>
    two_update_fixed_bottom data wf schedule last hlast fixedAreTop rSchedule presentations index kind
      fixed other output.2.1 output.2.2 edge bottom

end
end Boltzmann.Molecule.Section14FirstRemainderCollisionPins
