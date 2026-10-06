module

public import Boltzmann.Molecule.ActualOneAtomMixedOFixedEvaluation
public import Boltzmann.Molecule.Definition73OverlapClockKernel

/-!
# Native mixed-fixed O kernel as its original signed clock

This exact fiber formula is used by the actual mixed-two cut insertion.
It evaluates the independently defined original mixed kernel at the supplied
fixed tuple; no fixed-volume almost-everywhere identity is restricted to a
copied parameter. The radial clock measure and its actual mass remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ReviewerP814MixedFixedClockKernel

open Classical MeasureTheory ProbabilityTheory
open ActualFullOneAtomSource ActualOneAtomMixedOFixedSource
open ActualOneAtomMixedOFixedEvaluation OverlapClockKernel
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)
  (one : M.atomCount = 1)
  (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
    edge = (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
    edge = (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
  (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
    edge = (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
    edge = (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
  (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)

local notation "atom" => schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
local notation "p" => presentations atom
local notation "chart" => fixedPairChart d hpath p fixed_shape
local notation "seed" => (fun fixed : Definition73FixedPhaseConfiguration d M =>
  definition73BottomSeed (MeasurableEquiv.symm
    (bottomPairChart d hpath p bottom_shape) ((chart) fixed)))

include hO in
/-- Every supplied mixed fixed tuple has the genuine original-clock law.
No positivity, contact, integrability or conditional source premise occurs. -/
theorem mixedFixedKernel_eq_map_clock (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d M) :
    mixedFixedKernel schedule hpath presentations one bottom_shape fixed_shape epsilon fixed =
      (overlapClockKernel d (epsilon, chart fixed)).map
        (fun time => (p).updateAllEdgePhaseTimeState (seed fixed) (chart fixed, time)) := by
  have updateMeasurable : Measurable
      (fun output : Definition73LocalPhaseTimeOutput d =>
        (p).updateAllEdgePhaseTimeState (seed fixed) output) :=
    (p).measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk measurable_id)
  have attachMeasurable : Measurable
      (fun time : ℝ => (chart fixed, time)) :=
    measurable_const.prodMk measurable_id
  rw [mixedFixedKernel, Kernel.comap_apply,
    (p).definition73RawAtomStateKernel_apply,
    (p).definition73RawAtomPhaseTimeKernel_apply,
    bottomPairChart_symm_incoming d hpath p bottom_shape (chart fixed), hO,
    phaseTimeRegularOverlap_eq_map_clock,
    Measure.map_map updateMeasurable attachMeasurable]
  rfl

end
end Boltzmann.Molecule.ReviewerP814MixedFixedClockKernel
