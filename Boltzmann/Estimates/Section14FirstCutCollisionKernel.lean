import Boltzmann.Estimates.Section14FirstCutCollisionLive
import Boltzmann.Molecule.Definition73LiveLineRestriction

/-!
# The actual original C reverse step in the first mixed-cut remainder

The SAME supplied phi and original live tuple map the actual original
C kernel to the actual remainder C kernel. The two literal ordered owners
come from the same original-rank schedule and transported presentation.
The original reverse contact law, epsilon and signed clock are unchanged.
This local EACH-input source step feeds the SAME physical14.28 comparison;
the mixed O pin/compatibility and full cut-source graph remain separate.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutCollisionKernel

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open TerminalCutSchedule TerminalFixedLine TerminalFixedLineEmbedding
open Section14FirstCutCollisionLive BackwardPrefixSuccessor LiveLineJointReversal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection false)
local notation "fixedSchedule" => terminalOutputSchedule data wf schedule last false
local notation "fixedP" => terminalFixedPresentations data wf schedule last

private def originalIndex (index : Fin (Fixed).atomCount) : Fin data.incidence.atomCount :=
  ⟨index.val, by
    have size := terminalFixed_atomCount data wf schedule last hlast
    have bound := index.isLt
    omega⟩

variable {d : ℕ}

include fixedAreTop

/-- Genuine C reverse kernel exchange at EACH phi/nu, with the original
contact draw and SAME signed clock. No full source identity is assumed. -/
theorem first_cut_actual_C_reverse_step
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (index : Fin (Fixed).atomCount)
    (collision : (Fixed).atomKind ((fixedSchedule).atomAt index) = .C)
    (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence) :
    (actualReverseLiveKernel schedule wf.linePathWellFormed presentations
      (originalIndex data wf schedule last hlast index) epsilon live).map
        (fun step => (step.1, firstCutLive data wf schedule last fixed step.2)) =
      actualReverseLiveKernel fixedSchedule fixedPath (fixedP presentations) index epsilon
        (firstCutLive data wf schedule last fixed live) := by
  let atom := (fixedSchedule).atomAt index
  let p := fixedP presentations atom
  let owners := actualBottomOwnerPair fixedSchedule (fixedP presentations) index
  let oldOwners := actualBottomOwnerPair schedule presentations
    (originalIndex data wf schedule last hlast index)
  have sameOwners :
      (outputOldLine data wf selection false owners.1,
        outputOldLine data wf selection false owners.2) = oldOwners := by
    have actual := outputOldLine_originalPresentation_bottomOwners data wf selection false presentations atom
    dsimp only [atom] at actual
    rw [terminalFixedSchedule_originalAtom data wf schedule last hlast] at actual
    exact actual
  have firstEq := congrArg Prod.fst sameOwners
  have secondEq := congrArg Prod.snd sameOwners
  change outputOldLine data wf selection false owners.1 = oldOwners.1 at firstEq
  change outputOldLine data wf selection false owners.2 = oldOwners.2 at secondEq
  have originalC : data.incidence.atomKind
      (schedule.atomAt (originalIndex data wf schedule last hlast index)) = .C := by
    have kind := generalCutOutput_atomKind data wf selection false atom
    dsimp only [atom] at kind
    rw [terminalFixedSchedule_originalAtom data wf schedule last hlast] at kind
    exact kind.symm.trans collision
  have distinct := actualBottomOwnerPair_distinct fixedSchedule fixedPath (fixedP presentations) index
  change owners.1 ≠ owners.2 at distinct
  have restore := first_cut_live_collision_two_update data wf schedule last hlast fixedAreTop
    presentations atom collision fixed live (live (outputOldLine data wf selection false owners.1))
      (live (outputOldLine data wf selection false owners.2))
  change firstCutLive data wf schedule last fixed
      (Function.update (Function.update live (outputOldLine data wf selection false owners.1)
        (live (outputOldLine data wf selection false owners.1)))
        (outputOldLine data wf selection false owners.2)
        (live (outputOldLine data wf selection false owners.2))) =
      Function.update (Function.update (firstCutLive data wf schedule last fixed live) owners.1
        (live (outputOldLine data wf selection false owners.1))) owners.2
        (live (outputOldLine data wf selection false owners.2)) at restore
  simp only [Function.update_eq_self] at restore
  have firstRead := congrArg (fun phases => phases owners.1) restore
  have secondRead := congrArg (fun phases => phases owners.2) restore
  have pairRead :
      (firstCutLive data wf schedule last fixed live owners.1,
        firstCutLive data wf schedule last fixed live owners.2) =
          (live oldOwners.1, live oldOwners.2) := by
    apply Prod.ext
    · simpa only [Function.update_of_ne distinct, Function.update_self, firstEq] using firstRead
    · simpa only [Function.update_self, secondEq] using secondRead
  have hmap : Measurable (fun step : ℝ × Definition73LinePhaseConfiguration d data.incidence =>
      (step.1, firstCutLive data wf schedule last fixed step.2)) :=
    measurable_fst.prodMk (((measurable_firstCutLive (d := d) data wf schedule last).comp
      (measurable_const.prodMk measurable_id)).comp measurable_snd)
  have hreader : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
      (output.1, Function.update (Function.update live oldOwners.1 output.2.1)
        oldOwners.2 output.2.2)) := by fun_prop
  rw [actualReverseLiveKernel_of_C schedule wf.linePathWellFormed presentations _ epsilon originalC,
    actualReverseLiveKernel_of_C fixedSchedule fixedPath (fixedP presentations) index epsilon collision,
    reverseCollisionLiveLineKernel_apply, Measure.map_map hmap hreader,
    reverseCollisionLiveLineKernel_apply]
  change (CollisionJointReversal.reverseContactKernel d epsilon (live oldOwners.1, live oldOwners.2)).map _ =
    (CollisionJointReversal.reverseContactKernel d epsilon
      (firstCutLive data wf schedule last fixed live owners.1,
        firstCutLive data wf schedule last fixed live owners.2)).map _
  rw [pairRead]
  apply congrArg (fun reader =>
    (CollisionJointReversal.reverseContactKernel d epsilon (live oldOwners.1, live oldOwners.2)).map reader)
  funext output
  apply Prod.ext
  · rfl
  have update := first_cut_live_collision_two_update data wf schedule last hlast fixedAreTop
    presentations atom collision fixed live output.2.1 output.2.2
  change firstCutLive data wf schedule last fixed
      (Function.update (Function.update live (outputOldLine data wf selection false owners.1) output.2.1)
        (outputOldLine data wf selection false owners.2) output.2.2) = _ at update
  rw [firstEq, secondEq] at update
  exact update

end
end Boltzmann.Molecule.Section14FirstCutCollisionKernel
