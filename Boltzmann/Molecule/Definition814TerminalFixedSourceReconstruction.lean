module

public import Boltzmann.Molecule.Definition73BackwardSpectatorReconstruction
public import Boltzmann.Molecule.Definition814TerminalFixedBackwardKernel

/-!
# Full original-prefix reconstruction from the actual terminal fixed output

For a singleton terminal cut of an all-C molecule, the fixed output's
independently constructed FULL backward history law reconstructs the entire
original strict-prefix backward law. The same supplied original live top
restores every omitted original bottom spectator. Every actual event pair
and signed clock is retained at its exact original numerical index.

The full fixed history first undergoes the literal proved equal-count
transport; the established spectator extension then restores the source
carrier. The actual cut geometry supplies all owner correspondences.
No alignment, inverse, support, marginal or source-measure equation is
assumed. No positivity, fullness, fixed-end classification or mass
normalization premise is added. Native cut-source composition remains a
separate result; this module does not claim Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Boltzmann.Molecule.TerminalFixedSourceReconstruction

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open TerminalCutSchedule TerminalFixedLineEmbedding TerminalFixedBackwardKernel
open BackwardPrefixJoint BackwardPrefixRestriction BackwardSpectatorReconstruction
open LiveLineRestriction
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem measurable_historyExtend_truncation_joint
    {M N : RawIncidence} {d count total : ℕ}
    (embedding : N.Line ↪ M.Line) (sourcePath : M.LinePathWellFormed)
    (targetPath : N.LinePathWellFormed) (hle : count ≤ total) :
    Measurable (fun pair : Definition73LinePhaseConfiguration d M ×
      Definition73GrowingHistoryPrefix d N total =>
        historyExtend embedding sourcePath targetPath count pair.1
          (definition73GrowingHistoryTruncation hle pair.2)) :=
  (measurable_historyExtend_joint (M := M) (N := N) (d := d)
    embedding sourcePath targetPath count).comp
      (measurable_fst.prodMk
        ((measurable_definition73GrowingHistoryTruncation (M := N) (d := d) hle).comp
          measurable_snd))

variable {d : ℕ}
variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed selection false)
local notation "fixedSchedule" => terminalOutputSchedule data wellFormed schedule last false

/-- Return the actual full fixed history to the equal original-prefix
count, then restore only its missing source bottom coordinates. -/
def terminalFixedHistoryExtend
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (history : Definition73GrowingHistoryPrefix d (Fixed) (Fixed).atomCount) :
    Definition73GrowingHistoryPrefix d data.incidence last.val :=
  historyExtend (terminalFixedLineEmbedding data wellFormed schedule last hlast allC)
    wellFormed.linePathWellFormed fixedPath last.val top
    (definition73GrowingHistoryTruncation
      (Nat.le_of_eq (terminalFixed_atomCount data wellFormed schedule last hlast).symm) history)

/-- Joint measurability keeps the SAME supplied original top available
for subsequent composition, rather than choosing a top only almost everywhere. -/
theorem measurable_terminalFixedHistoryExtend_joint
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C) :
    Measurable (fun pair : Definition73LinePhaseConfiguration d data.incidence ×
      Definition73GrowingHistoryPrefix d (Fixed) (Fixed).atomCount =>
        terminalFixedHistoryExtend data wellFormed schedule last hlast allC pair.1 pair.2) := by
  exact measurable_historyExtend_truncation_joint (M := data.incidence) (N := Fixed) (d := d)
    (terminalFixedLineEmbedding data wellFormed schedule last hlast allC)
    wellFormed.linePathWellFormed fixedPath
    (Nat.le_of_eq (terminalFixed_atomCount data wellFormed schedule last hlast).symm)

theorem measurable_terminalFixedHistoryExtend
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (top : Definition73LinePhaseConfiguration d data.incidence) :
    Measurable (terminalFixedHistoryExtend data wellFormed schedule last hlast allC top) := by
  unfold terminalFixedHistoryExtend
  exact (measurable_historyExtend (d := d)
    (terminalFixedLineEmbedding data wellFormed schedule last hlast allC)
    wellFormed.linePathWellFormed fixedPath last.val top).comp
      (measurable_definition73GrowingHistoryTruncation (d := d) (M := Fixed)
        (Nat.le_of_eq (terminalFixed_atomCount data wellFormed schedule last hlast).symm))

/-- Exact original-bottom and event/time readback. The event index is
only the proved count equality cast, not an arbitrary enumeration. -/
theorem terminalFixedHistoryExtend_coordinates
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (history : Definition73GrowingHistoryPrefix d (Fixed) (Fixed).atomCount) :
    terminalFixedHistoryExtend data wellFormed schedule last hlast allC top history =
      (bottomExtend (terminalFixedLineEmbedding data wellFormed schedule last hlast allC)
        wellFormed.linePathWellFormed fixedPath top history.1,
        fun position => history.2
          (Fin.cast (terminalFixed_atomCount data wellFormed schedule last hlast).symm position)) := by
  apply Prod.ext
  · rfl
  · funext position
    apply congrArg history.2
    apply Fin.ext
    simp only [Fin.val_cast]

/-- The actual original backward fiber satisfies the full extension /
restriction inverse. Its spectator support is DERIVED, not supplied. -/
theorem terminalFixedBackwardPrefix_ae_extend_restrict
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d data.incidence) :
    ∀ᵐ history ∂backwardPrefixKernel schedule wellFormed.linePathWellFormed presentations
        epsilon last.val (Nat.le_of_lt last.isLt) top,
      terminalFixedHistoryExtend data wellFormed schedule last hlast allC top
        (terminalFixedHistoryRestrict data wellFormed schedule last hlast allC history) =
          history := by
  let embedding := terminalFixedLineEmbedding data wellFormed schedule last hlast allC
  let countEq := terminalFixed_atomCount data wellFormed schedule last hlast
  have castIndex (position : Fin last.val) :
      Fin.cast countEq.symm position =
        (⟨position.val, Nat.lt_of_lt_of_le position.isLt (Nat.le_of_eq countEq.symm)⟩ :
          Fin (Fixed).atomCount) := by
    apply Fin.ext
    simp only [Fin.val_cast]
  have inverse : ∀ᵐ history ∂backwardPrefixKernel schedule wellFormed.linePathWellFormed
      presentations epsilon last.val (Nat.le_of_lt last.isLt) top,
      historyExtend embedding wellFormed.linePathWellFormed fixedPath last.val top
        (historyRestrict embedding wellFormed.linePathWellFormed fixedPath last.val history) =
          history := by
    refine backwardPrefixKernel_ae_extend_restrict embedding schedule
      wellFormed.linePathWellFormed presentations fixedSchedule fixedPath
      (terminalFixedPresentations data wellFormed schedule last presentations)
      epsilon last.val (Nat.le_of_lt last.isLt) (Nat.le_of_eq countEq.symm) ?_ top
    intro position
    have actual := terminalFixed_prefix_owners
      data wellFormed schedule last hlast allC presentations position
    dsimp only at actual
    rw [castIndex position] at actual
    exact actual
  have transportsCancel (history : Definition73GrowingHistoryPrefix d (Fixed) last.val) :
      definition73GrowingHistoryTruncation (Nat.le_of_eq countEq.symm)
        (definition73GrowingHistoryTruncation (Nat.le_of_eq countEq) history) = history := by
    apply Prod.ext
    · rfl
    · funext position
      rfl
  filter_upwards [inverse] with history recovered
  change historyExtend embedding wellFormed.linePathWellFormed fixedPath last.val top
    (definition73GrowingHistoryTruncation (Nat.le_of_eq countEq.symm)
      (definition73GrowingHistoryTruncation (Nat.le_of_eq countEq)
        (historyRestrict embedding wellFormed.linePathWellFormed fixedPath last.val history))) =
      history
  rw [transportsCancel]
  exact recovered

/-- The COMPLETE original prefix law is recovered from the independently
constructed FULL actual fixed-output law. All actual-cut alignment is proved
upstream and the omitted original spectators are restored from the SAME top. -/
theorem terminalFixedBackwardPrefix_eq_map_extend
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d data.incidence) :
    backwardPrefixKernel schedule wellFormed.linePathWellFormed presentations epsilon
        last.val (Nat.le_of_lt last.isLt) top =
      (backwardPrefixKernel fixedSchedule fixedPath
        (terminalFixedPresentations data wellFormed schedule last presentations) epsilon
        (Fixed).atomCount le_rfl
        (lineRestrict (terminalFixedLineEmbedding data wellFormed schedule last hlast allC) top)).map
          (terminalFixedHistoryExtend data wellFormed schedule last hlast allC top) := by
  have inverse := terminalFixedBackwardPrefix_ae_extend_restrict
    data wellFormed schedule last hlast allC presentations epsilon top
  calc
    _ = (backwardPrefixKernel schedule wellFormed.linePathWellFormed presentations epsilon
        last.val (Nat.le_of_lt last.isLt) top).map
          (terminalFixedHistoryExtend data wellFormed schedule last hlast allC top ∘
            terminalFixedHistoryRestrict data wellFormed schedule last hlast allC) :=
      ((Measure.map_congr inverse).trans Measure.map_id).symm
    _ = ((backwardPrefixKernel schedule wellFormed.linePathWellFormed presentations epsilon
        last.val (Nat.le_of_lt last.isLt) top).map
          (terminalFixedHistoryRestrict data wellFormed schedule last hlast allC)).map
          (terminalFixedHistoryExtend data wellFormed schedule last hlast allC top) :=
      (Measure.map_map
        (measurable_terminalFixedHistoryExtend data wellFormed schedule last hlast allC top)
        (measurable_terminalFixedHistoryRestrict data wellFormed schedule last hlast allC)).symm
    _ = _ := by
      rw [terminalFixedBackwardPrefix_map
        data wellFormed schedule last hlast allC presentations epsilon top]

/-- The SAME arbitrary measurable original joint test survives the
reconstruction, including dependence on every omitted bottom spectator. -/
theorem lintegral_terminalFixedBackwardPrefix_eq_extend
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d data.incidence)
    {Q : Definition73GrowingHistoryPrefix d data.incidence last.val → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ history, Q history ∂backwardPrefixKernel schedule wellFormed.linePathWellFormed
        presentations epsilon last.val (Nat.le_of_lt last.isLt) top) =
      ∫⁻ history, Q (terminalFixedHistoryExtend data wellFormed schedule last hlast allC top history)
        ∂backwardPrefixKernel fixedSchedule fixedPath
          (terminalFixedPresentations data wellFormed schedule last presentations) epsilon
          (Fixed).atomCount le_rfl
          (lineRestrict (terminalFixedLineEmbedding data wellFormed schedule last hlast allC) top) := by
  rw [terminalFixedBackwardPrefix_eq_map_extend
    data wellFormed schedule last hlast allC presentations epsilon top,
    lintegral_map hQ
      (measurable_terminalFixedHistoryExtend data wellFormed schedule last hlast allC top)]

end
end Boltzmann.Molecule.TerminalFixedSourceReconstruction
