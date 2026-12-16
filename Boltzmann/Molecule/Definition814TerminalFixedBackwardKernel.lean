module

public import Boltzmann.Molecule.Definition814TerminalFixedLineEmbedding
public import Boltzmann.Molecule.Definition73GrowingHistoryTruncation
public import Boltzmann.Molecule.Definition73RegularJointBackwardAssembly

/-!
# Actual terminal all-C fixed-output backward law

The original strict-prefix backward law restricts to the independently
constructed FULL backward law of the actual fixed output. Every ordered
owner and atom-kind correspondence is supplied by the actual terminal-cut
geometry and original-rank schedule, not assumed by the caller.

The equal-count transport uses the existing literal history truncation.
It keeps every recorded output pair and signed clock at the same numerical
index. The bottom block uses only the actual inherited-line embedding.
The raw-state corollary uses the existing two inverse terminal charts.

This is a restriction equality at every supplied original live top, with
arbitrary dimension and real epsilon, including zero fibers and empty fixed
carriers. It neither reconstructs discarded spectator bottoms nor replaces
any source marginal by volume. Native cut-source composition is separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalFixedBackwardKernel

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open TerminalCutSchedule TerminalFixedLineEmbedding
open BackwardPrefixJoint BackwardPrefixRestriction LiveLineRestriction
open RegularJointBackwardAssembly

noncomputable section

/-- An equality of counts changes neither the actual backward recursion
nor any history entry; it is not a choice of a same-cardinality schedule. -/
private theorem backwardPrefixKernel_map_equal_count {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount) (same : M.atomCount = count)
    (top : Definition73LinePhaseConfiguration d M) :
    (backwardPrefixKernel schedule hpath presentations epsilon count bound top).map
        (definition73GrowingHistoryTruncation (Nat.le_of_eq same)) =
      backwardPrefixKernel schedule hpath presentations epsilon M.atomCount le_rfl top := by
  subst count
  rw [definition73GrowingHistoryTruncation_self, Measure.map_id]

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

/-- Restrict only the original bottom block, then transport the proved
equal prefix count to the actual fixed output's full history carrier. -/
def terminalFixedHistoryRestrict
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (history : Definition73GrowingHistoryPrefix d data.incidence last.val) :
    Definition73GrowingHistoryPrefix d (Fixed) (Fixed).atomCount :=
  definition73GrowingHistoryTruncation
    (Nat.le_of_eq (terminalFixed_atomCount data wellFormed schedule last hlast))
    (historyRestrict (terminalFixedLineEmbedding data wellFormed schedule last hlast allC)
      wellFormed.linePathWellFormed fixedPath last.val history)

theorem measurable_terminalFixedHistoryRestrict
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C) :
    Measurable (terminalFixedHistoryRestrict (d := d) data wellFormed schedule last hlast allC) :=
  (measurable_definition73GrowingHistoryTruncation
    (Nat.le_of_eq (terminalFixed_atomCount data wellFormed schedule last hlast))).comp
      (measurable_historyRestrict
        (terminalFixedLineEmbedding data wellFormed schedule last hlast allC)
        wellFormed.linePathWellFormed fixedPath last.val)

/-- Exact bottom and full event/time readback. The only index operation
is the proved equality-count cast, which leaves its numerical value intact. -/
theorem terminalFixedHistoryRestrict_coordinates
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (history : Definition73GrowingHistoryPrefix d data.incidence last.val) :
    terminalFixedHistoryRestrict data wellFormed schedule last hlast allC history =
      (bottomRestrict (terminalFixedLineEmbedding data wellFormed schedule last hlast allC)
        wellFormed.linePathWellFormed fixedPath history.1,
        fun position => history.2
          (Fin.cast (terminalFixed_atomCount data wellFormed schedule last hlast) position)) := by
  apply Prod.ext
  · rfl
  · funext position
    apply congrArg history.2
    apply Fin.ext
    simp only [Fin.val_cast]

/-- The actual original prefix law maps to the independently constructed
full fixed-output law. All finite alignment premises are proved, not added. -/
theorem terminalFixedBackwardPrefix_map
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d data.incidence) :
    (backwardPrefixKernel schedule wellFormed.linePathWellFormed presentations epsilon
        last.val (Nat.le_of_lt last.isLt) top).map
        (terminalFixedHistoryRestrict data wellFormed schedule last hlast allC) =
      backwardPrefixKernel fixedSchedule fixedPath
        (terminalFixedPresentations data wellFormed schedule last presentations) epsilon
        (Fixed).atomCount le_rfl
        (lineRestrict (terminalFixedLineEmbedding data wellFormed schedule last hlast allC) top) := by
  let embedding := terminalFixedLineEmbedding data wellFormed schedule last hlast allC
  let countEq := terminalFixed_atomCount data wellFormed schedule last hlast
  have castIndex (position : Fin last.val) :
      Fin.cast countEq.symm position =
        (⟨position.val, Nat.lt_of_lt_of_le position.isLt (Nat.le_of_eq countEq.symm)⟩ :
          Fin (Fixed).atomCount) := by
    apply Fin.ext
    simp only [Fin.val_cast]
  have restricted :
      (backwardPrefixKernel schedule wellFormed.linePathWellFormed presentations epsilon
          last.val (Nat.le_of_lt last.isLt) top).map
          (historyRestrict embedding wellFormed.linePathWellFormed fixedPath last.val) =
        backwardPrefixKernel fixedSchedule fixedPath
          (terminalFixedPresentations data wellFormed schedule last presentations) epsilon
          last.val (Nat.le_of_eq countEq.symm) (lineRestrict embedding top) := by
    refine backwardPrefixKernel_map_restrict embedding schedule wellFormed.linePathWellFormed
      presentations fixedSchedule fixedPath
      (terminalFixedPresentations data wellFormed schedule last presentations)
      epsilon last.val (Nat.le_of_lt last.isLt) (Nat.le_of_eq countEq.symm) ?_ ?_ top
    · intro position
      have actual := terminalFixed_prefix_owners
        data wellFormed schedule last hlast allC presentations position
      dsimp only at actual
      rw [castIndex position] at actual
      exact actual
    · intro position
      have actual := terminalFixed_prefix_kind data wellFormed schedule last hlast position
      rw [castIndex position] at actual
      exact actual
  change (backwardPrefixKernel schedule wellFormed.linePathWellFormed presentations epsilon
      last.val (Nat.le_of_lt last.isLt) top).map
      (definition73GrowingHistoryTruncation (Nat.le_of_eq countEq) ∘
        historyRestrict embedding wellFormed.linePathWellFormed fixedPath last.val) = _
  rw [← Measure.map_map
    (measurable_definition73GrowingHistoryTruncation (Nat.le_of_eq countEq))
    (measurable_historyRestrict embedding wellFormed.linePathWellFormed fixedPath last.val), restricted]
  exact backwardPrefixKernel_map_equal_count fixedSchedule fixedPath
    (terminalFixedPresentations data wellFormed schedule last presentations) epsilon
    last.val (Nat.le_of_eq countEq.symm) countEq (lineRestrict embedding top)

/-- The SAME restriction followed by the EXISTING inverse terminal charts
is the fixed output's own full all-edge/real-time backward kernel. No
discarded original spectator coordinate is asserted reconstructible. -/
theorem terminalFixedBackwardRegularState_map
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d data.incidence) :
    (backwardPrefixKernel schedule wellFormed.linePathWellFormed presentations epsilon
        last.val (Nat.le_of_lt last.isLt) top).map
        ((terminalStateMeasurableEquiv fixedSchedule fixedPath
          (terminalFixedPresentations data wellFormed schedule last presentations)) ∘
          terminalFixedHistoryRestrict data wellFormed schedule last hlast allC) =
      backwardRegularStateKernel fixedSchedule fixedPath
        (terminalFixedPresentations data wellFormed schedule last presentations) epsilon
        (lineRestrict (terminalFixedLineEmbedding data wellFormed schedule last hlast allC) top) := by
  rw [backwardRegularStateKernel_apply,
    ← terminalFixedBackwardPrefix_map data wellFormed schedule last hlast allC presentations epsilon top]
  exact (Measure.map_map
    (terminalStateMeasurableEquiv fixedSchedule fixedPath
      (terminalFixedPresentations data wellFormed schedule last presentations)).measurable
    (measurable_terminalFixedHistoryRestrict data wellFormed schedule last hlast allC)).symm

end

end Boltzmann.Molecule.TerminalFixedBackwardKernel
