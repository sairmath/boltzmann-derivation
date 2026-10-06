module

public import Boltzmann.Molecule.Definition814GeneralCutRecoveredOutputCoordinates
public import Boltzmann.Molecule.ActualGeneralFreeFullness
public import Boltzmann.Molecule.ComponentRestrictionTimeDomain

/-!
# Original clock/cap support descends to the SAME actual free state

For arbitrary actual output pairs, original recovery reads the free clocks
and STAR phases exactly. Actual fullness makes EVERY free-output edge a
STAR, including empty edges. New cut bonds need not be original bonds:
their genuine original ancestor paths preserve the strict clock order.
The existing complete-component time restriction theorem then gives the
full inherited free time domain, with the SAME layer width and speed cap.

The resulting literal indicator absorption retains the remaining free
clock/cap event. No fixed-copy agreement, contact, source-AE, kernel law,
finite mass, or continuation-test hypothesis is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRecoveredClockCapDescent

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment.GeneralCutParent
open GeneralCutRawStateRecovery GeneralCutRecoveredOutputCoordinates
open ActualGeneralFreeFullness
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed)
  (selection : Finset source.incidence.Atom)

local notation "A" => MoleculeData.incidence (generalCutOutputData source wf selection true)
local notation "B" => MoleculeData.incidence (generalCutOutputData source wf selection false)

/-- Every inherited layer interval and every free-child parent inequality
follow from the original strict domain, for arbitrary actual raw pairs. -/
theorem recovered_free_time_domain {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d (A))
    (child : Definition73AllEdgeRealAssociatedVariables d (B))
    (domain : (recoverOriginalCutPair source wf selection d (state, child)).2 ∈
      definition73RealAssociatedTimeDomain source.layers tau) :
    state.2 ∈ definition73RealAssociatedTimeDomain
      (generalCutOutputData source wf selection true).layers tau := by
  let times := (recoverOriginalCutPair source wf selection d (state, child)).2
  have whole : times ∈ definition73RealAssociatedTimeDomain
      (generalCutData source wf selection).layers tau := by
    constructor
    · intro atom
      exact domain.1 atom
    · intro parent descendant related
      exact definition73RealAssociatedTimeDomain_time_lt_of_precedes domain
        (generalCutRaw_parent_original_transGen wf.linePathWellFormed
          wf.parentAcyclic selection parent descendant related)
  let restriction := generalCutOutputRealization source wf selection true
  have inherited := restriction.pullbackRealAtomTimes_mem_realAssociatedTimeDomain tau times whole
  have read : (fun atom => times (restriction.atomEquiv.symm atom).val) = state.2 := by
    funext atom
    exact recoverOriginalCutPair_free_time source wf selection (state, child) atom
  rw [read] at inherited
  exact inherited

/-- Actual inherited fullness turns free-STAR readback into an all-free-edge
cap, including empty edges, with no condition on the supplied fixed child. -/
theorem recovered_free_all_edge_cap (full : source.IsFull) {d : ℕ} (L : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (A))
    (child : Definition73AllEdgeRealAssociatedVariables d (B))
    (cap : ∀ edge : source.incidence.Edge,
      ‖((recoverOriginalCutPair source wf selection d (state, child)).1 edge).2‖ ≤ L) :
    ∀ edge : (A).Edge, ‖(state.1 edge).2‖ ≤ L := by
  have freeFull := generalCutOutput_free_isFull source wf selection full
  intro edge
  let star : Definition73StarEdge (A) := (definition73FullStarEdgeEquiv freeFull).symm edge
  have read := recoverOriginalCutPair_free_star source wf selection (state, child) star
  have bounded := cap
    (generalCutOutputOriginalStarSumEquiv source wf selection (Sum.inl star)).val
  rw [read] at bounded
  exact bounded

/-- The complete original clock/cap event implies the complete inherited
free event at the SAME raw state, for every actual general-cut selection. -/
theorem recovered_clock_cap_mem_free (full : source.IsFull) {d : ℕ}
    (tau : PositiveLayerWidth) (L : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (A))
    (child : Definition73AllEdgeRealAssociatedVariables d (B))
    (member :
      (recoverOriginalCutPair source wf selection d (state, child)).2 ∈
          definition73RealAssociatedTimeDomain source.layers tau ∧
        ∀ edge : source.incidence.Edge,
          ‖((recoverOriginalCutPair source wf selection d (state, child)).1 edge).2‖ ≤ L) :
    state.2 ∈ definition73RealAssociatedTimeDomain
        (generalCutOutputData source wf selection true).layers tau ∧
      ∀ edge : (A).Edge, ‖(state.1 edge).2‖ ≤ L :=
  ⟨recovered_free_time_domain source wf selection tau state child member.1,
    recovered_free_all_edge_cap source wf selection full L state child member.2⟩

/-- Pointwise absorption of the remaining free indicator. Thus restricting
the original recovered unit test never loses the free clock/cap support. -/
theorem recovered_clock_cap_indicator_eq_free_mul (full : source.IsFull) {d : ℕ}
    (tau : PositiveLayerWidth) (L : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (A))
    (child : Definition73AllEdgeRealAssociatedVariables d (B)) :
    ({original : Definition73AllEdgeRealAssociatedVariables d source.incidence |
      original.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
        ∀ edge : source.incidence.Edge, ‖(original.1 edge).2‖ ≤ L}.indicator
          (fun _ => (1 : ℝ≥0∞)))
        (recoverOriginalCutPair source wf selection d (state, child)) =
      ({free : Definition73AllEdgeRealAssociatedVariables d (A) |
        free.2 ∈ definition73RealAssociatedTimeDomain
            (generalCutOutputData source wf selection true).layers tau ∧
          ∀ edge : (A).Edge, ‖(free.1 edge).2‖ ≤ L}.indicator
            (fun _ => (1 : ℝ≥0∞))) state *
        ({original : Definition73AllEdgeRealAssociatedVariables d source.incidence |
          original.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
            ∀ edge : source.incidence.Edge, ‖(original.1 edge).2‖ ≤ L}.indicator
              (fun _ => (1 : ℝ≥0∞)))
            (recoverOriginalCutPair source wf selection d (state, child)) := by
  classical
  by_cases member :
      (recoverOriginalCutPair source wf selection d (state, child)).2 ∈
          definition73RealAssociatedTimeDomain source.layers tau ∧
        ∀ edge : source.incidence.Edge,
          ‖((recoverOriginalCutPair source wf selection d (state, child)).1 edge).2‖ ≤ L
  · have free := recovered_clock_cap_mem_free source wf selection full tau L state child member
    simp [member, free]
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, member, ite_false, mul_zero]

end

end Boltzmann.Molecule.ActualRecoveredClockCapDescent
