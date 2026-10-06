module

public import Boltzmann.Estimates.Prop1213OriginalBoundaryThinCounts
public import Boltzmann.Estimates.Prop1213ActualTerminalAvoidance

/-!
# Actual terminal avoidance from H0 or a positive crossing boundary

Every original boundary line occurs in the next physical layer. For H0
this follows from the stored initial-link endpoint law at physical layer
one, even for empty lines. The SAME actual rootless-component inventory
then pays terminal thin avoidance, including the H0 to M1 case.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- The complete boundary's lines occur in the following actual physical
layer. H0 uses its original link endpoints, never a zero atom layer. -/
theorem q1213_boundary_occurs_next (M : LabeledMolecule)
    (lower : M.data.layers.bounds.ellLo = 1)
    (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds)
    (adjacent : q1213BoundaryIndex boundary + 1 = one.val)
    (line : M.data.incidence.Line) (member : line ∈ q1213BoundaryLines M boundary) :
    M.data.layers.LineOccursAt line one := by
  cases boundary with
  | none =>
      have oneValue : one.val = 1 := by simpa only [q1213BoundaryIndex, Nat.zero_add] using adjacent.symm
      obtain ⟨link, incident⟩ := (mem_linesWithInitialLink M line).mp member
      have start := M.wellFormed.initialLinkWellFormed.startLayer_eq_one_of_lineIncident
        M.wellFormed.lineEndWellFormed incident
      refine ⟨by omega, ?_⟩
      cases finish : M.data.layers.finishLayer line with
      | physical last =>
          change one.val ≤ last.val
          have lastLow := AtomLayer.lower_le last
          omega
      | rootSentinel => trivial
  | some below =>
      have crossing := (M.data.layers.mem_linesCrossingAt below line).mp member
      refine ⟨by change below.val + 1 = one.val at adjacent; have := crossing.1; omega, ?_⟩
      apply ((M.data.layers.finishLayer line).contains_iff_le_endpointIndex one).mpr
      have finish := ((M.data.layers.finishLayer line).strictlyAfter_iff_succ_le_endpointIndex below).mp crossing.2
      change below.val + 1 = one.val at adjacent
      omega

private theorem terminal_subset (M : LabeledMolecule)
    (lower : M.data.layers.bounds.ellLo = 1) (R : M.data.layers.Refinement) (gamma : ℕ)
    (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds)
    (adjacent : q1213BoundaryIndex boundary + 1 = one.val) :
    q1213BoundaryAvoiding M R boundary one (gamma + 2) ⊆
      M.data.layers.linesCrossingAt one ∪ M.data.incidence.tr129ClauseSevenExceptions R gamma one := by
  classical
  intro line member
  obtain ⟨initial, avoids⟩ := Finset.mem_filter.mp member
  by_cases crosses : M.data.layers.LineCrossesAt line one
  · exact Finset.mem_union_left _ ((M.data.layers.mem_linesCrossingAt one line).mpr crosses)
  · apply Finset.mem_union_right
    apply (M.data.incidence.tr129mem_clauseSevenExceptions R gamma one line).mpr
    refine ⟨q1213_boundary_occurs_next M lower boundary one adjacent line initial, ?_⟩
    rintro (zero | positive | crossing)
    · exact avoids 0 (by omega) zero
    · obtain ⟨k, _, bounded, meets⟩ := positive
      exact avoids k (by omega) meets
    · exact crosses crossing

/-- The original source and actual prefix pay terminal avoidance for
every boundary, including H0; no selector or terminal estimate is assumed. -/
theorem q1213_actual_boundary_terminal_avoidance
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (boundary : q1213Boundary N.data.layers.bounds) (one : AtomLayer N.data.layers.bounds)
    (adjacent : q1213BoundaryIndex boundary + 1 = one.val) :
    q1213BoundaryUShift N R boundary one (parameters.recollisionCap + 2) ≤
      q1213BoundaryCount N (some one) +
        layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  classical
  have lower : N.data.layers.bounds.ellLo = 1 := by
    rw [← trace.bounds_eq]
    exact member.1
  have counts := (Finset.card_le_card (terminal_subset N lower R parameters.recollisionCap
    boundary one adjacent)).trans (Finset.card_union_le _ _)
  have exceptionBound := q1213_actual_line_exceptions_le_unrooted N.data R
    parameters.recollisionCap empty cap one
  have pointBound : (q1213UnrootedPhysicalComponents N.data one).card ≤
      ∑ layer : AtomLayer N.data.layers.bounds, (q1213UnrootedPhysicalComponents N.data layer).card :=
    Finset.single_le_sum
      (f := fun layer : AtomLayer N.data.layers.bounds => (q1213UnrootedPhysicalComponents N.data layer).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ one)
  have totalBound := q1213_actual_selected_total_unrooted_le_recollisions M N member trace chosen budget
  exact counts.trans (Nat.add_le_add_left (exceptionBound.trans (pointBound.trans totalBound)) _)

end Boltzmann.HardSphere
