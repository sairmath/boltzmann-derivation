module

public import Boltzmann.Estimates.Prop1213ActualLineExceptions

/-!
# Actual terminal avoidance is paid by crossings and actual deletion defects

After every capped thin fiber has been inspected, an avoiding line has
no physical atom in the next layer. It either crosses that next layer or
is one of its literal Clause 7 exceptions. The same actual rootless
inventory pays all exceptions by the original deletion count and total R.
No terminal avoidance estimate or selector is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

private theorem terminal_avoiding_subset
    (data : MoleculeData) (R : data.layers.Refinement) (gamma : ℕ)
    (below one : AtomLayer data.layers.bounds) (adjacent : below.val + 1 = one.val) :
    layerSelectionAvoiding data.layers R below one (gamma + 2) ⊆
      data.layers.linesCrossingAt one ∪ data.incidence.tr129ClauseSevenExceptions R gamma one := by
  classical
  intro line member
  obtain ⟨crossing, avoids⟩ := Finset.mem_filter.mp member
  have crossBelow := (data.layers.mem_linesCrossingAt below line).mp crossing
  by_cases crossOne : data.layers.LineCrossesAt line one
  · exact Finset.mem_union_left _ ((data.layers.mem_linesCrossingAt one line).mpr crossOne)
  · apply Finset.mem_union_right
    apply (data.incidence.tr129mem_clauseSevenExceptions R gamma one line).mpr
    have start : (data.layers.startLayer line).val ≤ one.val := by
      have old := crossBelow.1
      omega
    have finish : (data.layers.finishLayer line).Contains one := by
      apply ((data.layers.finishLayer line).contains_iff_le_endpointIndex one).mpr
      have old := ((data.layers.finishLayer line).strictlyAfter_iff_succ_le_endpointIndex below).mp crossBelow.2
      omega
    refine ⟨⟨start, finish⟩, ?_⟩
    rintro (zero | positive | crosses)
    · exact avoids 0 (by omega) zero
    · obtain ⟨k, _, bounded, meets⟩ := positive
      exact avoids k (by omega) meets
    · exact crossOne crosses

/-- The capped actual next-layer avoidance count is bounded by its
crossings plus the SAME current total R, with no terminal-count input. -/
theorem q1213_actual_selected_terminal_avoidance_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (below one : AtomLayer N.data.layers.bounds) (adjacent : below.val + 1 = one.val) :
    layerSelectionUShift N.data.layers R below one (parameters.recollisionCap + 2) ≤
      layerSelectionCrossingCount N.data.layers one +
        layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  classical
  have counts := (Finset.card_le_card (terminal_avoiding_subset N.data R
    parameters.recollisionCap below one adjacent)).trans (Finset.card_union_le _ _)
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
