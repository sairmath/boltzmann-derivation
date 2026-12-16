module

public import Boltzmann.Estimates.Prop1213OriginalHalfUpper

/-!
# Actual initially linked lines missing the entire lower cut band

An initially supported line not meeting the actual band through zetaU
either belongs to the selected boundary's next avoidance set, or has
already ended in a lower physical layer with no atom there. The latter
lines are genuine Clause 7 exceptions, counted by the existing total
rootless-component inventory of the SAME actual O-prefix. This bounds
unreached possible partner lines from original source data, not from an
assumed exception count, and includes the H0 boundary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- Initial-link support lines missing every actual atom in the band
from the genuine lowest thin layer through the selected upper fiber. -/
noncomputable def q1217HalfUnreachedInitial {M : LabeledMolecule} {R : M.data.layers.Refinement}
    {gamma : ℕ} {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper M R gamma K) :
    Finset M.data.incidence.Line :=
  (linesWithInitialLink M).filter fun line => ¬ M.data.incidence.LineIntersectsAtomSet
    (R.atomsThinIcc (layerSelectionLowestThin M.data.layers.bounds) sel.zetaU) line

/-- An unreached support line either still avoids the selected boundary's
next fiber cutoff or is an actual atomless ending-layer exception. -/
theorem q1217_half_unreached_initial_subset (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (R : M.data.layers.Refinement)
    {gamma : ℕ} {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper M R gamma K) :
    q1217HalfUnreachedInitial sel ⊆
      q1213BoundaryAvoiding M R sel.boundary sel.layerOne (sel.thinIndex + 1) ∪
        Finset.univ.biUnion (fun layer : AtomLayer M.data.layers.bounds =>
          M.data.incidence.tr129ClauseSevenExceptions R gamma layer) := by
  intro line member
  obtain ⟨initial, avoidsBand⟩ := Finset.mem_filter.mp member
  have avoidsFiber {layer : AtomLayer M.data.layers.bounds} {k : ℕ}
      (before : (⟨layer, k⟩ : ThinLayer M.data.layers.bounds).Le sel.zetaU) :
      ¬ M.data.incidence.LineIntersectsAtomSet (R.atomsAtThin ⟨layer, k⟩) line := by
    rintro ⟨atom, inFiber, onLine⟩
    exact avoidsBand ⟨atom, R.atomsAtThin_subset_atomsThinIcc
      (layerSelectionLowestThin_le _ _) before inFiber, onLine⟩
  have toAvoiding (crossing : line ∈ q1213BoundaryLines M sel.boundary) :
      line ∈ q1213BoundaryAvoiding M R sel.boundary sel.layerOne (sel.thinIndex + 1) := by
    apply Finset.mem_filter.mpr
    refine ⟨crossing, ?_⟩
    intro k small
    apply avoidsFiber
    exact Or.inr ⟨rfl, by change k ≤ sel.thinIndex; omega⟩
  cases boundary : sel.boundary with
  | none =>
      apply Finset.mem_union_left
      rw [boundary] at toAvoiding
      apply toAvoiding
      simpa only [boundary, q1213BoundaryLines] using initial
  | some below =>
      by_cases crosses : M.data.layers.LineCrossesAt line below
      · apply Finset.mem_union_left
        rw [boundary] at toAvoiding
        apply toAvoiding
        simpa only [boundary, q1213BoundaryLines] using
          (M.data.layers.mem_linesCrossingAt below line).mpr crosses
      · obtain ⟨link, incident⟩ := (mem_linesWithInitialLink M line).mp initial
        have start := M.wellFormed.initialLinkWellFormed.startLayer_eq_one_of_lineIncident
          M.wellFormed.lineEndWellFormed incident
        have low := AtomLayer.lower_le below
        have startBelow : (M.data.layers.startLayer line).val ≤ below.val := by omega
        cases finish : M.data.layers.finishLayer line with
        | rootSentinel =>
            exact False.elim (crosses ⟨startBelow, by simp only [finish, FinishLayer.StrictlyAfter]⟩)
        | physical last =>
            have lastLe : last.val ≤ below.val := by
              by_contra later
              apply crosses
              refine ⟨startBelow, ?_⟩
              rw [finish]
              change below.val < last.val
              omega
            have adjacent := sel.adjacent
            rw [boundary] at adjacent
            change below.val + 1 = sel.layerOne.val at adjacent
            have before (k : ℕ) : (⟨last, k⟩ : ThinLayer M.data.layers.bounds).Le sel.zetaU :=
              Or.inl (by change last.val < sel.layerOne.val; omega)
            apply Finset.mem_union_right
            apply Finset.mem_biUnion.mpr
            refine ⟨last, Finset.mem_univ _, ?_⟩
            apply (M.data.incidence.tr129mem_clauseSevenExceptions R gamma last line).mpr
            constructor
            · refine ⟨?_, ?_⟩
              · have lastLow := AtomLayer.lower_le last
                omega
              · simp only [finish, FinishLayer.Contains, le_refl]
            · rintro (zero | positive | crossing)
              · exact avoidsFiber (before 0) zero
              · obtain ⟨k, _, _, meets⟩ := positive
                exact avoidsFiber (before k) meets
              · have impossible := crossing.2
                simp only [finish, FinishLayer.StrictlyAfter, lt_self_iff_false] at impossible

/-- Original ExactIsF and the SAME actual O-prefix pay every unreached
partner line: at most next avoidance plus the actual deletion steps. -/
theorem q1217_actual_half_unreached_initial_count
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K) :
    (q1217HalfUnreachedInitial sel).card ≤
      q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1) + trace.stepCount := by
  have lowest : N.data.layers.bounds.ellLo = 1 := by
    rw [← trace.bounds_eq]
    exact member.1
  have subset := q1217_half_unreached_initial_subset N lowest R sel
  have counted := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
  have unionBound := Finset.card_biUnion_le (s := (Finset.univ : Finset (AtomLayer N.data.layers.bounds)))
    (t := fun layer => N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer)
  have each := Finset.sum_le_sum (s := (Finset.univ : Finset (AtomLayer N.data.layers.bounds)))
    (fun layer _ => q1213_actual_line_exceptions_le_unrooted N.data R parameters.recollisionCap empty cap layer)
  have total := q1213_actual_prefix_total_unrooted_le_steps M N member trace
  exact counted.trans (Nat.add_le_add_left (unionBound.trans (each.trans total)) _)

/-- Convert this genuine partner inventory to the unchanged original
total R using the actual selected-layer deletion budget. -/
theorem q1217_actual_half_unreached_initial_rho
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K) :
    (q1217HalfUnreachedInitial sel).card ≤
      q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1) +
        layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation :=
  (q1217_actual_half_unreached_initial_count M N member trace R empty cap sel).trans
    (Nat.add_le_add_left (q1213_actual_selected_steps_le_total_recollisions M N member trace chosen budget) _)

end Boltzmann.HardSphere
