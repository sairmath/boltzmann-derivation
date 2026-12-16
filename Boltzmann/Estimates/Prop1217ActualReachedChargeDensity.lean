module

public import Boltzmann.Estimates.Prop1217ActualRetainedInitialCoverage
public import Boltzmann.Estimates.Prop1217ActualHalfReachedPartners

/-!
# Actual effective charges with all original exception losses accounted for

Combine the constructed initial-support coverage with the constructed
effective partner charges. Missing support costs at most 2R; unreached
partners cost at most twice the next avoidance count plus 2R. The original
absent-lower stopping rule supplies retained density. All counts and pair
maps are outputs on the SAME actual source. Distinct good-piece counting
and absorption of these explicit losses remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open scoped BigOperators

/-- Construct the actual reached effective charges and their density
inequality, keeping both the next avoidance count and all four R losses
explicit. No support, injection or final charging count is an input. -/
theorem q1217_actual_reached_charge_density
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data)
    (chosenLayers : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosenLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ a b, N.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (absent : lower.zetaD = none)
    (five : 2 * K.cFive⁻¹ ≤ 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N))) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    let chosen := q1217HalfLinkedRetained sel
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    let nextAvoidance := q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1)
    let total := layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation
    ∃ first second : {p // p ∈ chosen} → N.data.incidence.BottomEnd,
      Function.Injective first ∧
      (∀ p, N.data.incidence.edgeForm (first p).val ≠ .emptyEnd ∧ second p ≠ first p ∧
        Sym2.mk (first p) (second p) ∈ initialLinkReplacementBottomPairs N lowest candidate ∧
        (N.data.incidence.lineOfEdge (first p).val = p.val ∨
          N.data.incidence.LinesConnectedVia Y p.val (N.data.incidence.lineOfEdge (first p).val))) ∧
      (∀ p, N.data.incidence.LineIntersectsAtomSet A (N.data.incidence.lineOfEdge (second p).val) →
        N.data.incidence.edgeForm (second p).val ≠ .emptyEnd) ∧
      let reached := (Finset.univ.filter fun p => N.data.incidence.LineIntersectsAtomSet A
        (N.data.incidence.lineOfEdge (second p).val)).card
      (q1217HalfNoneRetained sel).card ≤ reached + 2 * nextAvoidance + 4 * total ∧
        (lower.rhoThird : ℝ) / 2 ≤ (reached : ℝ) + 2 * nextAvoidance + 4 * total := by
  intro lowest chosen Y A nextAvoidance total
  obtain ⟨first, second, injective, actual, nonempty, reachedBound⟩ :=
    q1217_actual_half_reached_partner_charges M N member trace R empty cap ordered sel candidate
  have coverage := q1217_actual_half_initial_coverage_steps M N member trace R empty sel
  have deletion := q1213_actual_selected_steps_le_total_recollisions M N member trace chosenLayers budget
  have count : (q1217HalfNoneRetained sel).card ≤
      (Finset.univ.filter fun p => N.data.incidence.LineIntersectsAtomSet A
        (N.data.incidence.lineOfEdge (second p).val)).card + 2 * nextAvoidance + 4 * total := by
    dsimp only [chosen, A, nextAvoidance, total] at *
    omega
  refine ⟨first, second, injective, actual, nonempty, count, ?_⟩
  have density := q1217_half_none_retained_count lower absent five
  have castCount : ((q1217HalfNoneRetained sel).card : ℝ) ≤
      ((Finset.univ.filter fun p => N.data.incidence.LineIntersectsAtomSet A
        (N.data.incidence.lineOfEdge (second p).val)).card : ℝ) + 2 * nextAvoidance + 4 * total := by
    exact_mod_cast count
  exact density.trans castCount

end Boltzmann.HardSphere
