module

public import Boltzmann.Estimates.ActualEmptyLinkTerminal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Keeping unspent original links under one actual empty-terminal update

The finite product uses original Link identities and the SAME original bottom
reader. One chosen incident link is extracted; other incident factors are
dropped at most-one, while links with both owners elsewhere remain unchanged.
No ordering, good-count, native source factorization or extra gain is assumed.
Verification evidence is recorded in the accompanying source map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualUnspentInitialLinks

open Classical Boltzmann.Kinetic Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalStarOrigin ActualTerminalCoordinateChart
open ActualInitialLinkSectorTrace ActualEmptyLinkTerminal
open scoped ENNReal BigOperators

noncomputable section

variable {data : MoleculeData} {d : ℕ}

/-- One near-closed contribution at the literal original normalized bottom. -/
def originalNearClosedLinkWeight (wf : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (link : data.incidence.Link) : ℝ≥0∞ :=
  ENNReal.ofReal (if initialLinkDistance wf labels
    (definition73NormalizedBottomEndConfiguration wf.lineEndWellFormed labels state.1)
    link ≤ epsilon then 1 else initialLinkFarFactor d epsilon)

/-- The actual remaining original identity finset, with no duplicate factors. -/
def originalNearClosedLinkProduct (wf : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence) (epsilon : ℝ)
    (remaining : Finset data.incidence.Link)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ≥0∞ :=
  ∏ link ∈ remaining, originalNearClosedLinkWeight wf labels epsilon state link

/-- The existing full-star and terminal equivalences locate an original bottom. -/
def originalLinkTerminal {wf : data.WellFormed} (tree : CutTree data wf)
    (full : data.IsFull) (bottom : data.incidence.BottomEnd) :=
  (terminalStarSigmaEquiv tree).symm ((definition73FullStarEdgeEquiv full).symm bottom.1)

/-- Keep exactly the supplied links whose two endpoint owners avoid this owner. -/
def unspentOriginalLinks {wf : data.WellFormed} (tree : CutTree data wf)
    (full : data.IsFull) (owner : TerminalComponent tree)
    (remaining : Finset data.incidence.Link) : Finset data.incidence.Link := by
  classical
  exact remaining.filter fun link => ∀ bottom ∈ data.links.linkEnds link,
    (originalLinkTerminal tree full bottom).1 ≠ owner

private abbrev reassemble {wf : data.WellFormed} (tree : CutTree data wf)
    (full : data.IsFull)
    (inputs : ∀ part : TerminalComponent tree,
      Definition73RealAssociatedVariables d (terminalData tree part).incidence) :=
  definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full
    ((terminalMeasurableEquiv tree d).symm inputs)

private theorem reassemble_bottom {wf : data.WellFormed} (tree : CutTree data wf)
    (full : data.IsFull)
    (inputs : ∀ part : TerminalComponent tree,
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    (bottom : data.incidence.BottomEnd) :
    (reassemble tree full inputs).1 bottom.1 =
      (inputs (originalLinkTerminal tree full bottom).1).1
        (originalLinkTerminal tree full bottom).2 := by
  let located := originalLinkTerminal tree full bottom
  have read := terminalMeasurableEquiv_symm_phase tree d inputs located.1 located.2
  have original : terminalStarSigmaEquiv tree located =
      (definition73FullStarEdgeEquiv full).symm bottom.1 :=
    (terminalStarSigmaEquiv tree).apply_symm_apply _
  change ((terminalMeasurableEquiv tree d).symm inputs).1
    (terminalStarSigmaEquiv tree located) = _ at read
  rw [original] at read
  exact read

private theorem weight_endpoint (wf : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (link : data.incidence.Link) (first second : data.incidence.BottomEnd)
    (endpoints : data.links.linkEnds link = Sym2.mk first second) :
    originalNearClosedLinkWeight wf labels epsilon state link =
      ENNReal.ofReal (if ‖(state.1 first.1).1 - (state.1 second.1).1‖ ≤ epsilon
        then 1 else initialLinkFarFactor d epsilon) := by
  rw [originalNearClosedLinkWeight, initialLinkDistance_eq_of_linkEnds_eq_mk
    wf labels _ link first second endpoints]
  simp only [definition73NormalizedBottomEndConfiguration_apply,
    wf.lineEndWellFormed.bottomEndOf_lineOfEdge, Boltzmann.position, dist_eq_norm]

private theorem weight_le_one (ctx : MainEstimateCommonContext d)
    (wf : data.WellFormed) (labels : NormalizedLineLabeling data.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (link : data.incidence.Link) :
    originalNearClosedLinkWeight wf labels ctx.parameters.epsilon state link ≤ 1 := by
  unfold originalNearClosedLinkWeight
  apply ENNReal.ofReal_le_one.mpr
  split_ifs
  · exact le_rfl
  · exact Real.rpow_le_one ctx.parameters.epsilon_positive.le
      ctx.parameters.epsilon_lt_one.le (initialLinkUpsilon_pos d).le

/-- Every remaining product is at most one, including the empty product. -/
theorem originalNearClosedLinkProduct_le_one (ctx : MainEstimateCommonContext d)
    (wf : data.WellFormed) (labels : NormalizedLineLabeling data.incidence)
    (remaining : Finset data.incidence.Link)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    originalNearClosedLinkProduct wf labels ctx.parameters.epsilon remaining state ≤ 1 :=
  Finset.prod_le_one' (fun link _ => weight_le_one ctx wf labels state link)

/-- Majorize the supplied admissible WHOLE product without discarding any link. -/
theorem originalInitialLinkWeight_le_nearClosedProduct (ctx : MainEstimateCommonContext d)
    (wf : data.WellFormed) (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    originalInitialLinkWeight ctx data wf labels initialLinks state ≤
      originalNearClosedLinkProduct wf labels ctx.parameters.epsilon
        data.incidence.linkFinset state := by
  let z := definition73NormalizedBottomEndConfiguration wf.lineEndWellFormed labels state.1
  rcases initialLinks.satisfies z with ⟨contribution, allowed, valueEq⟩
  change ENNReal.ofReal (initialLinks.value z) ≤ _
  rw [valueEq, ENNReal.ofReal_prod_of_nonneg
    (fun link _ => ((allowed link).pos ctx.parameters.epsilon_positive).le)]
  apply Finset.prod_le_prod'
  intro link _
  apply ENNReal.ofReal_le_ofReal
  change contribution link ≤ if initialLinkDistance wf labels z link ≤
    ctx.parameters.epsilon then 1 else initialLinkFarFactor d ctx.parameters.epsilon
  split_ifs with near
  · rcases allowed link with close | far
    · exact close.2.le
    · rw [far.2]
      exact Real.rpow_le_one ctx.parameters.epsilon_positive.le
        ctx.parameters.epsilon_lt_one.le (initialLinkUpsilon_pos d).le
  · rcases allowed link with close | far
    · exact (near close.1).elim
    · exact far.2.le

/-- Both endpoint readbacks of every retained link avoid the changed coordinate. -/
theorem unspentOriginalLinkProduct_update (wf : data.WellFormed)
    (tree : CutTree data wf) (full : data.IsFull)
    (labels : NormalizedLineLabeling data.incidence) (epsilon : ℝ)
    (owner : TerminalComponent tree) (remaining : Finset data.incidence.Link)
    (inputs : ∀ part : TerminalComponent tree,
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    (value : Definition73RealAssociatedVariables d (terminalData tree owner).incidence) :
    originalNearClosedLinkProduct wf labels epsilon
        (unspentOriginalLinks tree full owner remaining)
        (reassemble tree full (Function.update inputs owner value)) =
      originalNearClosedLinkProduct wf labels epsilon
        (unspentOriginalLinks tree full owner remaining) (reassemble tree full inputs) := by
  classical
  apply Finset.prod_congr rfl
  intro link member
  change link ∈ remaining.filter _ at member
  obtain ⟨⟨first, second⟩, pairEq⟩ := Sym2.mk_surjective (data.links.linkEnds link)
  have endpoints : data.links.linkEnds link = Sym2.mk first second := pairEq.symm
  have firstDifferent := (Finset.mem_filter.mp member).2 first
    (by rw [endpoints]; exact Sym2.mem_mk_left _ _)
  have secondDifferent := (Finset.mem_filter.mp member).2 second
    (by rw [endpoints]; exact Sym2.mem_mk_right _ _)
  rw [weight_endpoint wf labels epsilon _ link first second endpoints,
    weight_endpoint wf labels epsilon _ link first second endpoints]
  simp only [reassemble_bottom, Function.update_of_ne firstDifferent,
    Function.update_of_ne secondDifferent]

/-- A genuine empty owner spends one supplied remaining incident link. All
other incident links are dropped, not reused; the filtered remainder is exact. -/
theorem exists_empty_link_extraction_update (ctx : MainEstimateCommonContext d)
    (wf : data.WellFormed) (tree : CutTree data wf) (full : data.IsFull)
    (forest : data.BottomInitialLinkGraphIsForest wf)
    (labels : NormalizedLineLabeling data.incidence)
    (remaining : Finset data.incidence.Link) (link : data.incidence.Link)
    (chosen : link ∈ remaining) (bottom : data.incidence.BottomEnd)
    (empty : data.incidence.edgeForm bottom.1 = .emptyEnd)
    (incident : bottom ∈ data.links.linkEnds link) :
    let located := originalLinkTerminal tree full
    ∃ other : data.incidence.BottomEnd,
      data.links.linkEnds link = Sym2.mk bottom other ∧
      (located bottom).1 ≠ (located other).1 ∧
      ∀ (inputs : ∀ part : TerminalComponent tree,
          Definition73RealAssociatedVariables d (terminalData tree part).incidence)
        (value : Definition73RealAssociatedVariables d
          (terminalData tree (located bottom).1).incidence),
        originalNearClosedLinkProduct wf labels ctx.parameters.epsilon remaining
            (reassemble tree full (Function.update inputs (located bottom).1 value)) ≤
          ENNReal.ofReal (if ‖(value.1 (located bottom).2).1 -
              ((inputs (located other).1).1 (located other).2).1‖ ≤ ctx.parameters.epsilon
            then 1 else initialLinkFarFactor d ctx.parameters.epsilon) *
          originalNearClosedLinkProduct wf labels ctx.parameters.epsilon
            (unspentOriginalLinks tree full (located bottom).1 remaining)
            (reassemble tree full inputs) := by
  classical
  intro located
  obtain ⟨other, endpoints, _distinct, different, _form, _only, _zero, _localFull⟩ :=
    original_empty_link_terminal_pair wf tree full forest labels link bottom empty incident
  refine ⟨other, endpoints, different, ?_⟩
  intro inputs value
  let owner := (located bottom).1
  let updated := reassemble tree full (Function.update inputs owner value)
  let kept := unspentOriginalLinks tree full owner remaining
  have subset : kept ⊆ remaining.erase link := by
    intro otherLink member
    change otherLink ∈ remaining.filter _ at member
    refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp member).1⟩
    intro same
    subst otherLink
    exact (Finset.mem_filter.mp member).2 bottom incident rfl
  have eraseBound :
      (∏ otherLink ∈ remaining.erase link,
        originalNearClosedLinkWeight wf labels ctx.parameters.epsilon updated otherLink) ≤
      originalNearClosedLinkProduct wf labels ctx.parameters.epsilon kept updated :=
    Finset.prod_le_prod_of_subset_of_le_one' subset
      (fun otherLink _ _ => weight_le_one ctx wf labels updated otherLink)
  have chosenWeight : originalNearClosedLinkWeight wf labels ctx.parameters.epsilon updated link =
      ENNReal.ofReal (if ‖(value.1 (located bottom).2).1 -
          ((inputs (located other).1).1 (located other).2).1‖ ≤ ctx.parameters.epsilon
        then 1 else initialLinkFarFactor d ctx.parameters.epsilon) := by
    rw [weight_endpoint wf labels ctx.parameters.epsilon updated link bottom other endpoints]
    dsimp only [updated]
    rw [reassemble_bottom, reassemble_bottom]
    have otherDifferent : (originalLinkTerminal tree full other).1 ≠
        (originalLinkTerminal tree full bottom).1 := different.symm
    simp only [owner, located, Function.update_self, Function.update_of_ne otherDifferent]
  calc
    _ = originalNearClosedLinkWeight wf labels ctx.parameters.epsilon updated link *
        ∏ otherLink ∈ remaining.erase link,
          originalNearClosedLinkWeight wf labels ctx.parameters.epsilon updated otherLink :=
      (Finset.mul_prod_erase remaining _ chosen).symm
    _ ≤ originalNearClosedLinkWeight wf labels ctx.parameters.epsilon updated link *
        originalNearClosedLinkProduct wf labels ctx.parameters.epsilon kept updated :=
      mul_le_mul_right eraseBound _
    _ = _ := by
      rw [chosenWeight, unspentOriginalLinkProduct_update]

end

end Boltzmann.Estimates.ActualUnspentInitialLinks
