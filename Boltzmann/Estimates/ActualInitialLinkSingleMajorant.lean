module

public import Boltzmann.Estimates.ActualInitialLinkSectorTrace

/-!
# One actual original link majorizes the retained full initial-link product

The supplied admissible factor is a product of the actual printed-relation
contributions. With 0 < epsilon <= 1, all other factors lie in [0,1], so the
product is bounded by the contribution of any supplied original link.
Its near-closed weight majorizes both allowed equality-boundary values.

The second endpoint evaluates this at the SAME original normalized bottom
configuration as originalInitialLinkWeight. No canonical boundary equality,
link factorization across cuts, external center or physical acceptance is
introduced. UNCOMPILED scratch draft; ROOT is the sole compiler.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualInitialLinkSingleMajorant

open Boltzmann.Kinetic Boltzmann.Molecule
open ActualInitialLinkSectorTrace
open scoped BigOperators ENNReal

noncomputable section

/-- The actual complete admissible link product is at most the near-closed
weight of any supplied original link, including either permitted boundary value. -/
theorem admissible_initialLink_value_le_single_near_closed
    {d : ℕ} {data : MoleculeData} (wf : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (z : Configuration d data.incidence.lineCount) (link : data.incidence.Link) :
    initialLinks.value z ≤
      if initialLinkDistance wf labels z link ≤ epsilon then 1
      else initialLinkFarFactor d epsilon := by
  classical
  rcases initialLinks.satisfies z with ⟨contribution, allowed, valueEq⟩
  have nonnegative (other : data.incidence.Link) : 0 ≤ contribution other :=
    ((allowed other).pos positive).le
  have atMostOne (other : data.incidence.Link) : contribution other ≤ 1 := by
    rcases allowed other with near | far
    · exact near.2.le
    · rw [far.2]
      exact Real.rpow_le_one positive.le small (initialLinkUpsilon_pos d).le
  have restBound :
      (data.incidence.linkFinset.erase link).prod contribution ≤ 1 :=
    Finset.prod_le_one₀ (fun other _ => nonnegative other)
      (fun other _ => atMostOne other)
  have chosenBound : initialLinks.value z ≤ contribution link := by
    rw [valueEq, ← Finset.mul_prod_erase data.incidence.linkFinset contribution
      (data.incidence.mem_linkFinset link)]
    exact mul_le_of_le_one_right (nonnegative link) restBound
  by_cases near : initialLinkDistance wf labels z link ≤ epsilon
  · rw [ite_eq_left near]
    exact chosenBound.trans (atMostOne link)
  · rw [ite_eq_right near]
    have chosenEq : contribution link = initialLinkFarFactor d epsilon := by
      rcases allowed link with allowedNear | allowedFar
      · exact (near allowedNear.1).elim
      · exact allowedFar.2
    exact chosenBound.trans_eq chosenEq

/-- The same single-link majorant for the exact retained original bottom
weight. The original link distance is not replaced by an external-center model. -/
theorem originalInitialLinkWeight_le_single_near_closed
    {d : ℕ} (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (link : data.incidence.Link) :
    originalInitialLinkWeight ctx data wf labels initialLinks state ≤
      ENNReal.ofReal
        (if initialLinkDistance wf labels
            (definition73NormalizedBottomEndConfiguration
              wf.lineEndWellFormed labels state.1) link ≤ ctx.parameters.epsilon
          then 1 else initialLinkFarFactor d ctx.parameters.epsilon) := by
  have bound := admissible_initialLink_value_le_single_near_closed wf labels
    ctx.parameters.epsilon_positive ctx.parameters.epsilon_lt_one.le initialLinks
    (definition73NormalizedBottomEndConfiguration wf.lineEndWellFormed labels state.1) link
  simpa only [originalInitialLinkWeight, definition73NormalizedBottomEndConfiguration] using
    ENNReal.ofReal_le_ofReal bound

end

end Boltzmann.Estimates.ActualInitialLinkSingleMajorant
