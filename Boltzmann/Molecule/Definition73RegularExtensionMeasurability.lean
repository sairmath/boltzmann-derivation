module

public import Boltzmann.Molecule.Definition73RawScheduleIndependence

/-!
# Measurable bottom data admitting a constrained regular extension

Locked source: arXiv:2408.07818v3, Definition 7.3 and the bottom-conditioned
construction used in Proposition 7.5, printed pages 64--67.

For a fixed family of literal branch presentations and a set of complete
all-edge/time states, consider the bottom configurations admitting an
extension in that set which satisfies every atom's existing regular-contact
equations. This is a literal existential set, independent of a chosen atom
linearization. It is not a physical trajectory or prescribed-dynamics
indicator.

For any actual schedule, its raw bottom kernel assigns mass one to a
measurable state set exactly when such a regular extension exists there.
The proof uses the actual zero/Dirac fiber classification: a complete regular
extension fixes the fiber as its Dirac measure, while no complete regular
extension makes the whole fiber zero. Exact mass is not inferred from
support alone. Kernel measurability consequently proves measurability of the
existential bottom set, without appealing to projection of a measurable set.

The arbitrary measurable state set is retained literally, so separate strict,
closed or ordered time conditions can be imposed without identifying them.
All actual bottom ends, including empty ends, all original C/O kinds, all
real diameters and all dimensions are preserved. No global probability
claim, physical realization, grazing-null theorem, arbitrary fixed-end
integral, or identification of the complete paper Delta is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Literal bottom configurations admitting a complete all-atom regular
extension inside the supplied all-edge/time set. Neither a schedule nor a
physical realization is part of this defined existential condition. -/
def definition73RegularExtensionBottomSet
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (states : Set (Definition73AllEdgeRealAssociatedVariables d M)) :
    Set (Definition73BottomEndPhaseConfiguration d M) :=
  {bottom | ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
    definition73BottomEndPhaseRestriction state.1 = bottom ∧
      (∀ atom : M.Atom,
        state ∈ (presentations atom).definition73RegularContactStateSet epsilon) ∧
      state ∈ states}

namespace RawIncidence.Definition73AtomLinearization

/-- A measurable state set has mass one under the actual raw bottom fiber
exactly when it contains a complete regular extension of that same bottom.
The one and zero alternatives come from the actual Dirac and zero fiber
laws, not from a normalization hypothesis. -/
theorem definition73RawBottomBoundaryKernel_apply_eq_one_iff_regularExtension
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (states : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (hstates : MeasurableSet states)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom states = 1 ↔
      bottom ∈ definition73RegularExtensionBottomSet presentations epsilon states := by
  constructor
  · intro hmass
    by_cases hexists : ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
        definition73BottomEndPhaseRestriction state.1 = bottom ∧
          ∀ atom : M.Atom,
            state ∈ (presentations atom).definition73RegularContactStateSet epsilon
    · obtain ⟨state, hbottom, hregular⟩ := hexists
      rw [schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        hpath presentations epsilon bottom state hbottom hregular,
        Measure.dirac_apply' state hstates] at hmass
      have hmem : state ∈ states := by
        by_contra hnot
        simp only [Set.indicator_of_notMem hnot, zero_ne_one] at hmass
      exact ⟨state, hbottom, hregular, hmem⟩
    · rw [schedule.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
        hpath presentations epsilon bottom hexists] at hmass
      simp at hmass
  · rintro ⟨state, hbottom, hregular, hmem⟩
    rw [schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
      hpath presentations epsilon bottom state hbottom hregular]
    exact Measure.dirac_apply_of_mem hmem

/-- The existential regular-extension bottom set is measurable for every
literal measurable constraint on the complete state, because it is exactly
the mass-one level set of the actual raw kernel on that constraint. -/
theorem measurableSet_definition73RegularExtensionBottomSet
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (states : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (hstates : MeasurableSet states) :
    MeasurableSet (definition73RegularExtensionBottomSet presentations epsilon states) := by
  have heq : definition73RegularExtensionBottomSet presentations epsilon states =
      {bottom : Definition73BottomEndPhaseConfiguration d M |
        schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom states = 1} := by
    ext bottom
    exact (schedule.definition73RawBottomBoundaryKernel_apply_eq_one_iff_regularExtension
      hpath presentations epsilon states hstates bottom).symm
  rw [heq]
  exact measurableSet_eq_fun
    ((schedule.definition73RawBottomBoundaryKernel presentations epsilon).measurable_coe hstates)
    measurable_const

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
