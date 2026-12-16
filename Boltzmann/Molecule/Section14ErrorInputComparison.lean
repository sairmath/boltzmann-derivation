module

public import Boltzmann.Molecule.Section14InputTwist
public import Boltzmann.Molecule.Definition73ODeletionTimeDomain
public import Boltzmann.Molecule.Definition73ODeletionRetainedRegularity

/-!
# The literal (14.1) input decreases after deleting the extra error O

The actual bottom-end bijection keeps every original density factor and
its plus spatial shift. The full strict time domain descends to the
retained clocks. Thus the absolute original input is bounded by the
actual retained input on every regular original contact state, including
signed densities. This is the concrete test used in the fixed-root
error deletion comparison; no observable-descent hypothesis is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion
open Classical MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

/-- The actual original Section 14 test is bounded by the retained one,
with its strict whole domain and all literal bottom density factors. -/
theorem section14InputQ_abs_le {source target : MoleculeData}
    (deletion : ODeletion source target) {d : ℕ}
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (density : PhasePoint d → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    |source.section14InputQ tau density state| ≤
      |target.section14InputQ tau density (deletion.definition73RealAssociatedStateTransport state)| := by
  by_cases domain : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau
  · have targetDomain := deletion.definition73RealAtomTimesTransport_mem_realAssociatedTimeDomain tau state.2 domain
    change (deletion.definition73RealAssociatedStateTransport state).2 ∈
      definition73RealAssociatedTimeDomain target.layers tau at targetDomain
    unfold MoleculeData.section14InputQ
    rw [ite_eq_left domain, ite_eq_left targetDomain]
    have products :
        (∏ edge : source.incidence.BottomEnd,
          density ((state.1 edge.val).1 +
            (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)) • (state.1 edge.val).2,
            (state.1 edge.val).2)) =
        ∏ edge : target.incidence.BottomEnd,
          density (((deletion.definition73RealAssociatedStateTransport state).1 edge.val).1 +
            (((target.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)) •
              ((deletion.definition73RealAssociatedStateTransport state).1 edge.val).2,
            ((deletion.definition73RealAssociatedStateTransport state).1 edge.val).2) := by
      rw [← deletion.bottomEndEquiv.prod_comp]
      apply Finset.prod_congr rfl
      intro edge _
      have readback := deletion.upperRepresentativePhaseTransport_bottomEndEquiv_of_regular
        presentations epsilon state regular edge
      change density _ = density _
      change density ((state.1 edge.val).1 +
          (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)) • (state.1 edge.val).2,
          (state.1 edge.val).2) =
        density ((deletion.upperRepresentativePhaseTransport state.1 (deletion.bottomEndEquiv edge).val).1 +
          (((target.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)) •
            (deletion.upperRepresentativePhaseTransport state.1 (deletion.bottomEndEquiv edge).val).2,
          (deletion.upperRepresentativePhaseTransport state.1 (deletion.bottomEndEquiv edge).val).2)
      rw [readback, ← deletion.bounds_eq]
    exact (congrArg abs products).le
  · rw [MoleculeData.section14InputQ, ite_eq_right domain, abs_zero]
    exact abs_nonneg _

end
end Boltzmann.Molecule.ODeletion
