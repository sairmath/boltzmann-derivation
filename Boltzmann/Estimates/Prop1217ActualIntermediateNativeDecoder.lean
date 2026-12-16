module

public import Boltzmann.Estimates.Prop1217ActualNativeRestMass

/-!
# A measurable exact decoder for the actual intermediate native source

The true zero-or-unit kernel supplies measurability of its deterministic
state decoder: preimages of arbitrary measurable state sets are expressed
through the kernel's mass-one level sets. No measurability of a projection
or arbitrary choice of an exceptional boundary version is assumed.

At every genuine original state the decoder exactly inverts its actual
frontier. On valid inputs the kernel is unit Dirac at that genuine state;
failed fibers stay zero. The off-source default is merely a total value
for the decoder and contributes no source measure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open IntermediateRegularSource
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The genuine intermediate source has a measurable exact state decoder,
with validity determined by its actual mass and all genuine frontier
inputs recovered pointwise. Failed-contact fibers remain the zero measure. -/
theorem q1217_actual_intermediate_native_decoder
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) {epsilon : ℝ} (he : 0 < epsilon)
    (start : ℕ) (hstart : start ≤ M.atomCount) :
    let source := intermediateRegularStateKernel (d := d) schedule hpath p epsilon start hstart
    let frontier := fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      fun line => state.1 (schedule.definition73ScheduledFrontierEdges hpath p start hstart line)
    ∃ decode : Definition73LinePhaseConfiguration d M →
        Definition73AllEdgeRealAssociatedVariables d M,
      Measurable decode ∧
      (∀ live, source live = if source live Set.univ = 1 then Measure.dirac (decode live) else 0) ∧
      (∀ state, (∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon) →
        decode (frontier state) = state) ∧
      ∀ live, source live Set.univ = 1 →
        (∀ atom, decode live ∈ (p atom).definition73RegularContactStateSet epsilon) ∧
        frontier (decode live) = live := by
  intro source frontier
  let valid := fun live : Definition73LinePhaseConfiguration d M =>
    ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
      (∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon) ∧ frontier state = live
  let decode := fun live : Definition73LinePhaseConfiguration d M =>
    if witness : valid live then witness.choose else 0
  have decode_spec {live : Definition73LinePhaseConfiguration d M} (witness : valid live) :
      (∀ atom, decode live ∈ (p atom).definition73RegularContactStateSet epsilon) ∧
        frontier (decode live) = live := by
    simpa only [decode, dite_eq_left witness] using witness.choose_spec
  have valid_source {live : Definition73LinePhaseConfiguration d M} (witness : valid live) :
      source live = Measure.dirac (decode live) := by
    have facts := decode_spec witness
    have fixed := q1217_actual_intermediate_native_fixed_point schedule hpath p he
      start hstart (decode live) facts.1
    change source (frontier (decode live)) = Measure.dirac (decode live) at fixed
    rw [facts.2] at fixed
    exact fixed
  have invalid_source {live : Definition73LinePhaseConfiguration d M} (absent : ¬ valid live) :
      source live = 0 := by
    rcases q1217_actual_intermediate_zero_or_dirac schedule hpath p he start hstart live with
      zero | ⟨state, contact, readback, _dirac⟩
    · exact zero
    · exact False.elim (absent ⟨state, contact, readback⟩)
  have hdecode : Measurable decode := by
    intro states hstates
    have hmass : MeasurableSet {live | source live states = 1} :=
      measurableSet_eq_fun (source.measurable_coe hstates) measurable_const
    have hvalid : MeasurableSet {live | source live Set.univ = 1} :=
      measurableSet_eq_fun (source.measurable_coe MeasurableSet.univ) measurable_const
    have hoff : MeasurableSet (if (0 : Definition73AllEdgeRealAssociatedVariables d M) ∈ states
        then {live | source live Set.univ ≠ 1} else ∅) := by
      split_ifs
      · exact hvalid.compl
      · exact MeasurableSet.empty
    have preimage : decode ⁻¹' states = {live | source live states = 1} ∪
        (if (0 : Definition73AllEdgeRealAssociatedVariables d M) ∈ states
          then {live | source live Set.univ ≠ 1} else ∅) := by
      ext live
      by_cases witness : valid live
      · have same := valid_source witness
        by_cases member : decode live ∈ states <;>
          simp [same, Measure.dirac_apply' _ hstates, member]
      · have zero := invalid_source witness
        by_cases member : (0 : Definition73AllEdgeRealAssociatedVariables d M) ∈ states <;>
          simp [zero, decode, dite_eq_right witness, member]
    rw [preimage]
    exact hmass.union hoff
  refine ⟨decode, hdecode, ?_, ?_, ?_⟩
  · intro live
    by_cases witness : valid live
    · rw [valid_source witness]
      simp
    · rw [invalid_source witness]
      simp
  · intro state contact
    have witness : valid (frontier state) := ⟨state, contact, rfl⟩
    have decoded := valid_source witness
    have original := q1217_actual_intermediate_native_fixed_point schedule hpath p he
      start hstart state contact
    exact injective_dirac (decoded.symm.trans original)
  · intro live mass
    by_cases witness : valid live
    · exact decode_spec witness
    · rw [invalid_source witness] at mass
      simp at mass

end

end Boltzmann.HardSphere
