module

public import Boltzmann.Molecule.Section14CanonicalInputTransport

/-! # Proposition 14.4: the whole original time-truncated input respects original isomorphisms -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory
open scoped BigOperators
noncomputable section

/-- The literal original common bottom input with the whole associated
time domain and root-time cutoff. This names a real test, not a measure
or integral operator. -/
def MoleculeData.section14TreeTimeInput {d : ℕ} (data : MoleculeData) (tau : PositiveLayerWidth)
    (time : ℝ) (input : PhasePoint d → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ :=
  if state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧ ∀ atom, state.2 atom < time
    then ∏ edge : data.incidence.BottomEnd, input (state.1 edge.val) else 0

/-- Measurability of the complete original test, including every strict
clock inequality together with every original bottom factor. -/
theorem MoleculeData.measurable_section14TreeTimeInput {d : ℕ} (data : MoleculeData) (tau : PositiveLayerWidth)
    (time : ℝ) (input : PhasePoint d → ℝ) (measurable : Measurable input) :
    Measurable (data.section14TreeTimeInput tau time input) := by
  have cutoff : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
      ∀ atom, state.2 atom < time} := by
    convert MeasurableSet.iInter (fun atom : data.incidence.Atom => measurableSet_lt
      ((measurable_pi_apply atom).comp (measurable_snd : Measurable
        (Prod.snd : Definition73AllEdgeRealAssociatedVariables d data.incidence → Definition73RealAtomTimes data.incidence)))
      (measurable_const : Measurable (fun _ : Definition73AllEdgeRealAssociatedVariables d data.incidence => time))) using 1
    ext state
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  unfold MoleculeData.section14TreeTimeInput
  refine Measurable.ite (p := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧ ∀ atom, state.2 atom < time)
    ?_ ?_ ?_
  · exact ((measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage
      measurable_snd).inter cutoff
  · apply Finset.measurable_prod
    intro edge _
    exact measurable.comp ((measurable_pi_apply edge.val).comp measurable_fst)
  · exact measurable_const

/-- The literal full product and the entire truncated original time
domain transport through the original state map with multiplicity one. -/
theorem MoleculeDataIso.section14TreeTimeInput_map {source target : MoleculeData}
    (iso : MoleculeDataIso source target) {d : ℕ} (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    target.section14TreeTimeInput tau time input (iso.incidenceIso.definition73RealStateMeasurableEquiv d state) =
      source.section14TreeTimeInput tau time input state := by
  have cutoff : (∀ atom, (iso.incidenceIso.definition73RealStateMeasurableEquiv d state).2 atom < time) ↔
      ∀ atom, state.2 atom < time := by
    constructor
    · intro all atom
      simpa only [iso.incidenceIso.definition73RealStateMeasurableEquiv_time] using all (iso.incidenceIso.atomEquiv atom)
    · intro all atom
      obtain ⟨old, rfl⟩ := iso.incidenceIso.atomEquiv.surjective atom
      simpa only [iso.incidenceIso.definition73RealStateMeasurableEquiv_time] using all old
  unfold MoleculeData.section14TreeTimeInput
  simp only [iso.definition73RealStateMeasurableEquiv_mem_timeDomain_iff, cutoff]
  split_ifs
  · rw [← iso.incidenceIso.bottomEndEquiv.prod_comp]
    apply Finset.prod_congr rfl
    intro edge _
    rw [RawIncidenceIso.coe_bottomEndEquiv, iso.incidenceIso.definition73RealStateMeasurableEquiv_phase]
  · rfl

end
end Boltzmann.Molecule
