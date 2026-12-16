module

public import Boltzmann.Molecule.ComponentRestrictionInitialGain
public import Boltzmann.Molecule.Cutting.InitialGainAllocation
public import Boltzmann.Estimates.Prop1217ActualInheritedSupportEntry

/-!
# Initial gains on the actual Proposition 12.17 free/fixed cut

Transport only selected ORIGINAL bottom identities through the existing
endpoint-exact general cut and its actual component restrictions. Empty
ends follow the existing free-side convention. Newly exposed bottoms get
no mark. The physical phase reader is the existing reader of the very same
inherited end. This is scalar and identity transport, not an assumed
integral bound or a replacement for the remaining support-count producer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open OvSegment.GeneralCutInheritedEnds OvSegment.GeneralCutLayers

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local instance 900] Fintype.ofFinite

variable (data : MoleculeData) (wf : data.WellFormed)
variable (A : AtomSubmolecule data) (gain : InitialGainSet data)

/-- Every original mark, and only an original mark, survives on the actual
whole cut, before its free/fixed outputs are separated. -/
def q1217ActualWholeCutGain : InitialGainSet (generalCutData data wf A) where
  ends := gain.ends.map (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A)
  lowestLayer nonempty := by
    obtain ⟨edge, member⟩ := nonempty
    obtain ⟨original, belongs, _⟩ := Finset.mem_map.mp member
    exact gain.lowestLayer ⟨original, belongs⟩
  startsAtOne edge member := by
    obtain ⟨original, belongs, rfl⟩ := Finset.mem_map.mp member
    exact (congrArg Subtype.val (generalCutLayers_start_retained
      wf.linePathWellFormed wf.parentAcyclic A data.layers original)).trans
        (gain.startsAtOne original belongs)
  unlinked edge member link incident := by
    obtain ⟨original, belongs, rfl⟩ := Finset.mem_map.mp member
    change generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A original ∈
      Sym2.map (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A)
        (data.links.linkEnds link) at incident
    obtain ⟨old, oldIncident, same⟩ := Sym2.mem_map.mp incident
    have equal := (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A).injective same
    subst old
    exact gain.unlinked original belongs link oldIncident

@[simp] theorem q1217_actual_whole_cut_gain_mem (ending : data.incidence.BottomEnd) :
    generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A ending ∈
      (q1217ActualWholeCutGain data wf A gain).ends ↔ ending ∈ gain.ends := by
  change _ ∈ gain.ends.map (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A) ↔ _
  constructor
  · intro member
    obtain ⟨original, belongs, same⟩ := Finset.mem_map.mp member
    have equal := (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A).injective same
    exact equal ▸ belongs
  · intro member
    exact Finset.mem_map.mpr ⟨ending, member, rfl⟩

/-- The whole-cut factor is literally the original source factor. -/
theorem q1217_actual_whole_cut_gain_factor (d : ℕ) (epsilon : ℝ) :
    (q1217ActualWholeCutGain data wf A gain).factor d epsilon = gain.factor d epsilon := by
  simp [InitialGainSet.factor, q1217ActualWholeCutGain]

/-- Marks on the actual standalone output are the exact restriction of
those original identities; isolation is never recomputed. -/
def q1217ActualOutputGain (side : Bool) :
    InitialGainSet (generalCutOutputData data wf A side) :=
  (generalCutOutputRealization data wf A side).restrictInitialGain
    (q1217ActualWholeCutGain data wf A gain)

/-- Read an actual output mark through its genuine restriction decoder. -/
theorem q1217_actual_output_gain_mem (side : Bool)
    (ending : (generalCutOutputData data wf A side).incidence.BottomEnd) :
    ending ∈ (q1217ActualOutputGain data wf A gain side).ends ↔
      ((generalCutOutputRealization data wf A side).bottomEndEquiv.symm ending).val ∈
        (q1217ActualWholeCutGain data wf A gain).ends := by
  have result := (generalCutOutputRealization data wf A side).mem_restrictInitialGain
    (q1217ActualWholeCutGain data wf A gain)
    ((generalCutOutputRealization data wf A side).bottomEndEquiv.symm ending)
  simpa only [Equiv.apply_symm_apply, q1217ActualOutputGain] using result

/-- An actual reached bottom gets a mark exactly when the original one
was selected. Its edge form and physical phase are unchanged. -/
theorem q1217_actual_reached_gain_readers
    (closed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ A →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    {d : ℕ} (source : Definition73AllEdgePhaseConfiguration d data.incidence)
    (ending : {ending : data.incidence.BottomEnd //
      data.incidence.LineIntersectsAtomSet A (data.incidence.lineOfEdge ending.val)}) :
    let native := q1217ActualReachedBottomEmbedding data wf A closed ending
    (native ∈ (q1217ActualOutputGain data wf A gain true).ends ↔ ending.val ∈ gain.ends) ∧
      (generalCutOutputData data wf A true).incidence.edgeForm native.val =
        data.incidence.edgeForm ending.val.val ∧
      p1218_actual_output_phase_reader data wf A true d source native.val = source ending.val.val := by
  intro native
  obtain ⟨decoded, form, phase⟩ := q1217_actual_reached_bottom_readers data wf A closed source ending
  refine ⟨?_, form, phase⟩
  rw [q1217_actual_output_gain_mem, decoded]
  exact q1217_actual_whole_cut_gain_mem data wf A gain ending.val

/-- Every original empty gain is retained by the actual free output,
without requiring an atom, a partner, or a reached-line premise. -/
theorem q1217_actual_empty_gain_retained (ending : data.incidence.BottomEnd)
    (marked : ending ∈ gain.ends) (empty : data.incidence.edgeForm ending.val = .emptyEnd) :
    ∃ native ∈ (q1217ActualOutputGain data wf A gain true).ends,
      ((generalCutOutputRealization data wf A true).bottomEndEquiv.symm native).val =
        generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A ending := by
  let original := generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A ending
  have free : GeneralCutEdgeFree data wf A original.val :=
    generalCutEdgeFree_of_emptyEnd data wf A original.val
      ((generalCutBottomEndEmbedding_form wf.linePathWellFormed wf.parentAcyclic A ending).trans empty)
  let retained : ComponentRestrictionBottomEnd (generalCutData data wf A)
      (generalCutOutputComponents data wf A true) :=
    ⟨original, (generalCutOutput_component_mem_iff data wf A true _).mpr (decide_eq_true free)⟩
  let native := (generalCutOutputRealization data wf A true).bottomEndEquiv retained
  have decode : ((generalCutOutputRealization data wf A true).bottomEndEquiv.symm native).val = original :=
    congrArg Subtype.val ((generalCutOutputRealization data wf A true).bottomEndEquiv.symm_apply_apply retained)
  refine ⟨native, ?_, decode⟩
  rw [q1217_actual_output_gain_mem, decode]
  exact (q1217_actual_whole_cut_gain_mem data wf A gain ending).mpr marked

/-- The retained empty gain uses the actual empty output and unchanged
physical phase, even though no selected atom lies on its line. -/
theorem q1217_actual_empty_gain_readers {d : ℕ}
    (source : Definition73AllEdgePhaseConfiguration d data.incidence)
    (ending : data.incidence.BottomEnd)
    (marked : ending ∈ gain.ends) (empty : data.incidence.edgeForm ending.val = .emptyEnd) :
    ∃ native ∈ (q1217ActualOutputGain data wf A gain true).ends,
      (generalCutOutputData data wf A true).incidence.edgeForm native.val = .emptyEnd ∧
      p1218_actual_output_phase_reader data wf A true d source native.val = source ending.val := by
  obtain ⟨native, member, decoded⟩ := q1217_actual_empty_gain_retained data wf A gain ending marked empty
  let restriction := generalCutOutputRealization data wf A true
  have edges : (restriction.edgeEquiv.symm native.val).val =
      (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A ending).val := by
    have mapped := restriction.bottomEndEquiv_edge (restriction.bottomEndEquiv.symm native)
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]
    exact congrArg Subtype.val decoded
  refine ⟨native, member, ?_, ?_⟩
  · have form := restriction.edgeForm_map (restriction.edgeEquiv.symm native.val)
    rw [Equiv.apply_symm_apply, edges] at form
    exact form.trans ((generalCutBottomEndEmbedding_form wf.linePathWellFormed wf.parentAcyclic A ending).trans empty)
  · change OvSegment.GeneralCutPhaseReader.generalCutPhaseReader
      wf.linePathWellFormed wf.parentAcyclic A d source
      (restriction.edgeEquiv.symm native.val).val = _
    rw [edges]
    exact OvSegment.GeneralCutPhaseReader.generalCutPhaseReader_named_untouched
      wf.linePathWellFormed wf.parentAcyclic A d source _

/-- The two ACTUAL output gain counts partition the original count.
The same mark cannot be paid on both sides, and an empty end is included. -/
theorem q1217_actual_output_gain_card_partition :
    (q1217ActualOutputGain data wf A gain true).ends.card +
      (q1217ActualOutputGain data wf A gain false).ends.card = gain.ends.card := by
  change ((generalCutOutputRealization data wf A true).restrictInitialGain
    (q1217ActualWholeCutGain data wf A gain)).ends.card +
    ((generalCutOutputRealization data wf A false).restrictInitialGain
      (q1217ActualWholeCutGain data wf A gain)).ends.card = _
  rw [ComponentRestrictionRealization.restrictInitialGain_card_eq_filter,
    ComponentRestrictionRealization.restrictInitialGain_card_eq_filter]
  simp only [generalCutOutput_fixed_component_iff]
  rw [Finset.card_filter_add_card_filter_not]
  exact Finset.card_map _

/-- The cut's actual free and fixed gains multiply to precisely the
original scalar, independently of phase or integration variables. -/
theorem q1217_actual_output_gain_factor_partition (d : ℕ) (epsilon : ℝ) :
    gain.factor d epsilon =
      (q1217ActualOutputGain data wf A gain true).factor d epsilon *
        (q1217ActualOutputGain data wf A gain false).factor d epsilon := by
  unfold InitialGainSet.factor
  rw [← pow_add, q1217_actual_output_gain_card_partition]

/-- Attach the proved scalar partition to the SAME physical integrand,
pointwise on its existing domain. No new integrand, measure, bound, or
independence assumption is introduced. -/
theorem q1217_actual_output_gain_same_integrand {domain : Type*}
    (d : ℕ) (epsilon : ℝ) (Q : domain → ℝ) (z : domain) :
    gain.factor d epsilon * Q z =
      (q1217ActualOutputGain data wf A gain true).factor d epsilon *
        ((q1217ActualOutputGain data wf A gain false).factor d epsilon * Q z) := by
  rw [q1217_actual_output_gain_factor_partition data wf A gain d epsilon, mul_assoc]

end
end Boltzmann.HardSphere
