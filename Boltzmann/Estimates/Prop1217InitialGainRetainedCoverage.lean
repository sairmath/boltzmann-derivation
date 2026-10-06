module

public import Boltzmann.Estimates.Prop129InitialGainClauseEight
public import Boltzmann.Estimates.Prop1217ActualHalfSupportCharges

/-!
# Actual retained-line coverage by original link-or-gain support

Keep the original upper selection, original rho and the two rho/2
thresholds. A none boundary already selects initial-link lines; they remain
valid support. At a positive boundary use the corrected source's actual
mixed Clause 8 producer, not the old link-only Exact F predicate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Original mixed support transported on the SAME actual prefix line
map and connected in the indicated actual atom region. -/
def q1217InitialGainSupportWithin (source : InitialGainMolecule) (target : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data target.data)
    (atoms : Finset target.data.incidence.Atom) (line : target.data.incidence.Line) : Prop :=
  ∃ support ∈ (q129InitialGainSupport source).map trace.lineEquiv.toEmbedding,
    support = line ∨ target.data.incidence.LinesConnectedVia atoms line support

/-- The actual retained selected lines supplied with mixed initial
support. The selection and surviving line set themselves are unchanged. -/
def q1217HalfInitialGainRetained (source : InitialGainMolecule) (target : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data target.data)
    {view : target.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper target view gamma K) : Finset target.data.incidence.Line :=
  (q1217HalfNoneRetained sel).filter
    (q1217InitialGainSupportWithin source target trace (view.atomsThinIio sel.zetaU))

private theorem linked_is_supported (source : InitialGainMolecule) (target : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data target.data)
    (line : target.data.incidence.Line)
    (linked : target.data.LineHasInitialLink target.wellFormed line) :
    line ∈ (q129InitialGainSupport source).map trace.lineEquiv.toEmbedding := by
  have belongs := (mem_linesWithInitialLink target line).mpr linked
  rw [← q1213_actual_prefix_initial_support source.molecule target trace] at belongs
  obtain ⟨original, oldMember, same⟩ := Finset.mem_map.mp belongs
  exact Finset.mem_map.mpr ⟨original,
    (q129_mem_initialGainSupport source original).mpr
      (Or.inl ((mem_linesWithInitialLink source.molecule original).mp oldMember)), same⟩

private theorem link_within_is_supported (source : InitialGainMolecule) (target : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data target.data)
    (atoms : Finset target.data.incidence.Atom) (line : target.data.incidence.Line)
    (linked : target.data.FormsInitialLinkWithin target.wellFormed atoms line) :
    q1217InitialGainSupportWithin source target trace atoms line := by
  obtain ⟨support, relation, initial⟩ := linked
  exact ⟨support, linked_is_supported source target trace support initial, relation⟩

private theorem retained_selected {target : LabeledMolecule}
    {view : target.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper target view gamma K)
    {line : target.data.incidence.Line} (member : line ∈ q1217HalfNoneRetained sel) :
    line ∈ sel.lineSet := by
  unfold q1217HalfNoneRetained at member
  split_ifs at member
  · exact member
  · exact (Finset.mem_sdiff.mp member).1

/-- A missing mixed-support line is a genuine actual Clause 8 exception;
cycle and other-root alternatives violate the original retained selection. -/
theorem q1217_initialGain_missing_subset_single (source : InitialGainMolecule)
    (target : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data target.data)
    (lowest : target.data.layers.bounds.ellLo = 1)
    {view : target.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper target view gamma K)
    (layer : AtomLayer target.data.layers.bounds) (boundary : sel.boundary = some layer) :
    q1217HalfNoneRetained sel \ q1217HalfInitialGainRetained source target trace sel ⊆
      q129InitialGainSingleLines source target trace layer (view.atomsThinIio ⟨sel.layerOne, 0⟩) := by
  have adjacent := sel.adjacent
  rw [boundary] at adjacent
  change layer.val + 1 = sel.layerOne.val at adjacent
  have lower := layer.lower_le
  have first : sel.layerOne.val ≠ 1 := by omega
  have before : (⟨sel.layerOne, 0⟩ : ThinLayer target.data.layers.bounds).Le sel.zetaU :=
    Or.inr ⟨rfl, Nat.zero_le _⟩
  have subset : view.atomsThinIio ⟨sel.layerOne, 0⟩ ⊆ view.atomsThinIio sel.zetaU := by
    intro atom inside
    obtain ⟨retained, earlier⟩ := (view.mem_atomsThinIio _ atom).mp inside
    exact (view.mem_atomsThinIio _ atom).mpr ⟨retained, ThinLayer.lt_of_lt_of_le earlier before⟩
  have region : q1213HalfLowerRegion view (layerSelectionLowestThin target.data.layers.bounds) sel.zetaU =
      view.atomsThinIio sel.zetaU := by
    apply Finset.filter_true_of_mem
    intro atom _
    exact layerSelectionLowestThin_le _ _
  intro line missing
  obtain ⟨retained, unsupported⟩ := Finset.mem_sdiff.mp missing
  have selected := retained_selected sel retained
  have crossing := (q1213_boundary_lineSet_subset target view sel.boundary sel.layerOne sel.thinIndex).1 selected
  rw [boundary] at crossing
  apply Finset.mem_filter.mpr
  refine ⟨crossing, ?_⟩
  intro connection
  rcases connection with initial | other
  · obtain ⟨support, marked, same | joined⟩ := initial
    · exact unsupported (Finset.mem_filter.mpr ⟨retained, support, marked, Or.inl same⟩)
    · exact unsupported (Finset.mem_filter.mpr ⟨retained, support, marked,
        Or.inr (target.data.incidence.toy_linesConnectedVia_mono subset joined)⟩)
  · have old : target.data.tr129ConnectedWithin target.wellFormed layer
        (view.atomsThinIio ⟨sel.layerOne, 0⟩) line := by
      rcases other with cycle | ⟨second, different, crosses, joined⟩
      · exact Or.inr (Or.inl cycle)
      · exact Or.inr (Or.inr ⟨second, different,
          (target.data.layers.mem_linesCrossingAt layer second).mp crosses, joined⟩)
    have larger := target.data.tr129connectedWithin_mono target.wellFormed layer subset old
    rcases larger with initial | cycle | ⟨second, different, crosses, joined⟩
    · exact unsupported (Finset.mem_filter.mpr ⟨retained,
        link_within_is_supported source target trace _ line initial⟩)
    · rw [q1217HalfNoneRetained, ite_eq_right first] at retained
      apply (Finset.mem_sdiff.mp retained).2
      apply Finset.mem_filter.mpr
      refine ⟨selected, Or.inl ?_⟩
      rwa [region]
    · rw [q1217HalfNoneRetained, ite_eq_right first] at retained
      apply (Finset.mem_sdiff.mp retained).2
      apply Finset.mem_filter.mpr
      refine ⟨selected, Or.inr ⟨second, ?_, different, ?_⟩⟩
      · rw [boundary]
        exact (target.data.layers.mem_linesCrossingAt layer second).mpr crosses
      · rwa [region]

/-- The real retained selection has original link-or-gain support except
for at most two lines per real O-prefix step. This accepts the corrected
source predicate, with no old Clause D or missing-support bound assumed. -/
theorem q1217_initialGain_actual_half_coverage_steps (source : InitialGainMolecule)
    (target : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}
    (member : source.ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix source.molecule.data target.data)
    (view : target.data.layers.Refinement) (empty : view.deleted = ∅)
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper target view gamma K) :
    (q1217HalfNoneRetained sel).card ≤
      (q1217HalfInitialGainRetained source target trace sel).card + 2 * trace.stepCount := by
  have lowest : target.data.layers.bounds.ellLo = 1 := by
    rw [← trace.bounds_eq]
    exact member.1
  cases boundary : sel.boundary with
  | none =>
      have supported : q1217HalfNoneRetained sel ⊆ q1217HalfInitialGainRetained source target trace sel := by
        intro line retained
        have initial := (q1213_boundary_lineSet_subset target view sel.boundary sel.layerOne sel.thinIndex).1
          (retained_selected sel retained)
        rw [boundary] at initial
        exact Finset.mem_filter.mpr ⟨retained, line,
          linked_is_supported source target trace line ((mem_linesWithInitialLink target line).mp initial),
          Or.inl rfl⟩
      exact (Finset.card_le_card supported).trans (Nat.le_add_right _ _)
  | some layer =>
      have successor := sel.adjacent
      rw [boundary] at successor
      change layer.val + 1 = sel.layerOne.val at successor
      have missing := (Finset.card_le_card
        (q1217_initialGain_missing_subset_single source target trace lowest sel layer boundary)).trans
          (q129_initialGain_actual_clause_eight_steps source target member trace view empty layer
            ⟨sel.layerOne, 0⟩ rfl successor.symm)
      have partition := Finset.card_le_card_sdiff_add_card
        (s := q1217HalfNoneRetained sel) (t := q1217HalfInitialGainRetained source target trace sel)
      omega

end
end Boltzmann.HardSphere
