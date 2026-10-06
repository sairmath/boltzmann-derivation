module

public import Boltzmann.Estimates.Prop1217CorrectedGoodSingleGainBudget
public import Boltzmann.Estimates.Prop1217InitialGainEndpointCharges

/-!
# Actual retained unary charges share the free-output gain factor

Original retained unary lines reach distinct original selected bottoms in
the actual free output. Their literal reached-bottom embedding injects
into that output's selected gain set. Its one factor therefore pays half
an upsilon for these actual unaries and half an upsilon for the corrected
good increase, through the Sound-output producer. The original free/fixed
factor partition remains exact; no second gain factor is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

noncomputable section

variable (source : InitialGainMolecule) (target : LabeledMolecule)
variable (trace : ODeletionPrefix source.molecule.data target.data)

/-- Actual unary retained lines inject into the original selected gain
bottoms of this same free output, rather than an assumed unary budget. -/
theorem q1217_actual_free_unary_count_bound
    (lowest : target.data.layers.bounds.ellLo = 1)
    {R : target.data.layers.Refinement} (empty : R.deleted = ∅)
    (ordered : ∀ a b, target.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper target R gamma K) :
    let A := R.atomsThinIcc (layerSelectionLowestThin target.data.layers.bounds) sel.zetaU
    let gain := q1217ActualOutputGain target.data target.wellFormed A
      (q1218ActualInitialGain trace source.gain) true
    (q1217HalfGainOnlyRetained source target trace sel).card ≤ gain.ends.card := by
  intro A gain
  obtain ⟨first, injective, actual⟩ :=
    q1217_initialGain_gainOnly_charges source target trace lowest empty ordered sel
  let chosen := q1217HalfGainOnlyRetained source target trace sel
  have closed : ∀ {ancestor descendant : target.data.incidence.Atom}, ancestor ∈ A →
      target.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
    q1217_actual_half_band_descendant_closed target.data R empty ordered sel.zetaU
  let embed := q1217ActualReachedBottomEmbedding target.data target.wellFormed A closed
  have retained (line : chosen) : line.val ∈ q1217HalfNoneRetained sel :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp line.property).1).1
  have reaches (line : chosen) :
      target.data.incidence.LineIntersectsAtomSet A
        (target.data.incidence.lineOfEdge (first line).val) :=
    q1217_half_supported_line_reaches_band R sel line.val (retained line) _ (actual line).2.2
  let native (line : chosen) := embed ⟨first line, reaches line⟩
  have marked (line : chosen) : native line ∈ gain.ends := by
    exact (q1217_initialGain_endpoint_actual_entry source target trace lowest empty ordered sel
      line.val (retained line) (first line) (actual line).1 (actual line).2.2).1
  let assign (line : chosen) : gain.ends := ⟨native line, marked line⟩
  have same : Function.Injective assign := by
    intro line other equal
    have nativeEqual : native line = native other := congrArg Subtype.val equal
    have original := congrArg Subtype.val (embed.injective nativeEqual)
    exact injective original
  have bound := Fintype.card_le_of_injective assign same
  simpa only [Fintype.card_coe, chosen] using bound

/-- The actual free-output scalar simultaneously pays its corrected-good
increase and the original retained unary selection, with no count premise. -/
theorem q1217_actual_free_corrected_good_unary_single_gain
    (lowest : target.data.layers.bounds.ellLo = 1)
    {R : target.data.layers.Refinement} (empty : R.deleted = ∅)
    (ordered : ∀ a b, target.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper target R gamma K) :
    let A := R.atomsThinIcc (layerSelectionLowestThin target.data.layers.bounds) sel.zetaU
    let data := generalCutOutputData target.data target.wellFormed A true
    let gain := q1217ActualOutputGain target.data target.wellFormed A
      (q1218ActualInitialGain trace source.gain) true
    ∀ {d : ℕ} (ctx : GoodnessContext d data.incidence)
      (s : OperationTree.State data.incidence (Definition94Variables d data.incidence))
      (_sound : s.molecule.Sound) (_positive : 0 < ctx.epsilon) (_small : ctx.epsilon ≤ 1)
      (four : ℕ),
    Real.rpow ctx.epsilon
        (proposition1217Gain d
          (({ ctx with restriction := s.restriction } : GoodnessContext d data.incidence).goodCount
            s.molecule) four) * gain.factor d ctx.epsilon ≤
      Real.rpow ctx.epsilon
        (proposition1217Gain d (q1217ActualRefinementGoodPositions gain ctx s).card four +
          upsilon d / 2 * ((q1217HalfGainOnlyRetained source target trace sel).card : ℝ)) := by
  intro A data gain d ctx s sound positive small four
  exact q1217_corrected_good_single_gain_factor_budget
    (generalCutOutputData_wellFormed target.data target.wellFormed A true)
    gain ctx s sound positive small four _
    (q1217_actual_free_unary_count_bound source target trace lowest empty ordered sel)

end
end Boltzmann.HardSphere
