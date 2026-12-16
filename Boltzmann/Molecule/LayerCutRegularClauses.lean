module

public import Boltzmann.Molecule.LayerCutConnections
public import Boltzmann.Molecule.LayerCutInitialLinkIncidence

/-!
# Exact regular-clause transport with the bottom boundary retained

Both quantifier blocks of Definition 3.20(1b) transfer through the
complete line and atom-component carriers. Connection to another crossing
line preserves actual inequality as well as real atom intersections.
Clause (1d) is transported at the ORIGINAL bottom only: every singleton
cut selects its own bottom branch, so no above-layer predecessor clause
is silently replaced by a statement about the cut's initial links.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- The actual sole-layer crossing set names exactly original crossing lines. -/
theorem layerCutCrossing_naming_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (line : data.ExactLayerLine layer) :
    data.layerCutLineEquivIdentity layer line ∈
        (data.layerCutMoleculeData h layer).layers.linesCrossingAt
          (data.layerCutSoleLayer layer) ↔
      line.1 ∈ data.layers.linesCrossingAt layer := by
  erw [LayerData.mem_linesCrossingAt, LayerData.mem_linesCrossingAt]
  change (data.layerCutLayerData h layer (data.layerCutInitialLinkCount layer)).LineCrossesAt
      (data.layerCutLineEquivIdentity layer line)
      (data.layerCutLayerData h layer (data.layerCutInitialLinkCount layer)).bounds.top ↔ _
  rw [LayerData.lineCrossesAt_top_iff_isRootLine]
  exact data.layerCutLayerData_isRootLine_naming_iff h layer
    (data.layerCutInitialLinkCount layer) line

/-- Both the complete occurring-line and atom-component halves of (1b)
are equivalent for the actual cut and the original selected layer. -/
theorem layerCutDefinition320ClauseBAt_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    (data.layerCutMoleculeData h layer).Definition320ClauseBAt
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer) ↔
      data.Definition320ClauseBAt h layer := by
  constructor
  · rintro ⟨lineClause, componentClause⟩
    constructor
    · intro line member
      let original : data.ExactLayerLine layer := ⟨line, member⟩
      have targetMember := (data.layerCutMoleculeData h layer).layers.mem_linesOccurringAt
        (data.layerCutSoleLayer layer) (data.layerCutLineEquivIdentity layer original)
      rcases lineClause _ (targetMember.mpr
        (data.layerCutLayerData_lineOccursAt_soleLayer h layer
          (data.layerCutInitialLinkCount layer) _)) with connected | crossing
      · rcases connected with ⟨root, rootMember, connected⟩
        obtain ⟨sourceRoot, rfl⟩ := (data.layerCutLineEquivIdentity layer).surjective root
        exact Or.inl ⟨sourceRoot.1,
          (data.layerCutCrossing_naming_iff h layer sourceRoot).mp rootMember,
          (data.layerCutLinesConnectedVia_iff h layer original sourceRoot).mp connected⟩
      · exact Or.inr ((data.layerCutCrossing_naming_iff h layer original).mp crossing)
    · intro component
      obtain ⟨root, rootMember, meets⟩ := componentClause
        (data.layerCutLayerComponentEquiv h layer component)
      obtain ⟨sourceRoot, rfl⟩ := (data.layerCutLineEquivIdentity layer).surjective root
      exact ⟨sourceRoot.1,
        (data.layerCutCrossing_naming_iff h layer sourceRoot).mp rootMember,
        (data.layerCutLineMeetsLayerComponent_iff h layer component sourceRoot).mp meets⟩
  · rintro ⟨lineClause, componentClause⟩
    constructor
    · intro line _
      obtain ⟨original, rfl⟩ := (data.layerCutLineEquivIdentity layer).surjective line
      rcases lineClause original.1 original.2 with connected | crossing
      · rcases connected with ⟨root, rootMember, connected⟩
        let sourceRoot : data.ExactLayerLine layer :=
          ⟨root, data.layers.linesCrossingAt_subset_linesOccurringAt layer rootMember⟩
        exact Or.inl ⟨data.layerCutLineEquivIdentity layer sourceRoot,
          (data.layerCutCrossing_naming_iff h layer sourceRoot).mpr rootMember,
          (data.layerCutLinesConnectedVia_iff h layer original sourceRoot).mpr connected⟩
      · exact Or.inr ((data.layerCutCrossing_naming_iff h layer original).mpr crossing)
    · intro component
      obtain ⟨original, rfl⟩ := (data.layerCutLayerComponentEquiv h layer).surjective component
      obtain ⟨root, rootMember, meets⟩ := componentClause original
      let sourceRoot : data.ExactLayerLine layer :=
        ⟨root, data.layers.linesCrossingAt_subset_linesOccurringAt layer rootMember⟩
      exact ⟨data.layerCutLineEquivIdentity layer sourceRoot,
        (data.layerCutCrossing_naming_iff h layer sourceRoot).mpr rootMember,
        (data.layerCutLineMeetsLayerComponent_iff h layer original sourceRoot).mpr meets⟩

/-- A different crossing line remains different under the full actual line
equivalence, and its connection retains both genuine atom witnesses. -/
theorem layerCutConnectedToAnotherCrossingLine_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (line : data.ExactLayerLine layer) :
    (data.layerCutMoleculeData h layer).ConnectedToAnotherCrossingLine
        (data.layerCutSoleLayer layer) (data.layerCutLineEquivIdentity layer line) ↔
      data.ConnectedToAnotherCrossingLine layer line.1 := by
  constructor
  · rintro ⟨other, crossing, different, connected⟩
    obtain ⟨original, rfl⟩ := (data.layerCutLineEquivIdentity layer).surjective other
    exact ⟨original.1, (data.layerCutCrossing_naming_iff h layer original).mp crossing,
      fun equal => different (congrArg (data.layerCutLineEquivIdentity layer)
        (Subtype.ext equal)),
      (data.layerCutLinesConnectedVia_iff h layer line original).mp connected⟩
  · rintro ⟨other, crossing, different, connected⟩
    let original : data.ExactLayerLine layer :=
      ⟨other, data.layers.linesCrossingAt_subset_linesOccurringAt layer crossing⟩
    exact ⟨data.layerCutLineEquivIdentity layer original,
      (data.layerCutCrossing_naming_iff h layer original).mpr crossing,
      fun equal => different (congrArg Subtype.val
        ((data.layerCutLineEquivIdentity layer).injective equal)),
      (data.layerCutLinesConnectedVia_iff h layer line original).mpr connected⟩

/-- The complete bottom alternative (1d) is equivalent at the ORIGINAL
bottom, with every original initial link and incident line retained.
No analogous above-layer transfer is asserted. -/
theorem layerCutDefinition320ClauseDAt_bottom_iff (data : MoleculeData)
    (h : data.WellFormed) :
    (data.layerCutMoleculeData h data.layers.bounds.bottom).Definition320ClauseDAt
        (data.layerCutMoleculeData_wellFormed h data.layers.bounds.bottom)
        (data.layerCutSoleLayer data.layers.bounds.bottom) ↔
      data.Definition320ClauseDAt h data.layers.bounds.bottom := by
  let layer := data.layers.bounds.bottom
  have soleBottom : data.layerCutSoleLayer layer =
      (data.layerCutMoleculeData h layer).layers.bounds.bottom := Subtype.ext rfl
  change (data.layerCutMoleculeData h layer).Definition320ClauseDAt
    (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer) ↔
    data.Definition320ClauseDAt h layer
  erw [Definition320ClauseDAt, ite_eq_left soleBottom, Definition320ClauseDAt, ite_eq_left rfl]
  constructor
  · intro clause line crossing
    let original : data.ExactLayerLine layer :=
      ⟨line, data.layers.linesCrossingAt_subset_linesOccurringAt layer crossing⟩
    have targetCrossing := (data.layerCutCrossing_naming_iff h layer original).mpr crossing
    rw [soleBottom] at targetCrossing
    rcases clause _ targetCrossing with another | linked | direct
    · apply Or.inl
      apply (data.layerCutConnectedToAnotherCrossingLine_iff h layer original).mp
      rwa [soleBottom]
    · rcases linked with ⟨other, linked, connected⟩
      obtain ⟨sourceOther, rfl⟩ := (data.layerCutLineEquivIdentity layer).surjective other
      refine Or.inr (Or.inl ⟨sourceOther.1,
        ((data.layerCutMoleculeData_lineHasInitialLink_naming_iff h layer sourceOther).mp linked).2,
        ?_⟩)
      apply (data.layerCutLinesConnectedVia_iff h layer original sourceOther).mp
      rwa [soleBottom]
    · exact Or.inr (Or.inr
        ((data.layerCutMoleculeData_lineHasInitialLink_naming_iff h layer original).mp direct).2)
  · intro clause named crossing
    obtain ⟨original, rfl⟩ := (data.layerCutLineEquivIdentity layer).surjective named
    have sourceCrossing := (data.layerCutCrossing_naming_iff h layer original).mp
      (by rwa [soleBottom])
    rcases clause original.1 sourceCrossing with another | linked | direct
    · apply Or.inl
      rw [← soleBottom]
      exact (data.layerCutConnectedToAnotherCrossingLine_iff h layer original).mpr another
    · rcases linked with ⟨other, linked, connected⟩
      have one : layer.1 = 1 := h.initialLinkWellFormed.ellLo_eq_one linked.choose
      let sourceOther : data.ExactLayerLine layer :=
        ⟨other, data.lineHasInitialLink_occursAt_one h layer one linked⟩
      refine Or.inr (Or.inl ⟨data.layerCutLineEquivIdentity layer sourceOther,
        (data.layerCutMoleculeData_lineHasInitialLink_naming_iff h layer sourceOther).mpr
          ⟨one, linked⟩, ?_⟩)
      rw [← soleBottom]
      exact (data.layerCutLinesConnectedVia_iff h layer original sourceOther).mpr connected
    · have one : layer.1 = 1 := h.initialLinkWellFormed.ellLo_eq_one direct.choose
      exact Or.inr (Or.inr
        ((data.layerCutMoleculeData_lineHasInitialLink_naming_iff h layer original).mpr
          ⟨one, direct⟩))

/-- Off physical layer one, the actual singleton cut has no initial links.
Its (1d) therefore requires another crossing line, not merely a line from
an original predecessor layer. This is an exact criterion, not a claim
that an arbitrary original above-layer clause supplies it. -/
theorem layerCutDefinition320ClauseDAt_of_ne_one_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (notOne : layer.1 ≠ 1) :
    (data.layerCutMoleculeData h layer).Definition320ClauseDAt
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer) ↔
      ∀ line ∈ data.layers.linesCrossingAt layer,
        data.ConnectedToAnotherCrossingLine layer line := by
  have soleBottom : data.layerCutSoleLayer layer =
      (data.layerCutMoleculeData h layer).layers.bounds.bottom := Subtype.ext rfl
  erw [Definition320ClauseDAt, ite_eq_left soleBottom]
  constructor
  · intro clause line crossing
    let original : data.ExactLayerLine layer :=
      ⟨line, data.layers.linesCrossingAt_subset_linesOccurringAt layer crossing⟩
    have targetCrossing := (data.layerCutCrossing_naming_iff h layer original).mpr crossing
    rw [soleBottom] at targetCrossing
    rcases clause _ targetCrossing with another | linked | direct
    · apply (data.layerCutConnectedToAnotherCrossingLine_iff h layer original).mp
      rwa [soleBottom]
    · exact False.elim (data.layerCutMoleculeData_not_lineHasInitialLink_of_ne_one
        h layer notOne linked.choose linked.choose_spec.1)
    · exact False.elim (data.layerCutMoleculeData_not_lineHasInitialLink_of_ne_one
        h layer notOne _ direct)
  · intro clause named crossing
    obtain ⟨original, rfl⟩ := (data.layerCutLineEquivIdentity layer).surjective named
    apply Or.inl
    rw [← soleBottom]
    apply (data.layerCutConnectedToAnotherCrossingLine_iff h layer original).mpr
    apply clause original.1
    apply (data.layerCutCrossing_naming_iff h layer original).mp
    rwa [soleBottom]

end Boltzmann.Molecule.MoleculeData
