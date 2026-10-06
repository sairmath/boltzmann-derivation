module

public import Boltzmann.Estimates.Prop1213ActualComponentSource

/-!
# Literal physical crossing readers through an actual O-deletion prefix

The same surgery line equivalence preserves physical occurrence and
crossing, including empty lines. Therefore crossing and root counts are
unchanged. These are lifespan statements, not claims that complete
components cannot split or that target Clause (1b) is automatic.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

private theorem step_layer {source middle target : MoleculeData}
    (first : ODeletion source middle) (rest : ODeletionPrefix middle target)
    (layer : AtomLayer source.layers.bounds) :
    AtomLayer.cast rest.bounds_eq (AtomLayer.cast first.bounds_eq layer) =
      AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq layer := by
  apply Subtype.ext
  simp only [AtomLayer.val_cast]

/-- Physical occurrence is read on the actual composite line map, with
all originally empty lines retained. -/
theorem q1213_actual_prefix_line_occurs
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ (layer : AtomLayer source.layers.bounds) (line : source.incidence.Line),
      target.layers.LineOccursAt (trace.lineEquiv line) (AtomLayer.cast trace.bounds_eq layer) ↔
        source.layers.LineOccursAt line layer := by
  induction trace with
  | done _ _ => intro layer line; rfl
  | @step source middle target first rest ih =>
      intro layer line
      change target.layers.LineOccursAt (rest.lineEquiv (first.lineEquiv line))
        (AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq layer) ↔ _
      rw [← step_layer first rest layer, ih]
      simp only [LayerData.LineOccursAt, first.startLayer_map,
        first.finishLayer_map, AtomLayer.val_cast, FinishLayer.contains_cast]

/-- Physical crossing, including the strict finish endpoint, survives
the SAME actual prefix and its SAME particle-line equivalence. -/
theorem q1213_actual_prefix_line_crosses
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ (layer : AtomLayer source.layers.bounds) (line : source.incidence.Line),
      target.layers.LineCrossesAt (trace.lineEquiv line) (AtomLayer.cast trace.bounds_eq layer) ↔
        source.layers.LineCrossesAt line layer := by
  induction trace with
  | done _ _ => intro layer line; rfl
  | @step source middle target first rest ih =>
      intro layer line
      change target.layers.LineCrossesAt (rest.lineEquiv (first.lineEquiv line))
        (AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq layer) ↔ _
      rw [← step_layer first rest layer, ih]
      simp only [LayerData.LineCrossesAt, first.startLayer_map,
        first.finishLayer_map, AtomLayer.val_cast, FinishLayer.strictlyAfter_cast]

/-- The actual line embedding maps the entire original crossing finset
onto the target crossing finset; no atom-bearing restriction is imposed. -/
theorem q1213_actual_prefix_crossing_lines
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (layer : AtomLayer source.layers.bounds) :
    (source.layers.linesCrossingAt layer).map trace.lineEquiv.toEmbedding =
      target.layers.linesCrossingAt (AtomLayer.cast trace.bounds_eq layer) := by
  classical
  ext line
  obtain ⟨original, rfl⟩ := trace.lineEquiv.surjective line
  rw [Finset.mem_map]
  constructor
  · rintro ⟨earlier, crossing, same⟩
    have equal : earlier = original := trace.lineEquiv.injective same
    subst earlier
    exact (target.layers.mem_linesCrossingAt _ _).mpr
      ((q1213_actual_prefix_line_crosses trace layer original).mpr
        ((source.layers.mem_linesCrossingAt _ _).mp crossing))
  · intro crossing
    exact ⟨original, (source.layers.mem_linesCrossingAt _ _).mpr
      ((q1213_actual_prefix_line_crosses trace layer original).mp
        ((target.layers.mem_linesCrossingAt _ _).mp crossing)), rfl⟩

/-- Definition 7.1's physical crossing count is exactly unchanged. -/
theorem q1213_actual_prefix_crossing_count
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (layer : AtomLayer source.layers.bounds) :
    RawIncidence.layerSelectionCrossingCount target.layers (AtomLayer.cast trace.bounds_eq layer) =
      RawIncidence.layerSelectionCrossingCount source.layers layer := by
  unfold RawIncidence.layerSelectionCrossingCount
  rw [← q1213_actual_prefix_crossing_lines trace layer, Finset.card_map]

/-- Original global root count is read as the top physical crossing
count and is preserved through the actual prefix. -/
theorem q1213_actual_prefix_root_count
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    target.layers.rootLines.card = source.layers.rootLines.card := by
  have top : AtomLayer.cast trace.bounds_eq source.layers.bounds.top = target.layers.bounds.top := by
    apply Subtype.ext
    simpa only [AtomLayer.val_cast, LayerBounds.top] using
      congrArg LayerBounds.ellHi trace.bounds_eq
  have count := q1213_actual_prefix_crossing_count trace source.layers.bounds.top
  simpa only [RawIncidence.layerSelectionCrossingCount, top,
    LayerData.linesCrossingAt_top_eq_rootLines] using count

end Boltzmann.HardSphere
