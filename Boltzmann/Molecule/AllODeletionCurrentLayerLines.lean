module

public import Boltzmann.Molecule.Definition73AllODeletionLiteralCoordinates

/-!
# Original current-layer particle occurrence through complete O-deletion

Every actual deletion preserves the original line lifespan, including the
root finish sentinel. The SAME composed line map therefore preserves and
reflects occurrence in each original layer. No atom incidence, fullness or
extra lifespan coverage is imposed on the line, so empty lines are kept.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion
noncomputable section

/-- Complete actual O-deletion preserves exactly the original occurring
particle carrier in every physical layer, through its own line map and
literal bounds cast. This includes atom-free and root-sentinel lines. -/
theorem lineOccursAt_lineEquiv_iff
    {source target : MoleculeData} (deletion : AllODeletion source target)
    (layer : AtomLayer source.layers.bounds) (line : source.incidence.Line) :
    target.layers.LineOccursAt (deletion.lineEquiv line) (AtomLayer.cast deletion.bounds_eq layer) ↔
      source.layers.LineOccursAt line layer := by
  induction deletion with
  | done => rfl
  | @step source middle target first rest ih =>
      have layers : AtomLayer.cast (AllODeletion.step first rest).bounds_eq layer =
          AtomLayer.cast rest.bounds_eq (AtomLayer.cast first.bounds_eq layer) := by
        apply Subtype.ext
        simp only [AtomLayer.val_cast]
      change target.layers.LineOccursAt (rest.lineEquiv (first.lineEquiv line)) _ ↔ _
      rw [layers, ih]
      simp only [LayerData.LineOccursAt, first.startLayer_map, first.finishLayer_map,
        AtomLayer.val_cast, FinishLayer.contains_cast]

end
end Boltzmann.Molecule.AllODeletion
