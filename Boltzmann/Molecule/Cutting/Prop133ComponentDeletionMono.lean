module

public import Boltzmann.Molecule.Cutting.Prop133ActualComponentGeometry

/-!
# Deleting an actual component preserves the other components' MONO

Every currently intact segment meeting the deleted original actual
component stays entirely in that component. Thus no port of an outside
atom changes when deleting it, even after earlier cuts elsewhere.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Removing a whole actual component creates no new broken segment at
an outside port, even in a later subset of the displayed source state. -/
theorem p133_actual_component_delete_portForm
    (path : M.LinePathWellFormed) {S V : Finset M.Atom} (subset : V ⊆ S)
    {a : M.Atom} {p : M.Port}
    (outside : M.portAtom p ∉ M.proposition1218StageTwoLowerComponent S S a) :
    M.portForm (V \ M.proposition1218StageTwoLowerComponent S S a) p = M.portForm V p := by
  classical
  have same : M.SegmentIntact (V \ M.proposition1218StageTwoLowerComponent S S a) (M.portEdge p) ↔
      M.SegmentIntact V (M.portEdge p) := by
    constructor
    · exact fun intact => intact.mono Finset.sdiff_subset
    · intro intact b onSegment
      refine Finset.mem_sdiff.mpr ⟨intact onSegment, ?_⟩
      intro inComponent
      have contained := (p133_actual_component_segmentIntact path inComponent onSegment).mpr
        (intact.mono subset)
      exact outside (contained (M.portAtom_mem_segmentAtoms p))
  unfold portForm
  rw [same]

/-- The original lower no-C-bottom condition survives removing any
whole actual source component from a later displayed state. -/
theorem p133_actual_component_delete_noBottom
    (path : M.LinePathWellFormed) {S V : Finset M.Atom} (subset : V ⊆ S)
    (noBottom : M.NoCBottomFixedEndIn V V) (a : M.Atom) :
    M.NoCBottomFixedEndIn (V \ M.proposition1218StageTwoLowerComponent S S a)
      (V \ M.proposition1218StageTwoLowerComponent S S a) := by
  intro p member kind side fixed
  obtain ⟨alive, outside⟩ := Finset.mem_sdiff.mp member
  rw [p133_actual_component_delete_portForm path subset outside] at fixed
  exact noBottom p alive kind side fixed

end Boltzmann.Molecule.RawIncidence
