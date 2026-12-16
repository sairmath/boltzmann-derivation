module

public import Boltzmann.Molecule.LayerCutAssociatedState
public import Boltzmann.Molecule.LayerCutRawRelations

/-!
# Original edge time cells on a closed physical layer

For a retained original edge, the actual layer cut and the original
molecule give the same incoming-convention time cell throughout the
closed physical layer interval. Omitted lower/upper incidences impose
no extra restriction there, by parent-layer monotonicity and the original
strict time domain. Grid endpoints are included; event-time inequalities
keep their original strict/non-strict directions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open scoped NNReal
noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (layer : AtomLayer data.layers.bounds)

include wellFormed in
/-- A top-side endpoint of an edge meeting this layer cannot lie above it. -/
theorem layerIncidentEdge_top_layer_le (edge : data.LayerIncidentEdge layer)
    (atom : data.incidence.Atom)
    (incident : data.incidence.EdgeAtAtomOnSide atom .top edge.1) :
    (data.layers.atomLayer atom).1 ≤ layer.1 := by
  obtain ⟨port, atEdge, inLayer⟩ := edge.2
  have portLayer := (data.layers.mem_atomsAt layer _).mp inLayer
  cases side : data.incidence.portSide port with
  | top =>
      have portAt : data.incidence.EdgeAtAtomOnSide
          (data.incidence.portAtom port) .top edge.1 :=
        (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, side, atEdge⟩
      have same := wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide portAt incident
      rw [same] at portLayer
      exact le_of_eq (congrArg Subtype.val portLayer)
  | bottom =>
      have portAt : data.incidence.EdgeAtAtomOnSide
          (data.incidence.portAtom port) .bottom edge.1 :=
        (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, side, atEdge⟩
      have bound := wellFormed.parentLayersMonotone
        ⟨edge.1, wellFormed.linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence
          portAt incident, portAt, incident⟩
      simpa only [portLayer] using bound

include wellFormed in
/-- A bottom-side endpoint of an edge meeting this layer cannot lie below it. -/
theorem layerIncidentEdge_layer_le_bottom (edge : data.LayerIncidentEdge layer)
    (atom : data.incidence.Atom)
    (incident : data.incidence.EdgeAtAtomOnSide atom .bottom edge.1) :
    layer.1 ≤ (data.layers.atomLayer atom).1 := by
  obtain ⟨port, atEdge, inLayer⟩ := edge.2
  have portLayer := (data.layers.mem_atomsAt layer _).mp inLayer
  cases side : data.incidence.portSide port with
  | bottom =>
      have portAt : data.incidence.EdgeAtAtomOnSide
          (data.incidence.portAtom port) .bottom edge.1 :=
        (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, side, atEdge⟩
      have same := wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide portAt incident
      rw [same] at portLayer
      exact le_of_eq (congrArg Subtype.val portLayer.symm)
  | top =>
      have portAt : data.incidence.EdgeAtAtomOnSide
          (data.incidence.portAtom port) .top edge.1 :=
        (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, side, atEdge⟩
      have bound := wellFormed.parentLayersMonotone
        ⟨edge.1, wellFormed.linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence
          incident portAt, incident, portAt⟩
      simpa only [portLayer] using bound

/-- Every retained original edge keeps exactly its original time cell
on the closed physical layer, including both grid endpoints. -/
theorem layerCutAssociatedState_retained_timeCell_iff
    {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (emptyPhases : data.incidence.Line → PhasePoint d)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (edge : data.LayerIncidentEdge layer) (query : ℝ≥0)
    (lower : ((layer.1 : ℝ) - 1) * (tau.1 : ℝ) ≤ (query : ℝ))
    (upper : (query : ℝ) ≤ (layer.1 : ℝ) * (tau.1 : ℝ)) :
    query ∈ definition73EdgeTimeCell
        (data.layerCutAssociatedState wellFormed layer state emptyPhases).2
        (data.layerCutEdgeEquivIdentity layer (.inl edge)) ↔
      query ∈ definition73EdgeTimeCell state.2 edge.1 := by
  constructor
  · intro cell
    constructor
    · intro atom incident
      by_cases current : data.layers.atomLayer atom = layer
      · let retained : {a : data.incidence.Atom // a ∈ data.layers.atomsAt layer} :=
          ⟨atom, (data.layers.mem_atomsAt layer atom).mpr current⟩
        have localIncident := (data.layerCutRawIncidence_edgeAtAtomOnSide_naming_iff
          wellFormed layer (data.layerCutInitialLinkCount layer) retained .top edge).mpr incident
        have localBound := cell.1 (data.layerCutAtomEquivIdentity layer retained) localIncident
        simpa only [layerCutAssociatedState, Equiv.symm_apply_apply] using localBound
      · have weak := data.layerIncidentEdge_top_layer_le wellFormed layer edge atom incident
        have different : (data.layers.atomLayer atom).1 ≠ layer.1 :=
          fun equal => current (Subtype.ext equal)
        have earlier : (data.layers.atomLayer atom).1 + 1 ≤ layer.1 := by omega
        have realEarlier : ((data.layers.atomLayer atom).1 : ℝ) ≤ (layer.1 : ℝ) - 1 := by
          have cast : ((data.layers.atomLayer atom).1 : ℝ) + 1 ≤ (layer.1 : ℝ) := by
            exact_mod_cast earlier
          linarith
        exact (domain.1 atom).2.trans_le
          ((mul_le_mul_of_nonneg_right realEarlier (NNReal.coe_nonneg _)).trans lower)
    · intro atom incident
      by_cases current : data.layers.atomLayer atom = layer
      · let retained : {a : data.incidence.Atom // a ∈ data.layers.atomsAt layer} :=
          ⟨atom, (data.layers.mem_atomsAt layer atom).mpr current⟩
        have localIncident := (data.layerCutRawIncidence_edgeAtAtomOnSide_naming_iff
          wellFormed layer (data.layerCutInitialLinkCount layer) retained .bottom edge).mpr incident
        have localBound := cell.2 (data.layerCutAtomEquivIdentity layer retained) localIncident
        simpa only [layerCutAssociatedState, Equiv.symm_apply_apply] using localBound
      · have weak := data.layerIncidentEdge_layer_le_bottom wellFormed layer edge atom incident
        have different : layer.1 ≠ (data.layers.atomLayer atom).1 :=
          fun equal => current (Subtype.ext equal.symm)
        have later : layer.1 + 1 ≤ (data.layers.atomLayer atom).1 := by omega
        have realLater : (layer.1 : ℝ) ≤ ((data.layers.atomLayer atom).1 : ℝ) - 1 := by
          have cast : (layer.1 : ℝ) + 1 ≤ ((data.layers.atomLayer atom).1 : ℝ) := by
            exact_mod_cast later
          linarith
        exact (upper.trans (mul_le_mul_of_nonneg_right realLater (NNReal.coe_nonneg _))).trans
          (domain.1 atom).1.le
  · intro cell
    constructor
    · intro atom incident
      obtain ⟨original, rfl⟩ := (data.layerCutAtomEquivIdentity layer).surjective atom
      have originalIncident := (data.layerCutRawIncidence_edgeAtAtomOnSide_naming_iff
        wellFormed layer (data.layerCutInitialLinkCount layer) original .top edge).mp incident
      simpa only [layerCutAssociatedState, Equiv.symm_apply_apply] using cell.1 original.1 originalIncident
    · intro atom incident
      obtain ⟨original, rfl⟩ := (data.layerCutAtomEquivIdentity layer).surjective atom
      have originalIncident := (data.layerCutRawIncidence_edgeAtAtomOnSide_naming_iff
        wellFormed layer (data.layerCutInitialLinkCount layer) original .bottom edge).mp incident
      simpa only [layerCutAssociatedState, Equiv.symm_apply_apply] using cell.2 original.1 originalIncident

end
end Boltzmann.Molecule.MoleculeData
