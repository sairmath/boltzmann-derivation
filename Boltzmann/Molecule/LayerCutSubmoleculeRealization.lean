module

public import Boltzmann.Molecule.LayerCutMolecule

/-!
# The literal temporal cut is an actual atom-submolecule realization

Package the existing complete atom, port and retained-edge namings of the
actual temporal cut into the original Definition 8.1 realization. Synthetic
empty edges are excluded from the incidence-edge equivalence by their
proved lack of ports. The original induced forms and serial pairings are
the already proved literal layer-cut readers.

No chosen target incidence, missing-carrier bijection, or relative witness
is assumed. This structural constructor has no physical-history premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open Classical
noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (layer : AtomLayer data.layers.bounds)

private def layerCutSubmoleculePortEquiv :
    RetainedSubmoleculePort data (data.layers.atomsAt layer) ≃
      (data.layerCutMoleculeData wellFormed layer).incidence.Port :=
  (Equiv.subtypeEquivRight fun port => data.layers.mem_atomsAt layer
    (data.incidence.portAtom port)).trans (data.layerCutPortEquivIdentity layer)

private def layerCutSubmoleculeEdgeEquiv :
    RetainedSubmoleculeEdge data (data.layers.atomsAt layer) ≃
      AtomIncidentTargetEdge (data.layerCutMoleculeData wellFormed layer) := by
  let assign : RetainedSubmoleculeEdge data (data.layers.atomsAt layer) →
      AtomIncidentTargetEdge (data.layerCutMoleculeData wellFormed layer) :=
    fun edge => ⟨data.layerCutEdgeEquivIdentity layer (.inl edge), by
      obtain ⟨port, atEdge, member⟩ := edge.2
      let retained : data.LayerPort layer :=
        ⟨port, (data.layers.mem_atomsAt layer _).mp member⟩
      refine ⟨data.layerCutPortEquivIdentity layer retained, ?_⟩
      change (data.layerCutRawIncidence wellFormed layer
        (data.layerCutInitialLinkCount layer)).portEdge _ = _
      rw [data.layerCutRawIncidence_portEdge_naming]
      exact congrArg (data.layerCutEdgeEquivIdentity layer)
        ((data.layerPortCutEdge_eq_inl_iff layer retained edge).mpr atEdge)⟩
  apply Equiv.ofBijective assign
  constructor
  · intro first second equal
    exact Sum.inl.inj ((data.layerCutEdgeEquivIdentity layer).injective
      (congrArg Subtype.val equal))
  · rintro ⟨edge, port, atEdge⟩
    obtain ⟨original, rfl⟩ := (data.layerCutPortEquivIdentity layer).surjective port
    let retained : data.LayerIncidentEdge layer :=
      ⟨data.incidence.portEdge original.1,
        ⟨original.1, rfl, (data.layers.mem_atomsAt layer _).mpr original.2⟩⟩
    refine ⟨retained, Subtype.ext ?_⟩
    change (data.layerCutRawIncidence wellFormed layer
      (data.layerCutInitialLinkCount layer)).portEdge _ = _ at atEdge
    rw [data.layerCutRawIncidence_portEdge_naming] at atEdge
    exact atEdge

/-- The actual temporal molecule realizes exactly the original atom
subset at this physical layer. Empty-line completion remains present in
the target, while every atom-incident edge has its exact original identity. -/
def layerCutAtomSubmoleculeRealization :
    AtomSubmoleculeRealization data (data.layerCutMoleculeData wellFormed layer)
      (data.layers.atomsAt layer) where
  ambientWellFormed := wellFormed
  targetWellFormed := data.layerCutMoleculeData_wellFormed wellFormed layer
  atomEquiv := data.layerCutAtomEquivIdentity layer
  edgeEquiv := layerCutSubmoleculeEdgeEquiv data wellFormed layer
  portEquiv := layerCutSubmoleculePortEquiv data wellFormed layer
  lineSource line := ((data.layerCutLineEquivIdentity layer).symm line.1).1
  atomKind_map atom := data.layerCutRawIncidence_atomKind_naming wellFormed layer
    (data.layerCutInitialLinkCount layer) atom
  edgeForm_map edge := by
    change AtomSubmoleculeInducedEdgeForm data (data.layers.atomsAt layer) edge.1
      ((data.layerCutRawIncidence wellFormed layer (data.layerCutInitialLinkCount layer)).edgeForm
        (data.layerCutEdgeEquivIdentity layer (.inl edge)))
    rw [data.layerCutRawIncidence_edgeForm_naming, data.layerCutEdgeForm_inl]
    exact data.layerIncidentEdgeForm_spec layer edge
  portEdge_map port := by
    let retained : data.LayerPort layer :=
      ⟨port.1, (data.layers.mem_atomsAt layer _).mp port.2⟩
    change (data.layerCutRawIncidence wellFormed layer
      (data.layerCutInitialLinkCount layer)).portEdge
      (data.layerCutPortEquivIdentity layer retained) =
        data.layerCutEdgeEquivIdentity layer (.inl port.edge)
    rw [data.layerCutRawIncidence_portEdge_naming]
    rfl
  portAtom_map port := by
    let retained : data.LayerPort layer :=
      ⟨port.1, (data.layers.mem_atomsAt layer _).mp port.2⟩
    change (data.layerCutRawIncidence wellFormed layer
      (data.layerCutInitialLinkCount layer)).portAtom
      (data.layerCutPortEquivIdentity layer retained) =
        data.layerCutAtomEquivIdentity layer port.atom
    rw [data.layerCutRawIncidence_portAtom_naming]
    rfl
  portSide_map port := by
    exact data.layerCutRawIncidence_portSide_naming wellFormed layer
      (data.layerCutInitialLinkCount layer)
      ⟨port.1, (data.layers.mem_atomsAt layer _).mp port.2⟩
  lineOfEdge_map edge := by
    change ((data.layerCutLineEquivIdentity layer).symm
      ((data.layerCutRawIncidence wellFormed layer
        (data.layerCutInitialLinkCount layer)).lineOfEdge
          (data.layerCutEdgeEquivIdentity layer (.inl edge)))).1 = _
    rw [data.layerCutRawIncidence_lineOfEdge_naming, Equiv.symm_apply_apply]
    rfl
  serialAt_map_iff atom lower upper :=
    data.layerCutRawIncidence_serialAt_naming_iff wellFormed layer
      (data.layerCutInitialLinkCount layer) atom lower upper

end
end Boltzmann.Molecule.MoleculeData
