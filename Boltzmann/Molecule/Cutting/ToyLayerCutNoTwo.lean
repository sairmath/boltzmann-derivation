module

public import Boltzmann.Molecule.Cutting.ToyLayerCutStructure
public import Boltzmann.Molecule.LayerCutOvAdjacency
public import Boltzmann.Molecule.Cutting.ToyUp

/-!
# Explicit NoTwo transport through the native layer cut

A segment touching an actual cut atom comes from an original retained edge.
The actual port and atom naming maps decode every endpoint separately.
The source NoTwo premise then identifies the original edges and their cut
names. Synthetic empty edges never acquire an atom endpoint. This transports
an existing hypothesis and does not prove general Proposition 10.4.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

private theorem retained_of_segment_atom (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (layer : AtomLayer data.layers.bounds)
    {edge : (data.layerCutMoleculeData hdata layer).incidence.Edge}
    {atom : (data.layerCutMoleculeData hdata layer).incidence.Atom}
    (hmem : atom ∈ (data.layerCutMoleculeData hdata layer).incidence.segmentAtoms edge) :
    ∃ retained : data.LayerIncidentEdge layer,
      data.layerCutEdgeEquivIdentity layer (Sum.inl retained) = edge := by
  let F := (data.layerCutMoleculeData hdata layer).incidence
  obtain ⟨port, hpa, hpe⟩ := (F.mem_segmentAtoms edge atom).mp hmem
  have hport : F.portEdge port = edge :=
    ((F.toy_sameMaximalOvSegment_iff (data.toy_layerCut_isCMolecule hdata hC layer)).mp hpe).symm
  exact data.layerCutRawIncidence_exists_retained_of_edgeAtAtomOnSide hdata layer
    (data.layerCutInitialLinkCount layer) atom (F.portSide port) edge
      ((F.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, hpa, rfl, hport⟩)

private theorem segment_atom_decode (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer)
    (atom : (data.layerCutMoleculeData hdata layer).incidence.Atom)
    (hmem : atom ∈ (data.layerCutMoleculeData hdata layer).incidence.segmentAtoms
      (data.layerCutEdgeEquivIdentity layer (Sum.inl edge))) :
    ((data.layerCutAtomEquivIdentity layer).symm atom).val ∈
      data.incidence.segmentAtoms edge.val := by
  let F := (data.layerCutMoleculeData hdata layer).incidence
  obtain ⟨port, hpa, hpe⟩ := (F.mem_segmentAtoms _ atom).mp hmem
  have hport : F.portEdge port = data.layerCutEdgeEquivIdentity layer (Sum.inl edge) :=
    ((F.toy_sameMaximalOvSegment_iff (data.toy_layerCut_isCMolecule hdata hC layer)).mp hpe).symm
  obtain ⟨originalPort, rfl⟩ := (data.layerCutPortEquivIdentity layer).surjective port
  change (data.layerCutRawIncidence hdata layer (data.layerCutInitialLinkCount layer)).portAtom
    (data.layerCutPortEquivIdentity layer originalPort) = atom at hpa
  rw [data.layerCutRawIncidence_portAtom_naming] at hpa
  have hatom : data.incidence.portAtom originalPort.val =
      ((data.layerCutAtomEquivIdentity layer).symm atom).val := by
    have h := congrArg (fun a => ((data.layerCutAtomEquivIdentity layer).symm a).val) hpa
    simpa only [Equiv.symm_apply_apply, layerPortAtom] using h
  change (data.layerCutRawIncidence hdata layer (data.layerCutInitialLinkCount layer)).portEdge
    (data.layerCutPortEquivIdentity layer originalPort) = _ at hport
  rw [data.layerCutRawIncidence_portEdge_naming] at hport
  have hedge := (data.layerCutEdgeEquivIdentity layer).injective hport
  change Sum.inl (⟨data.incidence.portEdge originalPort.val, _⟩ : data.LayerIncidentEdge layer) =
    Sum.inl edge at hedge
  have hedgeval : data.incidence.portEdge originalPort.val = edge.val :=
    congrArg Subtype.val (Sum.inl.inj hedge)
  exact (data.incidence.mem_segmentAtoms _ _).mpr
    ⟨originalPort.val, hatom, (data.incidence.toy_sameMaximalOvSegment_iff hC).mpr hedgeval.symm⟩

/-- The native layer cut preserves the explicitly supplied NoTwo property
for C-incidence. All endpoint witnesses decode through the existing names;
no forest, cardinality identification or stronger source assertion is used. -/
theorem toy_layerCut_noTwoOvSegments (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (h104 : data.incidence.NoTwoOvSegments) (layer : AtomLayer data.layers.bounds) :
    (data.layerCutMoleculeData hdata layer).incidence.NoTwoOvSegments := by
  intro a b hab e f hae hbe haf hbf
  obtain ⟨e', rfl⟩ := retained_of_segment_atom data hdata hC layer hae
  obtain ⟨f', rfl⟩ := retained_of_segment_atom data hdata hC layer haf
  have habOriginal : ((data.layerCutAtomEquivIdentity layer).symm a).val ≠
      ((data.layerCutAtomEquivIdentity layer).symm b).val := by
    intro h
    exact hab ((data.layerCutAtomEquivIdentity layer).symm.injective (Subtype.ext h))
  have hs := h104 _ _ habOriginal e'.val f'.val
    (segment_atom_decode data hdata hC layer e' a hae)
    (segment_atom_decode data hdata hC layer e' b hbe)
    (segment_atom_decode data hdata hC layer f' a haf)
    (segment_atom_decode data hdata hC layer f' b hbf)
  have hef : e' = f' := Subtype.ext ((data.incidence.toy_sameMaximalOvSegment_iff hC).mp hs)
  subst f'
  exact ((data.layerCutMoleculeData hdata layer).incidence.toy_sameMaximalOvSegment_iff
    (data.toy_layerCut_isCMolecule hdata hC layer)).mpr rfl

end Boltzmann.Molecule.MoleculeData
