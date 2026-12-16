module

public import Boltzmann.HardSphere.LayerCutCandidateEdgeForms
public import Boltzmann.HardSphere.LayerCutCandidateAtomPortRecovery
public import Boltzmann.HardSphere.LayerCutCandidateLifespan
public import Boltzmann.HardSphere.LayerCutCandidateLabelsBounds
public import Boltzmann.HardSphere.LayerCutCandidateQualification
public import Boltzmann.Molecule.InitialLinkEndpointIsomorphism
public import Boltzmann.Molecule.PhysicalLabelIsomorphism

/-!
# Actual cut reassembly recovers the original complete labeled molecule

The five genuine raw carrier equivalences and every stored incidence field
assemble an actual raw isomorphism. Exact bounds, atom/start/finish layers
and every unordered initial-link bottom-end pair then give the full molecule
data isomorphism. The literal label law holds on ALL original particle
lines, yielding physical-label preservation before the root-only quotient.

The only external input is the original source-exact representative. All
candidate kernels, edge recovery, empty carriers, endpoint pairs and edge
forms are derived. The final class equality is the local inverse obtained
by cutting THIS supplied original representative and reassembling it. It
does not assert arbitrary coarse source-class descent, injectivity of the
whole source summation domain, existence of a qualifying representative,
or the full quotient/sum/integral identity (5.88).

Source: COMPLETE Definition 3.1 and Definition 3.3, pages 25--27;
Definitions 3.18--3.20, pages 31--32; and (5.87)--(5.88), pages 57--58.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

/-- Every raw carrier and all six stored raw fields of the actual cut
candidate recover the original incidence without an isomorphism premise. -/
def layerCutCandidateRawIncidenceIso :
    RawIncidenceIso (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)) M.data.incidence where
  atomEquiv := layerCutCandidateRawAtomEquiv parameters ell M representative
  edgeEquiv := layerCutCandidateRawEdgeEquiv parameters ell M representative
  portEquiv := layerCutCandidateRawPortEquiv parameters ell M representative
  lineEquiv := layerCutCandidateRawLineEquiv parameters ell M representative
  linkEquiv := layerCutCandidateRawLinkEquiv parameters ell M representative
  atomKind_map := layerCutCandidateRawAtomEquiv_kind parameters ell M representative
  edgeForm_map := layerCutCandidateRawEdgeEquiv_form parameters ell M representative
  portEdge_map := layerCutCandidateRawEdgeEquiv_portEdge parameters ell M representative
  portAtom_map := layerCutCandidateRawPortEquiv_atom parameters ell M representative
  portSide_map := layerCutCandidateRawPortEquiv_side parameters ell M representative
  lineOfEdge_map := layerCutCandidateRawEdgeEquiv_owner parameters ell M representative

/-- The complete stored molecule data, including the full finish constructor
and every initial-link BOTTOM-END pair, recover the original data. -/
def layerCutCandidateMoleculeDataIso :
    MoleculeDataIso (equation588CandidateMoleculeData
      (layerCutExactRegularSequence parameters ell M representative)) M.data where
  incidenceIso := layerCutCandidateRawIncidenceIso parameters ell M representative
  bounds_eq := layerCutCandidate_bounds parameters ell M representative
  atomLayer_map := layerCutCandidateRawAtomEquiv_layer parameters ell M representative
  startLayer_map line := (layerCutCandidate_startLayer parameters ell M representative line).symm
  finishLayer_map line := (layerCutCandidate_finishLayer parameters ell M representative line).symm
  linkEnds_map link :=
    (RawIncidenceIso.linkEnds_map_iff_linkLines_map
      (layerCutCandidateRawIncidenceIso parameters ell M representative)
      (equation588CandidateMoleculeData
        (layerCutExactRegularSequence parameters ell M representative)).links M.data.links
      (equation588CandidateMoleculeData_wellFormed
        (layerCutExactRegularSequence parameters ell M representative)).lineEndWellFormed
      M.wellFormed.lineEndWellFormed link).mpr
        (layerCutCandidate_linkLines parameters ell M representative link).symm

/-- The molecule-data isomorphism retains the exact independently proved
five-carrier raw map rather than a replacement chosen by cardinality. -/
@[simp] theorem layerCutCandidateMoleculeDataIso_incidenceIso :
    (layerCutCandidateMoleculeDataIso parameters ell M representative).incidenceIso =
      layerCutCandidateRawIncidenceIso parameters ell M representative := rfl

/-- All particle labels, not only root labels, are preserved by the actual
reassembly map. The inherited-label kernel is the source-derived one. -/
def layerCutCandidatePhysicalLabeledMoleculeIso :
    PhysicalLabeledMoleculeIso
      (equation588CandidateLabeledMolecule
        (layerCutExactRegularSequence parameters ell M representative)
        (layerCutExactRegularSequence_inheritedLabelKernelExact parameters ell M representative)) M where
  dataIso := layerCutCandidateMoleculeDataIso parameters ell M representative
  label_map := layerCutCandidate_label parameters ell M representative

/-- Physical-label recovery retains the complete exact molecule-data map. -/
@[simp] theorem layerCutCandidatePhysicalLabeledMoleculeIso_dataIso :
    (layerCutCandidatePhysicalLabeledMoleculeIso parameters ell M representative).dataIso =
      layerCutCandidateMoleculeDataIso parameters ell M representative := rfl

/-- Forgetting non-root label preservation gives the precise original
Definition-3.3 equivalence, without any quotient-descent premise. -/
def layerCutCandidateLabeledMoleculeIso :
    LabeledMoleculeIso
      (equation588CandidateLabeledMolecule
        (layerCutExactRegularSequence parameters ell M representative)
        (layerCutExactRegularSequence_inheritedLabelKernelExact parameters ell M representative)) M :=
  (layerCutCandidatePhysicalLabeledMoleculeIso parameters ell M representative).toLabeledMoleculeIso

/-- Cutting and reassembling THIS actual original representative gives
its same corrected Definition-3.20 F class by the actual labeled isomorphism. -/
theorem layerCutCandidate_exactClass :
    (Quotient.mk _
      ⟨equation588CandidateLabeledMolecule
        (layerCutExactRegularSequence parameters ell M representative)
        (layerCutExactRegularSequence_inheritedLabelKernelExact parameters ell M representative),
        layerCutCandidate_exactIsFRepresentative parameters ell M representative⟩ :
      ExactDefinition320F (parameters.fParameters ell)) =
        Quotient.mk _ ⟨M, representative⟩ :=
  Quotient.sound ⟨layerCutCandidateLabeledMoleculeIso parameters ell M representative⟩

/-- The existing candidate in the original literal root fiber has exactly
the supplied original representative's class. No summation-domain inverse
or arbitrary representative replacement is asserted. -/
theorem layerCutCandidateSourceExactFRootFiber_class :
    (layerCutCandidateSourceExactFRootFiber parameters ell M representative).1 =
      (Quotient.mk _ ⟨M, representative⟩ : ExactDefinition320F (parameters.fParameters ell)) :=
  layerCutCandidate_exactClass parameters ell M representative

end
end Boltzmann.HardSphere
