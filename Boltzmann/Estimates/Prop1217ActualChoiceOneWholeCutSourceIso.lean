module

public import Boltzmann.Estimates.Prop1217ActualChoiceOneWholeSelectionSource
public import Boltzmann.Molecule.ActualAllSelectedState
public import Boltzmann.Molecule.ActualNativeKeptFreeReadback
public import Boltzmann.Molecule.ActualDeletedFreeCutEdges
public import Boltzmann.Molecule.OriginalLineSerialComponents

/-!
# The actual universal cut is the original CURRENT source

Universal selection has no mixed original ov class. Its actual edge carrier
therefore consists of the literal untouched original edges. The complete
original line-path certificate identifies the actual serial-component lines,
including every singleton empty line. Inherited endpoint layers and every
original initial link then give an exact bundled-data isomorphism.

The total free restriction has the SAME original atom, port and all-edge
decoders as `ActualAllSelectedState`. Consequently its genuine free reader
is pointwise the inverse isomorphism on complete phase/clock tuples, even
off the contact support. Canonical source transport and the exact E-star
factor follow without a source-law premise. This is the universal-selection
base chart; it does not assert compatibility for an arbitrary partial cut.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutArity
open RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutInheritedEnds
open RawIncidence.OvSegment.GeneralCutLayers
open RawIncidence.OvSegment.GeneralCutStarData
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualDeletedFullSelection ActualAllSelectedState
open ActualDeletedFreeCutEdges ActualNativeKeptFreeReadback ActualNativeFreeSpine

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem no_affected_univ {M : RawIncidence}
    (path : M.LinePathWellFormed) (edgeClass : M.MaximalOvSegment) :
    ¬ OriginalClassAffected path Finset.univ edgeClass := by
  rintro ⟨_, atom, _, outside⟩
  exact outside (Finset.mem_univ atom)

-- The explicit carrier chart is the same untouched-carrier construction
-- used privately by ActualDeletedFullSelection. It is needed here at the
-- WHOLE cut, before its actual component restriction.
private def wholeCarrierEquiv (data : MoleculeData) (wf : data.WellFormed) :
    GeneralCutEdgeCarrier wf.linePathWellFormed wf.parentAcyclic Finset.univ ≃
      data.incidence.Edge where
  toFun
    | Sum.inl edge => edge.val
    | Sum.inr block => False.elim
        (no_affected_univ wf.linePathWellFormed block.1.val block.1.property)
  invFun edge := Sum.inl ⟨edge, fun affected =>
    no_affected_univ wf.linePathWellFormed _ affected.2⟩
  left_inv := by
    rintro (edge | block)
    · rfl
    · exact False.elim
        (no_affected_univ wf.linePathWellFormed block.1.val block.1.property)
  right_inv _ := rfl

private def wholeEdgeEquiv (data : MoleculeData) (wf : data.WellFormed) :
    (generalCutData data wf Finset.univ).incidence.Edge ≃ data.incidence.Edge :=
  (generalCutEdgeEquiv wf.linePathWellFormed wf.parentAcyclic Finset.univ).trans
    (wholeCarrierEquiv data wf)

private def originalRawIso (data : MoleculeData) (wf : data.WellFormed) :
    RawIncidenceIso data.incidence
      (generalCutRaw wf.linePathWellFormed wf.parentAcyclic Finset.univ) where
  atomEquiv := Equiv.refl _
  edgeEquiv := (wholeEdgeEquiv data wf).symm
  portEquiv := Equiv.refl _
  lineEquiv := Equiv.refl _
  linkEquiv := Equiv.refl _
  atomKind_map _ := rfl
  edgeForm_map edge :=
    generalCutRaw_untouched_edgeForm wf.linePathWellFormed wf.parentAcyclic
      Finset.univ ⟨edge, fun affected =>
        no_affected_univ wf.linePathWellFormed _ affected.2⟩
  portEdge_map port :=
    generalCutRaw_portEdge_untouched wf.linePathWellFormed wf.parentAcyclic
      Finset.univ port (fun affected =>
        no_affected_univ wf.linePathWellFormed _ affected.2)
  portAtom_map _ := rfl
  portSide_map _ := rfl
  lineOfEdge_map edge :=
    generalCutRaw_lineOfEdge_named wf.linePathWellFormed wf.parentAcyclic
      Finset.univ (Sum.inl ⟨edge, fun affected =>
        no_affected_univ wf.linePathWellFormed _ affected.2⟩)

private def originalRelineIso (M : RawIncidence) (path : M.LinePathWellFormed) :
    RawIncidenceIso M M.toyCutReline where
  atomEquiv := Equiv.refl _
  edgeEquiv := Equiv.refl _
  portEquiv := Equiv.refl _
  lineEquiv := (M.originalLineSerialComponentEquiv path).symm.trans
    M.toyCutLineEquivIdentity
  linkEquiv := Equiv.refl _
  atomKind_map _ := rfl
  edgeForm_map _ := rfl
  portEdge_map _ := rfl
  portAtom_map _ := rfl
  portSide_map _ := rfl
  lineOfEdge_map edge := by
    change M.toyCutLineEquivIdentity (M.toyCutLineOwner edge) =
      M.toyCutLineEquivIdentity
        ((M.originalLineSerialComponentEquiv path).symm (M.lineOfEdge edge))
    apply congrArg M.toyCutLineEquivIdentity
    apply (M.originalLineSerialComponentEquiv path).injective
    rw [Equiv.apply_symm_apply]
    exact M.originalLineSerialComponentEquiv_owner path edge

private def originalWholeRawIso (data : MoleculeData) (wf : data.WellFormed) :
    RawIncidenceIso data.incidence
      (generalCutData data wf Finset.univ).incidence :=
  (originalRawIso data wf).trans
    (originalRelineIso _ ((originalRawIso data wf).linePathWellFormed
      wf.linePathWellFormed))

private theorem originalWhole_bottom (data : MoleculeData) (wf : data.WellFormed)
    (edge : data.incidence.BottomEnd) :
    (originalWholeRawIso data wf).bottomEndEquiv edge =
      generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic Finset.univ edge :=
  Subtype.ext rfl

private theorem originalWhole_top (data : MoleculeData) (wf : data.WellFormed)
    (edge : data.incidence.TopEnd) :
    (originalWholeRawIso data wf).topEndEquiv edge =
      generalCutTopEndEmbedding wf.linePathWellFormed wf.parentAcyclic Finset.univ edge :=
  Subtype.ext rfl

private def originalWholeDataIso (data : MoleculeData) (wf : data.WellFormed) :
    MoleculeDataIso data (generalCutData data wf Finset.univ) where
  incidenceIso := originalWholeRawIso data wf
  bounds_eq := rfl
  atomLayer_map _ := rfl
  startLayer_map line := by
    let original := wf.linePathWellFormed.lineEnds.bottomEndOf line
    have retained := generalCutLayers_start_retained wf.linePathWellFormed
      wf.parentAcyclic Finset.univ data.layers original
    have owner : (generalCutData data wf Finset.univ).incidence.lineOfEdge
        (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic
          Finset.univ original).val = (originalWholeRawIso data wf).lineEquiv line := by
      rw [← originalWhole_bottom data wf]
      rw [RawIncidenceIso.coe_bottomEndEquiv,
        (originalWholeRawIso data wf).lineOfEdge_map]
      exact congrArg (originalWholeRawIso data wf).lineEquiv
        (wf.linePathWellFormed.lineEnds.lineOfEdge_bottomEndOf line)
    have exactLayer :
        ((generalCutData data wf Finset.univ).layers.startLayer
          ((generalCutData data wf Finset.univ).incidence.lineOfEdge
            (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic
              Finset.univ original).val)).val =
          (data.layers.startLayer (data.incidence.lineOfEdge original.val)).val :=
      congrArg (fun value : AtomLayer data.layers.bounds => value.val) retained
    have layerOwner := congrArg
      (fun cutLine : (generalCutData data wf Finset.univ).incidence.Line =>
        ((generalCutData data wf Finset.univ).layers.startLayer cutLine).val) owner
    simpa only [original, wf.linePathWellFormed.lineEnds.lineOfEdge_bottomEndOf] using
      layerOwner.symm.trans exactLayer
  finishLayer_map line := by
    let original := wf.linePathWellFormed.lineEnds.topEndOf line
    have retained := generalCutLayers_finish_retained wf.linePathWellFormed
      wf.parentAcyclic Finset.univ data.layers original
    have owner : (generalCutData data wf Finset.univ).incidence.lineOfEdge
        (generalCutTopEndEmbedding wf.linePathWellFormed wf.parentAcyclic
          Finset.univ original).val = (originalWholeRawIso data wf).lineEquiv line := by
      rw [← originalWhole_top data wf]
      rw [RawIncidenceIso.coe_topEndEquiv,
        (originalWholeRawIso data wf).lineOfEdge_map]
      exact congrArg (originalWholeRawIso data wf).lineEquiv
        (wf.linePathWellFormed.lineEnds.lineOfEdge_topEndOf line)
    have exactLayer :
        FinishLayer.exactCode
          ((generalCutData data wf Finset.univ).layers.finishLayer
            ((generalCutData data wf Finset.univ).incidence.lineOfEdge
              (generalCutTopEndEmbedding wf.linePathWellFormed wf.parentAcyclic
                Finset.univ original).val)) =
          FinishLayer.exactCode
            (data.layers.finishLayer (data.incidence.lineOfEdge original.val)) :=
      congrArg (fun value : FinishLayer data.layers.bounds => FinishLayer.exactCode value)
        retained
    have layerOwner := congrArg
      (fun cutLine : (generalCutData data wf Finset.univ).incidence.Line =>
        FinishLayer.exactCode
          ((generalCutData data wf Finset.univ).layers.finishLayer cutLine)) owner
    simpa only [original, wf.linePathWellFormed.lineEnds.lineOfEdge_topEndOf] using
      layerOwner.symm.trans exactLayer
  linkEnds_map link := by
    change (generalCutLinks data wf Finset.univ).linkEnds link =
      Sym2.map (originalWholeRawIso data wf).bottomEndEquiv (data.links.linkEnds link)
    rw [generalCutLinks_linkEnds]
    have same : (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic
        Finset.univ : data.incidence.BottomEnd →
          (generalCutData data wf Finset.univ).incidence.BottomEnd) =
        (originalWholeRawIso data wf).bottomEndEquiv := by
      funext edge
      exact (originalWhole_bottom data wf edge).symm
    rw [same]
    rfl

/-- The actual WHOLE universal cut, with its serial-component particle
lines, inherited layers and all internal links, is the original CURRENT
data. Only the genuine original well-formedness certificate is required. -/
def q1217ActualWholeCutOriginalIso (data : MoleculeData) (wf : data.WellFormed) :
    MoleculeDataIso (generalCutData data wf Finset.univ) data :=
  (originalWholeDataIso data wf).symm

/-- Universal cutting leaves every original atom identity literal. -/
theorem q1217_actual_whole_cut_original_iso_atom
    (data : MoleculeData) (wf : data.WellFormed) (atom : data.incidence.Atom) :
    (q1217ActualWholeCutOriginalIso data wf).incidenceIso.atomEquiv atom = atom := rfl

/-- Universal cutting leaves every original port identity literal. -/
theorem q1217_actual_whole_cut_original_iso_port
    (data : MoleculeData) (wf : data.WellFormed) (port : data.incidence.Port) :
    (q1217ActualWholeCutOriginalIso data wf).incidenceIso.portEquiv port = port := rfl

/-- Every original edge, irrespective of its form, decodes from its
actual untouched named copy. The untouched proof is irrelevant. -/
theorem q1217_actual_whole_cut_original_iso_edge
    (data : MoleculeData) (wf : data.WellFormed) (edge : data.incidence.Edge)
    (untouched : ¬ OriginalEdgeAffected wf.linePathWellFormed Finset.univ edge) :
    (q1217ActualWholeCutOriginalIso data wf).incidenceIso.edgeEquiv
      (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic Finset.univ
        (Sum.inl ⟨edge, untouched⟩)) = edge := by
  change wholeCarrierEquiv data wf
    ((generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic Finset.univ).symm
      (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic Finset.univ
        (Sum.inl ⟨edge, untouched⟩))) = edge
  rw [Equiv.symm_apply_apply]
  rfl

private theorem all_output_components (data : MoleculeData) (wf : data.WellFormed) :
    generalCutOutputComponents data wf Finset.univ true = Finset.univ := by
  ext component
  obtain ⟨edge, same⟩ := Quotient.exists_rep component
  change (generalCutData data wf Finset.univ).incidence.moleculeComponentOfEdge edge = component at same
  rw [← same, generalCutOutput_component_mem_iff]
  have free : GeneralCutEdgeFree data wf Finset.univ edge := by
    intro port _incident
    exact Finset.mem_univ _
  simp only [free, decide_true, Finset.mem_univ]

-- This is 146's necessary identity realization on the ACTUAL component
-- parameter. Keeping that parameter avoids a dependent rewrite cast in
-- the literal edge/atom/port decoders used below.
private def totalComponentsIdentityRealization
    (source : MoleculeData) (hsource : source.WellFormed)
    (components : Finset source.incidence.MoleculeComponent)
    (all : components = Finset.univ) :
    ComponentRestrictionRealization source source components := by
  refine
    { sourceWellFormed := hsource
      targetWellFormed := hsource
      atomEquiv := Equiv.subtypeUnivEquiv ?_
      edgeEquiv := Equiv.subtypeUnivEquiv ?_
      portEquiv := Equiv.subtypeUnivEquiv ?_
      lineEquiv := Equiv.subtypeUnivEquiv ?_
      linkEquiv := Equiv.subtypeUnivEquiv ?_
      atomKind_map := fun _ => rfl
      edgeForm_map := fun _ => rfl
      portEdge_map := fun _ => rfl
      portAtom_map := fun _ => rfl
      portSide_map := fun _ => rfl
      lineOfEdge_map := fun _ => rfl
      bounds_eq := rfl
      atomLayer_map := fun _ => rfl
      startLayer_map := fun _ => rfl
      finishLayer_map := fun _ => rfl
      bottomEndEquiv := Equiv.subtypeUnivEquiv ?_
      bottomEndEquiv_edge := fun _ => rfl
      topEndEquiv := Equiv.subtypeUnivEquiv ?_
      topEndEquiv_edge := fun _ => rfl
      bottomEndOf_map := fun _ => rfl
      topEndOf_map := fun _ => rfl
      linkEnds_map := fun link => ComponentRestrictionLink.linkEnds_map_val link |>.symm }
  · intro atom
    rw [all, source.mem_atomsInMoleculeComponents_iff]
    let pair := source.incidence.bottomPortPair hsource.atomsHaveTwoBottomPorts atom
    exact ⟨source.incidence.portEdge pair.first, .bottom, Finset.mem_univ _,
      RawIncidence.edgeAtAtomOnBottom_portEdge pair.first_mem⟩
  · intro edge
    simp [all, MoleculeData.EdgeInMoleculeComponents]
  · intro port
    simp [all, MoleculeData.PortInMoleculeComponents, MoleculeData.EdgeInMoleculeComponents]
  · intro line
    simp [all, MoleculeData.LineInMoleculeComponents]
  · intro link
    simp [all, MoleculeData.InitialLinkInternalToMoleculeComponents,
      MoleculeData.EdgeInMoleculeComponents]
  · intro endEdge
    simp [all, MoleculeData.EdgeInMoleculeComponents]
  · intro endEdge
    simp [all, MoleculeData.EdgeInMoleculeComponents]

private def literalTotalOutputIso (data : MoleculeData) (wf : data.WellFormed) :
    MoleculeDataIso (generalCutOutputData data wf Finset.univ true)
      (generalCutData data wf Finset.univ) :=
  (generalCutOutputRealization data wf Finset.univ true).dataIsoOfCommonSource
    (totalComponentsIdentityRealization (generalCutData data wf Finset.univ)
      (generalCutData_wellFormed data wf Finset.univ) _ (all_output_components data wf))

/-- The complete actual free output of universal selection is isomorphic
to the original CURRENT data through its SAME literal restriction carriers.
Every empty component, signed clock and initial link is retained. -/
def q1217ActualWholeSelectionOriginalIso (data : MoleculeData) (wf : data.WellFormed) :
    MoleculeDataIso (generalCutOutputData data wf Finset.univ true) data :=
  (literalTotalOutputIso data wf).trans (q1217ActualWholeCutOriginalIso data wf)

/-- The composite atom map is the actual original-atom decoder. -/
theorem q1217_actual_whole_selection_original_iso_atom
    (data : MoleculeData) (wf : data.WellFormed)
    (atom : (generalCutOutputData data wf Finset.univ true).incidence.Atom) :
    (q1217ActualWholeSelectionOriginalIso data wf).incidenceIso.atomEquiv atom =
      (generalCutOutputAtomEquiv data wf Finset.univ true atom).val := rfl

/-- The composite port map is the actual original-port decoder. -/
theorem q1217_actual_whole_selection_original_iso_port
    (data : MoleculeData) (wf : data.WellFormed)
    (port : (generalCutOutputData data wf Finset.univ true).incidence.Port) :
    (q1217ActualWholeSelectionOriginalIso data wf).incidenceIso.portEquiv port =
      (generalCutOutputPortEquiv data wf Finset.univ true port).val := rfl

/-- The composite ALL-edge map is the existing untouched original decoder,
including inherited fixed parameters and all original empty coordinates. -/
theorem q1217_actual_whole_selection_original_iso_edge
    (data : MoleculeData) (wf : data.WellFormed)
    (edge : (generalCutOutputData data wf Finset.univ true).incidence.Edge) :
    (q1217ActualWholeSelectionOriginalIso data wf).incidenceIso.edgeEquiv edge =
      allSelectedFreeEdgeEquiv data wf edge := rfl

/-- The isomorphism transports exactly the previously established complete
phase/time chart, rather than only port observations on the contact support. -/
theorem q1217_actual_whole_selection_original_iso_state
    (data : MoleculeData) (wf : data.WellFormed) (d : ℕ) :
    (q1217ActualWholeSelectionOriginalIso data wf).incidenceIso.definition73RealStateMeasurableEquiv d =
      allSelectedFreeStateEquiv data wf d := by
  apply MeasurableEquiv.ext
  funext state
  apply Prod.ext
  · funext edge
    obtain ⟨original, rfl⟩ :=
      (q1217ActualWholeSelectionOriginalIso data wf).incidenceIso.edgeEquiv.surjective edge
    rw [RawIncidenceIso.definition73RealStateMeasurableEquiv_phase,
      q1217_actual_whole_selection_original_iso_edge]
    exact (allSelectedFreeStateEquiv_phase data wf state original).symm
  · funext atom
    obtain ⟨original, rfl⟩ :=
      (q1217ActualWholeSelectionOriginalIso data wf).incidenceIso.atomEquiv.surjective atom
    rw [RawIncidenceIso.definition73RealStateMeasurableEquiv_time,
      q1217_actual_whole_selection_original_iso_atom]
    exact (allSelectedFreeStateEquiv_time data wf state original).symm

/-- Pointwise equality of the genuine universal free reader with the
inverse ALL-edge/clock chart. No regularity, contact or AE premise is used. -/
theorem q1217_actual_whole_selection_original_iso_free_reader
    (data : MoleculeData) (wf : data.WellFormed) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    freeReader data wf Finset.univ d state =
      ((q1217ActualWholeSelectionOriginalIso data wf).incidenceIso.definition73RealStateMeasurableEquiv d).symm state := by
  rw [q1217_actual_whole_selection_original_iso_state]
  exact (allSelectedFreeStateEquiv_symm data wf state).symm

-- The complete empty decoder is private in ActualComplementPartnerReadback.
-- The following short carrier calculation supplies precisely that missing
-- public identification for the actual universal isomorphism.
private theorem allSelected_empty_decode (data : MoleculeData) (wf : data.WellFormed)
    (edge : (generalCutOutputData data wf Finset.univ true).incidence.Edge)
    (empty : (generalCutOutputData data wf Finset.univ true).incidence.edgeForm edge =
      .emptyEnd) :
    (freeCutEmptyOriginalEquiv data wf Finset.univ ⟨edge, empty⟩).val =
      allSelectedFreeEdgeEquiv data wf edge := by
  obtain ⟨original, rfl⟩ := (allSelectedFreeEdgeEquiv data wf).symm.surjective edge
  rw [Equiv.apply_symm_apply]
  let untouched : UntouchedOriginalEdge wf.linePathWellFormed Finset.univ :=
    ⟨original, fun affected => no_affected_univ wf.linePathWellFormed _ affected.2⟩
  have originalEmpty : data.incidence.edgeForm original = .emptyEnd := by
    have form := allSelectedFreeEdgeEquiv_form data wf
      ((allSelectedFreeEdgeEquiv data wf).symm original)
    rw [Equiv.apply_symm_apply] at form
    exact form.trans empty
  have nonfixed : data.incidence.edgeForm untouched.val ≠ .nonemptyEnd .fixed := by
    change data.incidence.edgeForm original ≠ .nonemptyEnd .fixed
    rw [originalEmpty]
    intro equal
    cases equal
  let star : Definition73StarEdge
      (generalCutOutputData data wf Finset.univ true).incidence :=
    ⟨(allSelectedFreeEdgeEquiv data wf).symm original,
      (RawIncidence.mem_starEdges _ _).mpr (Or.inr (Or.inr empty))⟩
  have named : generalCutOutputStarSumEquiv data wf Finset.univ (Sum.inl star) =
      generalCutStarNamedEquiv wf.linePathWellFormed wf.parentAcyclic Finset.univ
        ⟨Sum.inl untouched, nonfixed⟩ := by
    apply Subtype.ext
    change (generalCutOutputEdgeEquiv data wf Finset.univ true
      ((allSelectedFreeEdgeEquiv data wf).symm original)).val =
        generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic Finset.univ
          (Sum.inl untouched)
    simp only [allSelectedFreeEdgeEquiv, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
    rfl
  change (generalCutStarEdgeEquiv wf.linePathWellFormed wf.parentAcyclic Finset.univ
    (generalCutOutputStarSumEquiv data wf Finset.univ (Sum.inl star))).val = original
  rw [named]
  exact generalCutStarEdgeEquiv_untouched wf.linePathWellFormed wf.parentAcyclic
    Finset.univ untouched nonfixed

/-- ALL empty coordinates agree with the existing original-empty decoder,
so the recursive terminal reader can use the exact old empty labels. -/
theorem q1217_actual_whole_selection_original_iso_empty
    (data : MoleculeData) (wf : data.WellFormed)
    (edge : {edge : (generalCutOutputData data wf Finset.univ true).incidence.Edge //
      (generalCutOutputData data wf Finset.univ true).incidence.edgeForm edge = .emptyEnd}) :
    (q1217ActualWholeSelectionOriginalIso data wf).incidenceIso.edgeEquiv edge.val =
      (freeCutEmptyOriginalEquiv data wf Finset.univ edge).val := by
  rw [q1217_actual_whole_selection_original_iso_edge]
  exact (allSelected_empty_decode data wf edge.val edge.property).symm

/-- The SAME intermediate universal whole cut has the original canonical
regular source, including all empty phases and signed real clocks. -/
theorem q1217_actual_whole_cut_original_source_map
    (data : MoleculeData) (wf : data.WellFormed) (d : ℕ) (epsilon : ℝ) :
    (actualSource (generalCutData data wf Finset.univ)
      (generalCutData_wellFormed data wf Finset.univ) d epsilon).map
        ((q1217ActualWholeCutOriginalIso data wf).incidenceIso.definition73RealStateMeasurableEquiv d) = actualSource data wf d epsilon := by
  exact (q1217ActualWholeCutOriginalIso data wf).incidenceIso.definition73ScheduledRegularJointMeasure_map_realStateMeasurableEquiv_eq
      (generalCutData_wellFormed data wf Finset.univ).linePathWellFormed
      (canonicalSchedule (generalCutData_wellFormed data wf Finset.univ))
      (canonicalSchedule wf)
      (canonicalFamily (generalCutData_wellFormed data wf Finset.univ))
      (canonicalFamily wf) epsilon

/-- The complete actual free output has the original canonical source
under its literal ALL-edge isomorphism, without a source comparison input. -/
theorem q1217_actual_whole_selection_original_source_map
    (data : MoleculeData) (wf : data.WellFormed) (d : ℕ) (epsilon : ℝ) :
    (actualSource (generalCutOutputData data wf Finset.univ true)
      (generalCutOutputData_wellFormed data wf Finset.univ true) d epsilon).map
        ((q1217ActualWholeSelectionOriginalIso data wf).incidenceIso.definition73RealStateMeasurableEquiv d) = actualSource data wf d epsilon := by
  exact (q1217ActualWholeSelectionOriginalIso data wf).incidenceIso.definition73ScheduledRegularJointMeasure_map_realStateMeasurableEquiv_eq
      (generalCutOutputData_wellFormed data wf Finset.univ true).linePathWellFormed
      (canonicalSchedule (generalCutOutputData_wellFormed data wf Finset.univ true))
      (canonicalSchedule wf)
      (canonicalFamily (generalCutOutputData_wellFormed data wf Finset.univ true))
      (canonicalFamily wf) epsilon

/-- The universal WHOLE cut preserves the exact original E-star factor. -/
theorem q1217_actual_whole_cut_original_epsilon_factor
    (data : MoleculeData) (wf : data.WellFormed) (d : ℕ) (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d (generalCutData data wf Finset.univ).incidence epsilon =
      definition73AssociatedEpsilonFactor d data.incidence epsilon :=
  (q1217ActualWholeCutOriginalIso data wf).incidenceIso.definition73AssociatedEpsilonFactor_eq d epsilon

/-- Exact normalization of the complete free output, without discarding
any fixed or empty coordinate and without a new epsilon-loss constant. -/
theorem q1217_actual_whole_selection_original_epsilon_factor
    (data : MoleculeData) (wf : data.WellFormed) (d : ℕ) (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d
        (generalCutOutputData data wf Finset.univ true).incidence epsilon =
      definition73AssociatedEpsilonFactor d data.incidence epsilon :=
  (q1217ActualWholeSelectionOriginalIso data wf).incidenceIso.definition73AssociatedEpsilonFactor_eq d epsilon

end
end Boltzmann.HardSphere
