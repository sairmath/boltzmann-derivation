module

public import Boltzmann.Estimates.Prop1217ActualOutputOriginalFactor
public import Boltzmann.Estimates.Prop1217ActualInheritedLinkReader
public import Boltzmann.Molecule.Definition814GeneralCutRegularKernelReconstruction
public import Boltzmann.Molecule.ComponentRestrictionContactCovariance
public import Boltzmann.Molecule.Definition73AllODeletionStateTransport

/-!
# Actual inherited cut-port links use original physical factors

Original all-atom regular contact generates contact on the actual whole
cut and its canonical free/fixed restriction. This is exactly the existing
physical splitting-data reader. Apply Definition 9.4 at native cut ports
and decode its retained link to the SAME original raw Link factor. The
actual tally supplies both history fields; no contact, phase alignment,
earlier-cut history or near-distance conclusion is assumed on the output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open OvSegment.GeneralCutOriginalFactors OvSegment.GeneralCutRegularKernelReconstruction

/-- Original regular contact implies native contact under precisely the
existing physical splitting-data reader and any genuine native presentation. -/
theorem q1217_actual_output_regularContact
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (side : Bool) {d : ℕ} (D : data.incidence.SplittingData d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, ((fun edge => (D.x edge, D.v edge)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (nativePresentations : (generalCutOutputData data wf selection side).incidence.Definition73AtomBranchPresentationFamily) :
    let nativeD := p1218_actual_output_splittingData data wf selection side D
    ∀ atom, ((fun edge => (nativeD.x edge, nativeD.v edge)), nativeD.t) ∈
      (nativePresentations atom).definition73RegularContactStateSet nativeD.eps := by
  intro nativeD atom
  let restriction := generalCutOutputRealization data wf selection side
  let wholeState := generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection
    ((fun edge => (D.x edge, D.v edge)), D.t)
  let wholePresentations := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
    wf.parentAcyclic selection presentations
  have contact := generalCutOriginalState_regularContact wf.linePathWellFormed wf.parentAcyclic
    selection d presentations D.eps ((fun edge => (D.x edge, D.v edge)), D.t) regular
  exact (restriction.definition73RegularContactStateSet_pullback_iff (nativePresentations atom)
    (wholePresentations (restriction.atomEquiv.symm atom).val) wholeState D.eps).mpr (contact _)

private theorem bottom_distance
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (side : Bool) {d : ℕ} (D : data.incidence.SplittingData d)
    (sourceLabels : NormalizedLineLabeling data.incidence)
    (targetLabels : NormalizedLineLabeling (generalCutOutputData data wf selection side).incidence)
    (first second : (generalCutOutputData data wf selection side).incidence.BottomEnd)
    (link : (generalCutOutputData data wf selection side).incidence.Link)
    (ends : (generalCutOutputData data wf selection side).links.linkEnds link = Sym2.mk first second) :
    let nativeD := p1218_actual_output_splittingData data wf selection side D
    dist (nativeD.x first.val) (nativeD.x second.val) =
      initialLinkDistance wf sourceLabels
        (definition73NormalizedBottomEndConfiguration wf.lineEndWellFormed sourceLabels
          (fun edge => (D.x edge, D.v edge))) (q1217_actual_output_original_link data wf selection side link) := by
  intro nativeD
  let nativeWF := generalCutOutputData_wellFormed data wf selection side
  let phase := p1218_actual_output_phase_reader data wf selection side d (fun edge => (D.x edge, D.v edge))
  have distanceAtEnds := initialLinkDistance_eq_of_linkEnds_eq_mk nativeWF targetLabels
    (definition73NormalizedBottomEndConfiguration nativeWF.lineEndWellFormed targetLabels phase)
    link first second ends
  simp only [definition73NormalizedBottomEndConfiguration_apply,
    nativeWF.lineEndWellFormed.bottomEndOf_lineOfEdge] at distanceAtEnds
  change initialLinkDistance nativeWF targetLabels
    (definition73NormalizedBottomEndConfiguration nativeWF.lineEndWellFormed targetLabels phase) link =
      dist (nativeD.x first.val) (nativeD.x second.val) at distanceAtEnds
  exact distanceAtEnds.symm.trans (q1217_actual_output_original_link_distance data wf selection side
    sourceLabels targetLabels (fun edge => (D.x edge, D.v edge)) link)

/-- A link used at actual tally ports is the exact factor of one retained
original raw Link identity. Original contact generates all native contact;
the SAME tally generates history and leaves every physical variable intact. -/
theorem q1217_actual_output_inherited_original_factor
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (side : Bool) {d : ℕ} (D : data.incidence.SplittingData d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, ((fun edge => (D.x edge, D.v edge)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (sourceLabels : NormalizedLineLabeling data.incidence)
    (targetLabels : NormalizedLineLabeling (generalCutOutputData data wf selection side).incidence)
    (T : (generalCutOutputData data wf selection side).incidence.proposition1217Tally)
    (e f : (generalCutOutputData data wf selection side).incidence.Edge) :
    let native := generalCutOutputData data wf selection side
    let nativeD := p1218_actual_output_splittingData data wf selection side D
    let actual := q1217_actual_tally_splittingData (q1217_inherited_link_splittingData nativeD native.links) T
    actual.initialLink e f →
      ∃ link : native.incidence.Link,
        let original := q1217_actual_output_original_link data wf selection side link
        dist (actual.x e) (actual.x f) =
          initialLinkDistance wf sourceLabels
            (definition73NormalizedBottomEndConfiguration wf.lineEndWellFormed sourceLabels
              (fun edge => (D.x edge, D.v edge))) original ∧
        (∀ value, InitialLinkDistanceFactorRelation d actual.eps (dist (actual.x e) (actual.x f)) value ↔
          InitialLinkDistanceFactorRelation d D.eps
            (initialLinkDistance wf sourceLabels
              (definition73NormalizedBottomEndConfiguration wf.lineEndWellFormed sourceLabels
                (fun edge => (D.x edge, D.v edge))) original) value) ∧
        ∀ convention, initialLinkDistanceFactor convention d actual.eps (dist (actual.x e) (actual.x f)) =
          initialLinkSingleFactor wf sourceLabels convention D.eps
            (definition73NormalizedBottomEndConfiguration wf.lineEndWellFormed sourceLabels
              (fun edge => (D.x edge, D.v edge))) original := by
  intro native nativeD actual linked
  let nativeWF := generalCutOutputData_wellFormed data wf selection side
  let nativePresentations := nativeWF.definition73AtomBranchPresentationFamily
  have contact := q1217_actual_output_regularContact data wf selection side D presentations regular nativePresentations
  obtain ⟨first, second, link, ends, _, _, firstPhase, secondPhase, _, _⟩ :=
    q1217_inherited_link_original_factor nativeWF.linePathWellFormed nativeD native.links
      nativePresentations contact e f linked
  have originalDistance := bottom_distance data wf selection side D sourceLabels targetLabels first second link ends
  have firstX : actual.x e = nativeD.x first.val := congrArg Prod.fst firstPhase
  have secondX : actual.x f = nativeD.x second.val := congrArg Prod.fst secondPhase
  have distance : dist (actual.x e) (actual.x f) =
      initialLinkDistance wf sourceLabels
        (definition73NormalizedBottomEndConfiguration wf.lineEndWellFormed sourceLabels
          (fun edge => (D.x edge, D.v edge))) (q1217_actual_output_original_link data wf selection side link) := by
    rw [firstX, secondX]
    exact originalDistance
  refine ⟨link, distance, ?_, ?_⟩
  · intro value
    rw [distance]
    rfl
  · intro convention
    rw [distance]
    rfl

end Boltzmann.HardSphere
