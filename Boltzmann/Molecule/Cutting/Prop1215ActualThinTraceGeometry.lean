module

public import Boltzmann.Molecule.Definition83GeneralCutOutputRegular
public import Boltzmann.Molecule.Cutting.Prop1215ActualBandSourceForests
public import Boltzmann.Molecule.Cutting.Prop1215InnerTraceCanonical
public import Boltzmann.Molecule.Cutting.Prop1215ActualFullUpperBound

/-!
# Original thin N supplies canonicality and full-upper cost of the actual trace

Materialize the same original closed thin band. The original source
forests and Y attachment supply all native forest/attachment premises.
For its exact two inner traces, derive canonicality and bound full upper
components by the original N upper thin-layer component count. Neither
native canonicality nor a native full-component estimate is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The exact native inner traces have canonical UD geometry and their
full-upper count is paid by the original thin-N upper component count. -/
theorem q1215_actual_thin_band_trace_geometry
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (full : data.IsFull) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (geometry : data.incidence.Opt1Geometry (q1215_source_thin_setup data wf R lower upper Y))
    (forestUpper : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin upper))
    (forestLower : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower))
    (forestY : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation Y)
    (uniqueY : data.incidence.ForestUnionUniqueAttachment wf.linePathWellFormed.bondOrientation Y (R.atomsAtThin upper))
    (attachedY : ∀ y (hy : y ∈ Y),
      (data.incidence.udBondsBetween wf.linePathWellFormed.bondOrientation
        (data.incidence.componentOfAtomIn Y ⟨y, hy⟩) (R.atomsAtThin upper)).Nonempty) :
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower upper Y
    let M := free.incidence
    ∀ (S T : Finset M.Atom) (cuts closingCuts : List M.Atom),
      M.Section15MaintrDegreeTwoRun (Finset.univ \ C.outside) (Finset.univ \ C.outside) cuts S →
      M.Section15MaintrDegreeTwoRun (S \ C.isolated) (S \ C.isolated) closingCuts T →
      (∀ a ∈ T, M.degreeIn T a ≠ 2) →
      let U := q1215_option1_terminal_partition C T
      M.proposition1217IsCanonicalUD C.hbond U ∧
        M.proposition1217FullComponentNumber U ≤ data.incidence.bondComponentNumber (R.atomsAtThin upper) := by
  intro A free C M S T cuts closingCuts first last terminal U
  let wfFree := generalCutOutputData_wellFormed data wf A true
  have regularFree := generalCutOutputData_isRegular data wf A regular true
  obtain ⟨nativeGeometry, nativeFull, whole⟩ :=
    q1215_actual_free_band_setup_source data wf full R empty lower upper Y geometry
  obtain ⟨upperForest, lowerForest, yForest, yUnique, yAttached, upperCount⟩ :=
    q1215_actual_band_source_forests data wf R empty lower upper Y geometry
      forestUpper forestLower forestY uniqueY attachedY
  refine ⟨q1215_inner_traces_canonical wfFree.linePathWellFormed wfFree.parentAcyclic regularFree
    wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts nativeFull nativeGeometry whole
    upperForest lowerForest yForest yUnique first last terminal, ?_⟩
  have count := q1215_inner_traces_full_upper_component_count_le wfFree.linePathWellFormed wfFree.parentAcyclic
    regularFree wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts nativeFull nativeGeometry
    yAttached first last U rfl rfl
  exact count.trans upperCount

end Boltzmann.Molecule.RawIncidence
