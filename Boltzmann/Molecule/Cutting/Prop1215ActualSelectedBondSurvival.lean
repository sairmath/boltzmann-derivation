module

public import Boltzmann.Molecule.Cutting.Prop1215ActualSelectedBondFamily
public import Boltzmann.Molecule.Cutting.Prop1215InnerTraceBondSurvival
public import Boltzmann.Molecule.Definition83GeneralCutOutputRegular

/-!
# The same actual selected bond family survives the given inner cleanup

Construct the original S3 family and its literal lift once in the actual
free thin band. Each lifted bond has the canonical original upper-target
and lower-thin endpoints, so the exact two inner traces preserve its whole
segment. The given cleanup's upper retention and exact port forms then
preserve that same segment and both endpoints. No new run is generated.
Membership of the child in the final UD lower part is a further obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The original S3 family has an injective literal native lift whose
whole segments and lower-thin endpoints survive the same specified cleanup. -/
theorem q1215_actual_selected_bond_family_cleanup_survives
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (gamma : ℕ) (K : LayerSelectionConstants) (cap : ∀ a, R.index a ≤ gamma + 1)
    (sel : Definition1212Upper data.layers wf.linePathWellFormed.bondOrientation R gamma K)
    (lower : ThinLayer data.layers.bounds) :
    let Y := proposition1213Y R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU
    let A := R.atomsThinIcc lower sel.zetaU
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower sel.zetaU Y
    let atoms := generalCutOutputAtomEquiv data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    let M := free.incidence
    ∀ _ : data.incidence.Opt1Geometry (q1215_source_thin_setup data wf R lower sel.zetaU Y),
    ∀ (S T : Finset M.Atom) (cuts closingCuts : List M.Atom),
      M.Section15MaintrDegreeTwoRun (Finset.univ \ C.outside) (Finset.univ \ C.outside) cuts S →
      M.Section15MaintrDegreeTwoRun (S \ C.isolated) (S \ C.isolated) closingCuts T →
      ∀ cleanup : M.proposition1217Run,
        C.upSet T ⊆ cleanup.remaining →
        (∀ p : M.Port, M.portAtom p ∈ cleanup.remaining → M.portForm cleanup.remaining p = M.portForm T p) →
        ∃ original : {p : data.incidence.Line // p ∈ c1215S3 sel lower} ↪ data.incidence.BondEdge,
        ∃ lift : {p : data.incidence.Line // p ∈ c1215S3 sel lower} ↪ M.BondEdge,
          ∀ p,
            tc15AttachedTo data.incidence wf.linePathWellFormed.bondOrientation Y (original p) p.val ∧
            (ports (C.hbond.portOnSide (lift p) .bottom)).val = wf.linePathWellFormed.bondOrientation.portOnSide (original p) .bottom ∧
            (ports (C.hbond.portOnSide (lift p) .top)).val = wf.linePathWellFormed.bondOrientation.portOnSide (original p) .top ∧
            (atoms (C.hbond.parentAtom (lift p))).val = wf.linePathWellFormed.bondOrientation.parentAtom (original p) ∧
            (atoms (C.hbond.childAtom (lift p))).val = wf.linePathWellFormed.bondOrientation.childAtom (original p) ∧
            C.hbond.parentAtom (lift p) ∈ C.upSet T ∧
            C.hbond.childAtom (lift p) ∈ cleanup.remaining ∩ C.refinement.atomsAtThin C.zetaD ∧
            M.SegmentIntact cleanup.remaining (lift p).val := by
  intro Y A free C atoms ports M geometry S T cuts closingCuts first last cleanup keep forms
  let wfFree := generalCutOutputData_wellFormed data wf A true
  have regularFree := generalCutOutputData_isRegular data wf A regular true
  obtain ⟨nativeGeometry, nativeFull, _⟩ := q1215_actual_free_band_setup_source data wf full R empty
    lower sel.zetaU Y geometry
  obtain ⟨original, lift, spec⟩ := q1215_actual_thin_selected_bond_family data wf R empty gamma K cap sel lower geometry
  refine ⟨original, lift, ?_⟩
  intro p
  obtain ⟨_, _, attached, bottom, top, parent, child, parentTarget, childLower⟩ := spec p
  have survives := q1215_inner_traces_upper_bond_cleanup_survives wfFree.linePathWellFormed wfFree.parentAcyclic
    regularFree wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts nativeFull nativeGeometry
    first last cleanup keep forms (lift p) parentTarget childLower
  exact ⟨attached, bottom, top, parent, child, survives.2,
    Finset.mem_inter.mpr ⟨survives.1 (tc15_childAtom_mem_segmentAtoms C.hbond (lift p)), childLower⟩, survives.1⟩

end Boltzmann.Molecule.RawIncidence
