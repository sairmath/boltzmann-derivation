module

public import Boltzmann.Molecule.Cutting.Prop1215SelectedGoodBondFamily
public import Boltzmann.Estimates.Prop1215ActualOrderedGoodBondFamily
public import Boltzmann.Estimates.Prop1215ActualFreeYComponents
public import Boltzmann.Estimates.Prop1215ActualBoundaryCountedSeed
public import Boltzmann.Molecule.Definition83GeneralCutOutputRegular

/-!
# The same chosen good S3 family reaches the actual cleanup lower part

Choose original good bonds once, lift that supplied embedding once, and
apply the given-bond counted-component theorem to the same two inner
boundary traces and cleanup, using actual thin order and literal original Y. Every lifted bond remains intact, with its parent in
the retained upper part and its child in the retained final lower part.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- A single original good S3 family and its literal lift survive the
specified cleanup with children in its actual retained lower part. -/
theorem q1215_actual_boundary_good_bond_family_cleanup_survives
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (gamma : ℕ) (K : LayerSelectionConstants) (cap : ∀ a, R.index a ≤ gamma + 1)
    (sel : Definition1212Upper data.layers wf.linePathWellFormed.bondOrientation R gamma K)
    (lower : ThinLayer data.layers.bounds)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zetaOrdered : lower.Lt sel.zetaU)
    (forestLower : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    let Y := proposition1213Y R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU
    let A := R.atomsThinIcc lower sel.zetaU
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower sel.zetaU Y
    let atoms := generalCutOutputAtomEquiv data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    let M := free.incidence
    ∀ (S T : Finset M.Atom) (cuts closingCuts : List M.Atom),
      M.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (Finset.univ \ C.outside) cuts S →
      M.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (S \ C.isolated) closingCuts T →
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
            C.hbond.childAtom (lift p) ∈ C.downSet T ∩ cleanup.remaining ∧
            M.SegmentIntact cleanup.remaining (lift p).val := by
  intro Y A free C atoms ports M S T cuts closingCuts first last cleanup keep forms
  let wfFree := generalCutOutputData_wellFormed data wf A true
  have regularFree := generalCutOutputData_isRegular data wf A regular true
  obtain ⟨nativeFull, _nativeEmpty, nativeOrdered, whole⟩ :=
    q1215_actual_free_band_thin_source data wf full R ordered lower sel.zetaU
  obtain ⟨nativeMiddle, nativeClosed⟩ := q1215_actual_free_original_Y_components data wf R empty ordered
    lower sel.zetaU (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet
  have yMiddle : Y ⊆ R.atomsThinIoo lower sel.zetaU := proposition1213Y_subset R
    wf.linePathWellFormed.bondOrientation (data.layers.linesCrossingAt sel.layerBelow)
    sel.lineSet (some lower) sel.zetaU
  obtain ⟨original, good⟩ := q1215_actual_S3_good_bond_embedding wf.linePathWellFormed empty
    ordered cap sel lower forestLower
  obtain ⟨lift, spec⟩ := q1215_actual_ordered_given_good_bond_family data wf R empty lower sel.zetaU Y ordered zetaOrdered yMiddle
    original (fun p => (good p).1) (fun p => (good p).2.2.2)
  refine ⟨original, lift, ?_⟩
  intro p
  obtain ⟨bottom, top, parent, child, parentTarget, c, childComp, counted⟩ := spec p
  obtain ⟨intact, parentUp, childDown⟩ := q1215_actual_boundary_counted_bond_cleanup_seed
    wfFree.linePathWellFormed wfFree.parentAcyclic regularFree wfFree.atomsHaveTwoTopPorts
    wfFree.atomsHaveTwoBottomPorts nativeFull C nativeOrdered zetaOrdered nativeMiddle nativeClosed
    whole first last cleanup keep forms
    (lift p) c parentTarget childComp counted
  exact ⟨(good p).2.2.1, bottom, top, parent, child, parentUp, childDown, intact⟩

end Boltzmann.HardSphere
