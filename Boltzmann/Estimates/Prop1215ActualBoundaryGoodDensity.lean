module

public import Boltzmann.Estimates.Prop1215ActualBoundaryGoodBondSurvival
public import Boltzmann.Molecule.Cutting.Prop1215InnerTraceCanonical
public import Boltzmann.Molecule.Cutting.Prop1218SurvivorConnections

/-!
# Original S3 density in good connections of the same cleanup

The chosen original good family has a literal injective lift into the
actual cleanup's UD connections. The supplied strong current-component
alternative makes these very connections good. Their same finite image has
exactly original S3's cardinality and inherits its original rhoThird bound.
Actual boundary traces and thin order replace the old Opt1Geometry premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The same actual cleanup contains a concrete family of good UD edges
with exactly original S3's size and its printed eight-tenths density. -/
theorem q1215_actual_boundary_cleanup_good_connection_density
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (gamma : ℕ) (K : LayerSelectionConstants) (cap : ∀ a, R.index a ≤ gamma + 1)
    (sel : Definition1212 data.layers wf.linePathWellFormed.bondOrientation R gamma K)
    (constants : C1215Constants data.layers.bounds gamma K)
    (lower : ThinLayer data.layers.bounds) (chosen : sel.zetaD = some lower)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zetaOrdered : lower.Lt sel.upper.zetaU)
    (forestLower : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    let Y := proposition1213Y R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) sel.upper.zetaU
    let A := R.atomsThinIcc lower sel.upper.zetaU
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower sel.upper.zetaU Y
    let M := free.incidence
    ∀ (S T : Finset M.Atom) (cuts closingCuts : List M.Atom),
      M.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (Finset.univ \ C.outside) cuts S →
      M.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (S \ C.isolated) closingCuts T →
      ∀ (cleanup : M.proposition1217Run) (inside : cleanup.remaining ⊆ T),
        C.upSet T ⊆ cleanup.remaining →
        (∀ p : M.Port, M.portAtom p ∈ cleanup.remaining → M.portForm cleanup.remaining p = M.portForm T p) →
        let V := (q1215_option1_terminal_partition C T).retain cleanup.remaining inside
        (∀ H ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
          2 ≤ (M.udIntactBondsBetween C.hbond V.state H V.upper).card ∨
            (M.udIntactBondsBetween C.hbond V.state H V.upper).card = 1 ∧
              ∃ n ∈ H, M.degreeIn V.state n = 3) →
        ∃ E : Finset M.Edge, E.card = (c1215S3 sel.upper lower).card ∧
          (8 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤ (E.card : ℝ) ∧
          ∀ e ∈ E, M.proposition1217IsGoodUDConnection V e := by
  intro Y A free C M S T cuts closingCuts first last cleanup inside keep forms V alternative
  obtain ⟨_original, lift, spec⟩ := q1215_actual_boundary_good_bond_family_cleanup_survives
    data wf regular full R empty gamma K cap sel.upper lower ordered zetaOrdered forestLower
    S T cuts closingCuts first last cleanup keep forms
  let edges : {p : data.incidence.Line // p ∈ c1215S3 sel.upper lower} ↪ M.Edge :=
    lift.trans ⟨Subtype.val, Subtype.val_injective⟩
  let E := Finset.univ.map edges
  have card : E.card = (c1215S3 sel.upper lower).card := by simp [E]
  have count := (q1215_actual_selected_lines_source wf.linePathWellFormed empty ordered
    cap sel constants lower chosen).1
  refine ⟨E, card, ?_, ?_⟩
  · rw [card]
    exact count
  · intro e member
    obtain ⟨p, _, equal⟩ := Finset.mem_map.mp member
    subst e
    obtain ⟨_attached, _bottom, _top, _parent, _child, parentUp, childDown, intact⟩ := spec p
    apply p1218_current_alternative_all_connections_good C.hbond V alternative
    refine ⟨intact, C.hbond.parentAtom (lift p), ?_, C.hbond.childAtom (lift p), childDown, ?_⟩
    · exact Finset.mem_inter.mpr ⟨parentUp, keep parentUp⟩
    · exact Or.inl (C.hbond.parentVia_endpoints (lift p))

end Boltzmann.HardSphere
