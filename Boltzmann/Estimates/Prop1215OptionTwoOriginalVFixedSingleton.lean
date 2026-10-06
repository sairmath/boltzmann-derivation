module

public import Boltzmann.Estimates.Prop1215OptionTwoFirstConvex
public import Boltzmann.Estimates.Prop1215OptionTwoFixedSingletonDown
public import Boltzmann.Estimates.Prop1215OptionTwoFirstFreeTree
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeComponentBoundary
public import Boltzmann.Molecule.Cutting.Prop1215ActualOutputThinView

/-!
# Original Option 2 fixed components produce only Three singletons

Use the literal original V component and its printed one-bond predicate
inside the same first free output. The source lower forest yields the
native component forest. Its actual fixed output may split, but the same
constructed original DOWN has zero Two, Four and pair counters and every
recorded piece is a Three singleton.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

variable {M : RawIncidence}

private theorem component_boundary_eq
    (hbond : M.BondOrientationWellFormed) (B Z : Finset M.Atom)
    (cover : ∀ a, a ∈ B ∨ a ∈ Z) (apart : Disjoint B Z) (c : M.BondComponent B) :
    let A := M.componentOfClass B c
    M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = M.udBondsBetween hbond A Z := by
  classical
  intro A
  have closed {a b : M.Atom} (ha : a ∈ A) (hb : b ∈ B) (edge : M.BondAdjacent a b) : b ∈ A := by
    obtain ⟨haB, same⟩ := (M.mem_componentOfClass B c a).mp ha
    apply (M.mem_componentOfClass B c b).mpr
    exact ⟨hb, ((M.bondComponentMk_eq_iff B _ _).mpr
      (Relation.EqvGen.rel _ _ edge)).symm.trans same⟩
  have inTarget {a b : M.Atom} (ha : a ∈ A) (absent : b ∉ A) (edge : M.BondAdjacent a b) : b ∈ Z := by
    rcases cover b with member | member
    · exact False.elim (absent (closed ha member edge))
    · exact member
  have outside {a : M.Atom} (member : a ∈ Z) : a ∈ Finset.univ \ A :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun ha =>
      Finset.disjoint_left.mp apart (M.componentOfClass_subset B c ha) member⟩
  ext e
  have adjacent : M.BondAdjacent (hbond.parentAtom e) (hbond.childAtom e) :=
    Or.inl ⟨e.val, hbond.parentVia_endpoints e⟩
  rw [M.ud_mem_udIntactBondsBetween, M.ud_mem_udBondsBetween]
  constructor
  · rintro ⟨forward | backward, _⟩
    · exact Or.inl ⟨forward.1, inTarget forward.1 (Finset.mem_sdiff.mp forward.2).2 adjacent⟩
    · exact Or.inr ⟨inTarget backward.2 (Finset.mem_sdiff.mp backward.1).2 adjacent.symm, backward.2⟩
  · intro endpoints
    refine ⟨?_, M.segmentIntact_univ _⟩
    exact endpoints.elim (fun h => Or.inl ⟨h.1, outside h.2⟩) (fun h => Or.inr ⟨outside h.1, h.2⟩)

/-- The printed fixed-choice predicate on the original V component
constructs the actual fixed branch after Option 2's first free cut,
with a complete original DOWN consisting entirely of Three singletons. -/
theorem q1215_option2_original_V_fixed_singleton_down
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) (loHi : lower.Lt upper) (Y : Finset data.incidence.Atom)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower))
    (c : data.incidence.BondComponent
      (data.incidence.definition1214LayerV wf.linePathWellFormed.bondOrientation R lower upper Y))
    (chosenFixed : data.incidence.definition1214Option2CutAsFixed
      wf.linePathWellFormed.bondOrientation R lower upper Y c) :
    let V := data.incidence.definition1214LayerV wf.linePathWellFormed.bondOrientation R lower upper Y
    let first := data.incidence.definition1214Option2CutFirst wf.linePathWellFormed.bondOrientation R lower upper Y
    let free := generalCutOutputData data wf first true
    let wfFree := generalCutOutputData_wellFormed data wf first true
    let atoms := generalCutOutputAtomEquiv data wf first true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ V)
    ∃ d : free.incidence.BondComponent B,
      (∀ a, a ∈ free.incidence.componentOfClass B d ↔ (atoms a).val ∈ data.incidence.componentOfClass V c) ∧
      let A := free.incidence.componentOfClass B d
      let fixed := generalCutOutputData free wfFree Aᶜ false
      ∃ (fin : DownState fixed.incidence) (T : fixed.incidence.proposition1217Tally),
        fixed.incidence.DownCountedRun fixed.incidence.initialDownState fin 0 0 0 ∧
        fin.remaining = ∅ ∧ T.start = Finset.univ ∧
        fixed.incidence.proposition133DownRecordedRun fixed.incidence.initialDownState T.steps fin ∧
        T.fourCount = 0 ∧ ∀ sa ∈ T.steps, fixed.incidence.PieceIsThree sa.1 sa.2 := by
  classical
  intro V first free wfFree atoms B
  let M := data.incidence
  let F := free.incidence
  let hbond := wf.linePathWellFormed.bondOrientation
  let native := wfFree.linePathWellFormed.bondOrientation
  let target := R.atomsAtThin upper ∪ R.atomsThinIoo lower upper
  let Z := Finset.univ.filter (fun a : F.Atom => (atoms a).val ∈ target)
  have vInside : V ⊆ first := Finset.subset_union_right
  have targetInside : target ⊆ first := Finset.subset_union_left
  have convex := q1215_option2_first_parent_convex hbond R empty ordered lower upper loHi Y
  obtain ⟨d, members, count⟩ := q1215_actual_free_component_boundary_reader
    data wf hbond first V target vInside targetInside convex c
  let A := F.componentOfClass B d
  have strict {a : M.Atom} (member : a ∈ target) : lower.Lt (R.thinLayer a) := by
    rcases Finset.mem_union.mp member with high | middle
    · rw [((R.mem_atomsAtThin upper a).mp high).2]
      exact loHi
    · exact ((R.mem_atomsThinIoo lower upper a).mp middle).2.1
  have vLower {a : M.Atom} (member : a ∈ V) : R.thinLayer a = lower :=
    ((R.mem_atomsAtThin lower a).mp (M.ud_definition1214LayerV_subset hbond R lower upper Y member)).2
  have cover (a : F.Atom) : a ∈ B ∨ a ∈ Z := by
    have selected : (atoms a).val ∈ first := of_decide_eq_true (atoms a).property
    rcases Finset.mem_union.mp selected with high | low
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, high⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, low⟩)
  have apart : Disjoint B Z := by
    apply Finset.disjoint_left.mpr
    intro a low high
    have less := strict (Finset.mem_filter.mp high).2
    rw [vLower (Finset.mem_filter.mp low).2] at less
    exact ThinLayer.lt_irrefl lower less
  have boundaryEq := component_boundary_eq native B Z cover apart d
  have one : (F.udIntactBondsBetween native Finset.univ A (Finset.univ \ A)).card = 1 := by
    rw [boundaryEq]
    exact count.trans chosenFixed
  obtain ⟨e, boundary⟩ := Finset.card_eq_one.mp one
  have edgeMember : e ∈ F.udIntactBondsBetween native Finset.univ A (Finset.univ \ A) := by
    rw [boundary]
    exact Finset.mem_singleton_self e
  have targetMember : e ∈ F.udBondsBetween native A Z := boundaryEq ▸ edgeMember
  have incoming : native.childAtom e ∈ A := by
    rcases (F.ud_mem_udBondsBetween native A Z e).mp targetMember with forward | backward
    · have parentLower := vLower (M.componentOfClass_subset V c ((members _).mp forward.1))
      have childHigh := strict (Finset.mem_filter.mp forward.2).2
      have oldPath := p1218_actual_output_parent_original_path data wf first true
        (native.parentAtom e) (native.childAtom e) ⟨e.val, native.parentVia_endpoints e⟩
      have less := q1215_thin_parent_path_order M R ordered oldPath
      rw [parentLower] at less
      exact False.elim (ThinLayer.lt_irrefl lower (ThinLayer.lt_of_lt_of_le childHigh less))
    · exact backward.2
  have sourceForest := (q1215_original_V_component_geometry data wf R empty ordered
    lower upper Y forest c).2.2.2
  have nativeForest : F.IsForestIn native A := by
    have selected : A = Finset.univ.filter (fun a => (atoms a).val ∈ M.componentOfClass V c) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact members a
    rw [selected]
    exact q1215_actual_free_convex_region_forest data wf hbond first (M.componentOfClass V c)
      ((M.componentOfClass_subset V c).trans vInside) convex sourceForest
  have fullFree : F.IsFull := ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf first full
  have componentFull : F.r106IsFullIn Finset.univ A := by
    intro a _
    rw [F.degreeIn_univ_eq_degree wfFree.linePathWellFormed wfFree.parentAcyclic]
    exact (F.forall_degree_eq_four_iff_isFull wfFree.linePathWellFormed wfFree.parentAcyclic
      wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts).mpr fullFree a
  refine ⟨d, members, ?_⟩
  exact q1215_option2_actual_fixed_forest_down free wfFree
    (generalCutOutputData_isRegular data wf first regular true)
    (p1218_actual_output_noTwoOvSegments data wf noTwo first true)
    native A (F.lemma127_isConnectedIn_componentOfClass B d) componentFull nativeForest e boundary incoming

end Boltzmann.HardSphere
