module

public import Boltzmann.Estimates.Prop1215ActualComponentMiddleEntry
public import Boltzmann.Estimates.Prop1215ActualMiddleSweepInvariant
public import Boltzmann.Estimates.Prop1215ActualIsolatedSegmentGuard
public import Boltzmann.Estimates.Prop1215ActualBoundaryInnerPrefix

/-!
# The same actual boundary prefix for a transported middle-component union

Use only source containment and original middle-bond component closure of
Y. These are exactly the properties transported through the actual free
band. Construct the four-block prefix once, retaining the unchanged Y,
its full port freedom, degree four, terminality of all remaining atoms,
chronology and original component costs. No new Y selection or output
invariant certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- A literal union of middle components retains every atom and every free port on the two
actual boundary traces, and supplies the full original two-zone invariant. -/
theorem q1215_component_boundary_inner_Y_invariants
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (full : M.IsFull) (C : M.Opt1Setup)
    (ordered : ∀ a b, M.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    (zetaOrdered : C.zetaD.Lt C.zetaU)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    (inMiddle : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU)
    (closed : ∀ a ∈ C.Ycomp, ∀ b ∈ C.refinement.atomsThinIoo C.zetaD C.zetaU,
      M.BondAdjacent a b → b ∈ C.Ycomp)
    {S T : Finset M.Atom} {cuts closingCuts : List M.Atom}
    (first : M.Section15MaintrDegreeTwoRun
      (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD)
      (Finset.univ \ C.outside) cuts S)
    (last : M.Section15MaintrDegreeTwoRun
      (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD)
      (S \ C.isolated) closingCuts T) :
    M.Opt1MonoInvariant C ⟨T, .finished⟩ ∧
      M.yfeNoFixedEndIn T (T ∩ C.Ycomp) ∧ C.Ycomp ⊆ T ∧
      ∀ a ∈ C.Ycomp, M.degreeIn T a = 4 := by
  have empty : C.refinement.deleted = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a removed
    have all : a ∈ C.refinement.atomsThinIcc C.zetaD C.zetaU := whole.symm ▸ Finset.mem_univ a
    exact ((C.refinement.mem_atomsThinIcc C.zetaD C.zetaU a).mp all).1 removed
  have entry := q1215_middle_components_cut_entry path full C.refinement empty ordered
    (some C.zetaD) C.zetaU C.Ycomp inMiddle closed
  dsimp only at entry
  change C.Ycomp ⊆ Finset.univ \ C.outside ∧
    M.yfeNoFixedEndIn (Finset.univ \ C.outside) ((Finset.univ \ C.outside) ∩ C.Ycomp) at entry
  obtain ⟨topEntry, bottomEntry⟩ := q1215_actual_boundary_middle_entry path full C ordered
  obtain ⟨_firstRun, _firstStart, _firstEnd, _firstSteps, _firstTwo, firstTop, firstBottom⟩ :=
    q1215_actual_boundary_degreeTwo_replay path acyclic regular top bottom C.refinement
      ordered C.zetaD C.zetaU whole first topEntry bottomEntry
  have firstFree := q1215_boundary_sweep_middle_noFixed path acyclic regular top bottom
    C.refinement ordered C.zetaD C.zetaU whole first topEntry bottomEntry inMiddle entry.2
  have firstKept : C.Ycomp ⊆ S := by
    intro a selected
    exact q1215_boundary_sweep_retains_middle C.refinement C.zetaD C.zetaU first
      (Finset.mem_inter.mpr ⟨entry.1 selected, inMiddle selected⟩)
  have inBand : S ⊆ C.band :=
    first.remaining_subset.trans (q1215_after_middle_subset_option1_band M C whole)
  have isolatedFree := q1215_actual_isolated_retained_noFixed path C S inBand C.Ycomp firstFree
  have isolatedKept : C.Ycomp ⊆ S \ C.isolated := by
    intro a selected
    refine Finset.mem_sdiff.mpr ⟨firstKept selected, ?_⟩
    intro isolated
    have lower := (Finset.mem_sdiff.mp isolated).1
    have layer := ((C.refinement.mem_atomsAtThin C.zetaD a).mp lower).2
    have strict := ((C.refinement.mem_atomsThinIoo C.zetaD C.zetaU a).mp (inMiddle selected)).2.1
    exact ThinLayer.lt_irrefl _ (layer ▸ strict)
  obtain ⟨closingTop, closingBottom⟩ := q1215_actual_boundary_isolated_entry path C ordered
    zetaOrdered whole S firstTop firstBottom
  obtain ⟨_lastRun, _lastStart, _lastEnd, _lastSteps, _lastTwo, finalTop, finalBottom⟩ :=
    q1215_actual_boundary_degreeTwo_replay path acyclic regular top bottom C.refinement
      ordered C.zetaD C.zetaU whole last closingTop closingBottom
  have finalFree := q1215_boundary_sweep_middle_noFixed path acyclic regular top bottom
    C.refinement ordered C.zetaD C.zetaU whole last closingTop closingBottom inMiddle isolatedFree
  have finalKept : C.Ycomp ⊆ T := by
    intro a selected
    exact q1215_boundary_sweep_retains_middle C.refinement C.zetaD C.zetaU last
      (Finset.mem_inter.mpr ⟨isolatedKept selected, inMiddle selected⟩)
  refine ⟨⟨?_, ?_⟩, finalFree, finalKept, ?_⟩
  · intro p member kind side fixed
    obtain ⟨alive, zone⟩ := Finset.mem_inter.mp member
    rcases Finset.mem_union.mp zone with inY | upper
    · exact finalFree p (Finset.mem_inter.mpr ⟨alive, inY⟩) fixed
    · exact finalTop p (Finset.mem_inter.mpr ⟨alive, upper⟩) kind side fixed
  · intro p member kind side fixed
    obtain ⟨alive, zone⟩ := Finset.mem_inter.mp member
    rcases Finset.mem_union.mp zone with inY | inV
    · exact finalFree p (Finset.mem_inter.mpr ⟨alive, inY⟩) fixed
    · have lower := M.ud_definition1214LayerV_subset C.hbond C.refinement C.zetaD C.zetaU C.Ycomp inV
      exact finalBottom p (Finset.mem_inter.mpr ⟨alive, lower⟩) kind side fixed
  · intro a selected
    exact M.yfe_degreeIn_four top bottom finalFree (Finset.mem_inter.mpr ⟨finalKept selected, selected⟩)


/-- The actual inner prefix is constructed from actual thin order, with
exact chronology, terminal state, elementary shapes and source Four costs. -/
theorem q1215_component_boundary_inner_prefix
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (C : data.incidence.Opt1Setup)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    (zetaOrdered : C.zetaD.Lt C.zetaU)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    (inMiddle : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU)
    (closed : ∀ a ∈ C.Ycomp, ∀ b ∈ C.refinement.atomsThinIoo C.zetaD C.zetaU,
      data.incidence.BondAdjacent a b → b ∈ C.Ycomp) :
    let M := data.incidence
    let S₀ := Finset.univ \ C.outside
    let boundary := C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD
    ∃ (cuts closingCuts : List M.Atom) (S T : Finset M.Atom)
        (outside sweep isolated closing P : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun boundary S₀ cuts S ∧
      M.Section15MaintrDegreeTwoRun boundary (S \ C.isolated) closingCuts T ∧
      outside.start = Finset.univ ∧ outside.remaining = S₀ ∧
      sweep.start = S₀ ∧ sweep.remaining = S ∧
      sweep.steps = M.proposition1218DegreeTwoSteps S₀ cuts ∧
      (∀ sa ∈ sweep.steps, M.PieceIsTwo sa.1 sa.2) ∧ sweep.fourCount = 0 ∧
      isolated.start = S ∧ isolated.remaining = S \ C.isolated ∧
      closing.start = S \ C.isolated ∧ closing.remaining = T ∧
      closing.steps = M.proposition1218DegreeTwoSteps (S \ C.isolated) closingCuts ∧
      (∀ sa ∈ closing.steps, M.PieceIsTwo sa.1 sa.2) ∧ closing.fourCount = 0 ∧
      P.start = Finset.univ ∧ P.remaining = T ∧
      P.steps = ((outside.steps ++ sweep.steps) ++ isolated.steps) ++ closing.steps ∧
      P.fourCount = outside.fourCount + isolated.fourCount ∧
      outside.fourCount ≤ M.bondComponentNumber C.outside ∧
      isolated.fourCount ≤ M.layerSelectionIsolatedComponentNumber (C.refinement.atomsAtThin C.zetaD)
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsThinIoo C.zetaD C.zetaU) ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      T ⊆ C.band \ C.isolated ∧ (∀ a ∈ boundary ∩ T, M.degreeIn T a ≠ 2) ∧
      M.NoCTopFixedEndIn T (T ∩ C.refinement.atomsAtThin C.zetaU) ∧
      M.NoCBottomFixedEndIn T (T ∩ C.refinement.atomsAtThin C.zetaD) ∧
      C.Ycomp ⊆ T ∧ M.yfeNoFixedEndIn T (T ∩ C.Ycomp) ∧
      (∀ a ∈ C.Ycomp, M.degreeIn T a = 4) ∧
      (∀ a ∈ T, M.degreeIn T a ≠ 2) ∧ M.Opt1MonoInvariant C ⟨T, .finished⟩ := by
  intro M S₀ boundary
  obtain ⟨cuts, closingCuts, S, T, outside, sweep, isolated, closing, P,
    firstTrace, closingTrace, outsideStart, outsideEnd, sweepStart, sweepEnd, sweepSteps,
    sweepTwo, sweepZero, isolatedStart, isolatedEnd, closingStart, closingEnd, closingSteps,
    closingTwo, closingZero, start, remaining, steps, exactCost, outsideBudget, isolatedBudget,
    shapes, containment, terminal, finalTop, finalBottom⟩ :=
    q1215_actual_boundary_option1_inner_prefix data wf regular noTwo full C ordered zetaOrdered whole
  obtain ⟨mono, freeY, keepY, fourY⟩ := q1215_component_boundary_inner_Y_invariants
    wf.linePathWellFormed wf.parentAcyclic regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
    full C ordered zetaOrdered whole inMiddle closed firstTrace closingTrace
  refine ⟨cuts, closingCuts, S, T, outside, sweep, isolated, closing, P,
    firstTrace, closingTrace, outsideStart, outsideEnd, sweepStart, sweepEnd, sweepSteps,
    sweepTwo, sweepZero, isolatedStart, isolatedEnd, closingStart, closingEnd, closingSteps,
    closingTwo, closingZero, start, remaining, steps, exactCost, outsideBudget, isolatedBudget,
    shapes, containment, terminal, finalTop, finalBottom, keepY, freeY, fourY, ?_, mono⟩
  intro a alive two
  have band := (Finset.mem_sdiff.mp (containment alive)).1
  rcases Finset.mem_union.mp band with atBoundary | inY
  · exact terminal a (Finset.mem_inter.mpr ⟨atBoundary, alive⟩) two
  · have four := fourY a inY
    have impossible : (4 : ℕ) = 2 := four.symm.trans two
    exact (by decide : (4 : ℕ) ≠ 2) impossible


end Boltzmann.HardSphere
