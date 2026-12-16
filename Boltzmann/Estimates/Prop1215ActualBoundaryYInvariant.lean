module

public import Boltzmann.Estimates.Prop1215ActualMiddleSweepInvariant
public import Boltzmann.Estimates.Prop1215ActualYMiddleEntry
public import Boltzmann.Estimates.Prop1215ActualIsolatedSegmentGuard

/-!
# The actual selected Y survives both boundary sweeps and the isolated cut

The literal Definition 12.13 Y supplies its own middle-cut entry. Actual
boundary sweep segment protection and isolated component closure preserve
all its ports. On the same two recorded traces Y remains whole, every Y
atom has degree four, and the original two-zone MONO invariant holds.
No Opt1Geometry or all-port segment-zone premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Literal selected Y retains every atom and every free port on the two
actual boundary traces, and supplies the full original two-zone invariant. -/
theorem q1215_actual_boundary_inner_Y_invariants
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (full : M.IsFull) (C : M.Opt1Setup)
    (ordered : ∀ a b, M.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    (zetaOrdered : C.zetaD.Lt C.zetaU)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    (crossingSet lineSet : Finset M.Line)
    (actualY : C.Ycomp = proposition1213Y C.refinement C.hbond crossingSet lineSet
      (some C.zetaD) C.zetaU)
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
  have inMiddle : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU := by
    rw [actualY]
    exact proposition1213Y_subset C.refinement C.hbond crossingSet lineSet (some C.zetaD) C.zetaU
  have entry := q1215_actual_Y_middle_cut_entry path full C.refinement empty ordered C.hbond
    crossingSet lineSet (some C.zetaD) C.zetaU
  dsimp only at entry
  rw [← actualY] at entry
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

end Boltzmann.HardSphere
