module

public import Boltzmann.Molecule.Cutting.Section15GrowthOriginalTraceCore

/-!
# Extracting paired and initial growth records

Source: Proposition 15.1 case (1), page 186. The original record list is
exactly the previously constructed phase list with actions decoded to
their original atom sets. Liveness and unsplitness follow from that
phase's graph construction, rather than from an assumed output trace.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

theorem section15GrowthOriginalRecords_phase (M : RawIncidence)
    (m : M.Atom) (S : Finset M.Atom) (added : List M.Atom) :
    M.section15GrowthOriginalRecords S ((M.section15GrowthCutPhase m S added).1.map Prod.snd) =
      (M.section15GrowthCutPhase m S added).1.map (fun entry => (entry.1, entry.2.atoms)) := by
  induction added generalizing S with
  | nil => rfl
  | cons n rest ih =>
    simp only [section15GrowthCutPhase, List.map_cons, section15GrowthOriginalRecords, ih]

private theorem phase_unsplit (m : M.Atom) (S : Finset M.Atom) (added : List M.Atom) :
    ∀ entry ∈ (M.section15GrowthCutPhase m S added).1,
      entry.2.atoms ≠ ∅ ∧ entry.2.refinement = [entry.2.atoms] := by
  induction added generalizing S with
  | nil => simp [section15GrowthCutPhase]
  | cons n rest ih =>
    intro entry member
    rcases List.mem_cons.mp member with rfl | later
    · dsimp [section15GrowthCutAction]
      split <;> simp [ToyMainAction.atoms, ToyMainAction.refinement]
    · exact ih _ entry later

def section15GrowthOriginalPhase
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (m : M.Atom) (S : Finset M.Atom) (added : List M.Atom)
    (live : ∀ entry ∈ (M.section15GrowthCutPhase m S added).1, entry.2.atoms ⊆ entry.1)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    M.Section15GrowthOriginalExtraction S (M.section15GrowthCutPhase m S added).2
      (M.section15GrowthCutPhase_actual allC m S added data wf stateMap).outputs := by
  apply section15GrowthOriginalTransport (M.section15GrowthCutPhase_remaining_fold m S added)
  apply M.section15GrowthOriginalMain path allC S
    ((M.section15GrowthCutPhase m S added).1.map Prod.snd) _ _ data wf stateMap
  · rw [M.section15GrowthOriginalRecords_phase]
    intro entry member
    obtain ⟨old, inside, rfl⟩ := List.mem_map.mp member
    exact ⟨live old inside, (phase_unsplit m S added old inside).1⟩
  · intro op member
    obtain ⟨old, inside, rfl⟩ := List.mem_map.mp member
    exact (phase_unsplit m S added old inside).2

def Section15OneBondGrowth.originalPaired
    {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {A B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h (M.section15X h A ∪ A) added B)
    {m : M.Atom} (active : m ∈ M.section15XZero h B)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ (M.section15X h A ∪ A))
      (Finset.univ \ (M.section15X h A ∪ A))).ToyCutIncidenceMap data.incidence) :
    M.Section15GrowthOriginalExtraction (Finset.univ \ (M.section15X h A ∪ A))
      (Finset.univ \ insert m B)
      (growth.paired_actual path acyclic allC full top bottom noTwo active data wf stateMap).outputs := by
  apply section15GrowthOriginalTransport
    (growth.cutPhase_exact_remaining path acyclic allC full top bottom noTwo active)
  apply M.section15GrowthOriginalPhase path allC m _ added _ data wf stateMap
  have outside := ((M.mem_section15XZero h B m).mp active).1
  have valid := growth.cutPhase_valid_no_four path acyclic allC top bottom outside
    (Finset.disjoint_left.mpr (fun _ member old => (Finset.mem_sdiff.mp member).2 old))
    (Finset.sdiff_subset_sdiff_left _ (Finset.subset_univ _))
  exact fun entry member => (valid entry member).2.1

def Section15OneBondGrowth.originalInitial
    {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {n m : M.Atom} {A : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h {n} added A) (active : m ∈ M.section15XZero h A)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece Finset.univ Finset.univ).ToyCutIncidenceMap data.incidence) :
    M.Section15GrowthOriginalExtraction Finset.univ (Finset.univ \ insert m A)
      (growth.initial_actual path acyclic allC full top bottom noTwo active data wf stateMap).outputs := by
  apply section15GrowthOriginalTransport
    (growth.initialCut_exact_remaining path acyclic allC full top bottom noTwo active)
  apply M.section15GrowthOriginalPhase path allC m Finset.univ (n :: added) _ data wf stateMap
  have outside := ((M.mem_section15XZero h A m).mp active).1
  have valid := growth.cutPhase_valid_no_four path acyclic allC top bottom outside
    (Finset.disjoint_left.mpr (fun _ member old => (Finset.mem_sdiff.mp member).2 old))
    (Finset.sdiff_subset_sdiff_left _ (Finset.subset_univ _))
  intro entry member
  rw [M.section15InitialCut_trace_eq path acyclic full top bottom] at member
  rcases List.mem_cons.mp member with rfl | later
  · exact Finset.subset_univ _
  · exact (valid entry later).2.1

end
end Boltzmann.Molecule.RawIncidence
