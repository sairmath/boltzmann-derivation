module

public import Boltzmann.Molecule.Cutting.Section15GrowthOriginalTracePhases

/-!
# Exact original singleton records for terminal growth and cleanup

Source: Proposition 15.1 case (1), page 186. These singleton records
decode the unchanged insertion order, including the qualified two-sided
closure cleanup. No global-lowest identification for mixed closure is
asserted. Original liveness is proved from fresh growth or actual closure
choices, not supplied by a final-output premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

theorem section15GrowthOriginalRecords_singletons (M : RawIncidence)
    (C : Finset M.Atom) (order : List M.Atom) :
    M.section15GrowthOriginalRecords (Finset.univ \ C)
      (order.map (ToyMainAction.upperSingle (M := M))) =
      (M.section15ClosureCutTrace C order).map (fun entry => (entry.1, {entry.2})) := by
  induction order generalizing C with
  | nil => rfl
  | cons n rest ih =>
    have next : (Finset.univ \ C) \ ({n} : Finset M.Atom) = Finset.univ \ insert n C := by
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.mem_insert]
      tauto
    simp only [List.map_cons, section15GrowthOriginalRecords, ToyMainAction.atoms,
      next, ih, section15ClosureCutTrace]

private theorem singleton_live {C : Finset M.Atom} {order : List M.Atom}
    (live : ∀ entry ∈ M.section15ClosureCutTrace C order, entry.2 ∈ entry.1) :
    ∀ entry ∈ M.section15GrowthOriginalRecords (Finset.univ \ C)
      (order.map (ToyMainAction.upperSingle (M := M))),
      entry.2 ⊆ entry.1 ∧ entry.2 ≠ ∅ := by
  rw [M.section15GrowthOriginalRecords_singletons]
  intro entry member
  obtain ⟨old, inside, rfl⟩ := List.mem_map.mp member
  exact ⟨Finset.singleton_subset_iff.mpr (live old inside), Finset.singleton_ne_empty _⟩

private theorem singleton_unsplit (order : List M.Atom) :
    ∀ op ∈ order.map (ToyMainAction.upperSingle (M := M)), op.refinement = [op.atoms] := by
  intro op member
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp member
  rfl

theorem Section15OneBondGrowth.singleton_records_live
    {h : M.BondOrientationWellFormed} {C B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h C added B) :
    ∀ entry ∈ M.section15ClosureCutTrace C added, entry.2 ∈ entry.1 := by
  induction growth with
  | nil => simp [section15ClosureCutTrace]
  | @cons C B rest n fresh bond attached unique transversal tail ih =>
    intro entry member
    rcases List.mem_cons.mp member with rfl | later
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fresh⟩
    · exact ih entry later

def Section15OneBondGrowth.originalSingleton
    {h : M.BondOrientationWellFormed} (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    {C B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h C added B)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ C) (Finset.univ \ C)).ToyCutIncidenceMap
      data.incidence) :
    M.Section15GrowthOriginalExtraction (Finset.univ \ C) (Finset.univ \ B)
      (growth.singleton_actual allC data wf stateMap).outputs :=
  section15GrowthOriginalTransport growth.singleton_remaining_fold _
    (M.section15GrowthOriginalMain path allC (Finset.univ \ C)
      (added.map (ToyMainAction.upperSingle (M := M)))
      (singleton_live growth.singleton_records_live) (singleton_unsplit added) data wf stateMap)

theorem Section15ClosureCutRun.original_records_live {h : M.BondOrientationWellFormed}
    {A C D : Finset M.Atom} {order : List M.Atom}
    (run : M.Section15ClosureCutRun h A C order D) (base : A ⊆ C) :
    ∀ entry ∈ M.section15ClosureCutTrace C order, entry.2 ∈ entry.1 := by
  induction run with
  | nil => simp [section15ClosureCutTrace]
  | @cons C D n rest choice tail ih =>
    intro entry member
    rcases List.mem_cons.mp member with rfl | later
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        ((M.mem_section15XZero h C n).mp (choice.active base)).1⟩
    · exact ih (base.trans (Finset.subset_insert n C)) entry later

def Section15ClosureCutRun.originalActual {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    {A C D : Finset M.Atom} {order : List M.Atom}
    (run : M.Section15ClosureCutRun h A C order D) (base : A ⊆ C)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ C) (Finset.univ \ C)).ToyCutIncidenceMap
      data.incidence) :
    M.Section15GrowthOriginalExtraction (Finset.univ \ C) (Finset.univ \ D)
      (run.actual allC data wf stateMap).outputs :=
  section15GrowthOriginalTransport run.remaining_fold _
    (M.section15GrowthOriginalMain path allC (Finset.univ \ C)
      (order.map (ToyMainAction.upperSingle (M := M)))
      (singleton_live (run.original_records_live base)) (singleton_unsplit order) data wf stateMap)

def section15GrowthOriginalCleanup (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    {m : M.Atom} (active : m ∈ M.section15XZero h A)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ insert m A)
      (Finset.univ \ insert m A)).ToyCutIncidenceMap data.incidence) :
    M.Section15GrowthOriginalExtraction (Finset.univ \ insert m A)
      (Finset.univ \ (M.section15X h A ∪ A))
      (M.section15ClosureCutAfterPartner h acyclic allC top bottom w active data wf stateMap).outputs :=
  (M.section15ClosureCutAfterPartnerOrder_spec h acyclic top bottom w active).originalActual
    path allC (Finset.subset_insert m A) data wf stateMap

end
end Boltzmann.Molecule.RawIncidence
