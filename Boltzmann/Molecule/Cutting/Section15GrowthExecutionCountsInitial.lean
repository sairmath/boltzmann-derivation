module

public import Boltzmann.Molecule.Cutting.Section15GrowthExecutionCountsLocal

/-!
# Exact actual initial growth profile

Locked source: arXiv:2408.07818v3, Proposition 15.1 case (1), pages
185--186. The existing same actual initial replay has one Four, one A,
no Two, and only Threes otherwise. The active case and full original
working carrier remain explicit. No physical-goodness conclusion is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

private theorem transfer_all {α β : Type*} {R : α → β → Prop}
    {P : α → Prop} {Q : β → Prop} {outputs : List α} {entries : List β}
    (paired : List.Forall₂ R outputs entries) (transfer : ∀ a b, R a b → Q b → P a)
    (source : ∀ b ∈ entries, Q b) : ∀ a ∈ outputs, P a := by
  induction paired with
  | nil => simp
  | @cons a b as bs related tail ih =>
      intro output member
      rcases List.mem_cons.mp member with rfl | later
      · exact transfer _ b related (source b List.mem_cons_self)
      · exact ih (fun entry hentry => source entry (List.mem_cons_of_mem _ hentry)) output later

/-- The full initial actual output list has the exact singleton/pair
profile, including all singleton cuts after the activation pair. -/
theorem Section15OneBondGrowth.initialCut_actual_profile
    {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {n m : M.Atom} {A : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h {n} added A)
    (w : M.Section15TransversalWitness A) (active : m ∈ M.section15XZero h A)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece Finset.univ Finset.univ).ToyCutIncidenceMap data.incidence) :
    Section15GrowthOutputProfile
      (M.section15GrowthCutPhase_actual allC m Finset.univ (n :: added) data wf stateMap).outputs
      0 (added.length - 1) 1 1 := by
  have outside := ((M.mem_section15XZero h A m).mp active).1
  have removed : Disjoint (Finset.univ \ {n}) ({n} : Finset M.Atom) :=
    Finset.disjoint_left.mpr (fun _ member old => (Finset.mem_sdiff.mp member).2 old)
  have valid := growth.cutPhase_valid_no_four path acyclic allC top bottom outside removed
    (Finset.sdiff_subset_sdiff_left _ (Finset.subset_univ _))
  have live : ∀ entry ∈ (M.section15GrowthCutPhase m Finset.univ (n :: added)).1,
      entry.2.atoms ⊆ entry.1 := by
    intro entry member
    rw [M.section15InitialCut_trace_eq path acyclic full top bottom] at member
    rcases List.mem_cons.mp member with rfl | later
    · exact Finset.subset_univ _
    · exact (valid entry later).2.1
  have paired := growth.initialCut_actual_output_shapes path acyclic allC full top bottom
    active data wf stateMap
  have triples := M.section15GrowthCut_actual_output_three path allC m Finset.univ (n :: added)
    live data wf stateMap
  have length := paired.length_eq.trans (M.section15GrowthCutPhase_length m Finset.univ (n :: added))
  have counts := growth.initialCut_actual_exact_counts path acyclic allC full top bottom
    noTwo w active data wf stateMap
  have tailShapes := growth.cutPhase_piece_shapes path acyclic allC full top bottom noTwo w outside
  have source : ∀ entry ∈ (M.section15GrowthCutPhase m Finset.univ (n :: added)).1,
      M.PieceIsThree entry.1 entry.2.atoms ∨ M.PieceIsFour entry.1 entry.2.atoms ∨
      M.PieceIsThirtyThreeA entry.1 entry.2.atoms := by
    intro entry member
    rw [M.section15InitialCut_trace_eq path acyclic full top bottom] at member
    rcases List.mem_cons.mp member with rfl | later
    · exact Or.inr (Or.inl (M.section15InitialCut_first_four path acyclic allC full top bottom n))
    · exact (tailShapes entry later).elim Or.inl (fun pair => Or.inr (Or.inr pair))
  apply section15Growth_profile_of_initial_shapes _ added.length length counts.2 counts.1
  have together := List.Forall₂.mp (fun _ _ h₁ h₂ => And.intro h₁ h₂) paired triples
  refine transfer_all together (P := fun output : MoleculeData =>
    output.incidence.PieceIsThree Finset.univ Finset.univ ∨
    output.incidence.PieceIsFour Finset.univ Finset.univ ∨
    output.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ) ?_ source
  intro output entry related shape
  rcases shape with three | four | pair
  · exact Or.inl (related.2.mpr three)
  · exact Or.inr (Or.inl (related.1.2.1.mpr four))
  · exact Or.inr (Or.inr (related.1.2.2.2.1.mpr pair))

end
end Boltzmann.Molecule.RawIncidence
