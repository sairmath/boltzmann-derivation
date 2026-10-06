module

public import Boltzmann.Estimates.Prop1215ActualSingletonReplay
public import Boltzmann.Estimates.Prop1215ActualCutNoExceptional

/-!
# Regional singleton shape through literal actual-cut composition

A region is tracked by its original atom identities on both output
carriers. If both supplied native tallies cut those identities only as
Three/Four singletons, their exact literal chronological concatenation
does the same on the original carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- Every piece meeting the specified original region is Three or Four. -/
def q1215SingletonsOn (M : RawIncidence)
    (steps : List (Finset M.Atom × Finset M.Atom)) (V : Finset M.Atom) : Prop :=
  ∀ sa ∈ steps, ∀ n ∈ V, n ∈ sa.2 → M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2

/-- The literal concatenation of the actual free and fixed output
replays preserves singleton shape on the original region. -/
theorem q1215_actual_cut_replay_singletons_on
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S V : Finset data.incidence.Atom) :
    let free := generalCutOutputData data wf Sᶜ true
    let fixed := generalCutOutputData data wf Sᶜ false
    let freeAtoms := generalCutOutputAtomEquiv data wf Sᶜ true
    let fixedAtoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let freeDecode := fun a : free.incidence.Atom => (freeAtoms a).val
    let fixedDecode := fun a : fixed.incidence.Atom => (fixedAtoms a).val
    ∀ (F : free.incidence.proposition1217Tally) (G : fixed.incidence.proposition1217Tally),
      q1215SingletonsOn free.incidence F.steps (Finset.univ.filter (fun a => freeDecode a ∈ V)) →
      q1215SingletonsOn fixed.incidence G.steps (Finset.univ.filter (fun a => fixedDecode a ∈ V)) →
      q1215SingletonsOn data.incidence
        (F.steps.map (fun sa => (Finset.univ \ (Sᶜ \ sa.1.image freeDecode), sa.2.image freeDecode)) ++
          G.steps.map (fun sa => (sa.1.image fixedDecode, sa.2.image fixedDecode))) V := by
  intro free fixed freeAtoms fixedAtoms freeDecode fixedDecode F G freeShapes fixedShapes sa member n inV inPiece
  rcases List.mem_append.mp member with freeMember | fixedMember
  · obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp freeMember
    obtain ⟨a, member, equal⟩ := Finset.mem_image.mp inPiece
    have nativeRegion : a ∈ Finset.univ.filter (fun a => freeDecode a ∈ V) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rwa [equal]
    exact q1215_actual_free_singleton_replay data wf regular Sᶜ old.1 old.2
      (F.piece_subset old oldMember) (freeShapes old oldMember a nativeRegion member)
  · obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp fixedMember
    obtain ⟨a, member, equal⟩ := Finset.mem_image.mp inPiece
    have nativeRegion : a ∈ Finset.univ.filter (fun a => fixedDecode a ∈ V) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rwa [equal]
    exact q1215_actual_fixed_singleton_replay data wf regular S old.1 old.2
      (G.piece_subset old oldMember) (fixedShapes old oldMember a nativeRegion member)

end Boltzmann.HardSphere
