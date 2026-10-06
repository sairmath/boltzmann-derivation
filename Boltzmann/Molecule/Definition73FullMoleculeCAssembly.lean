module

public import Boltzmann.Molecule.Definition73AllODeletionAssembledTrajectory
public import Boltzmann.Molecule.ODeletionCanonicalConsequences

/-!
# Genuine C-molecule assemblies for full regular source molecules

Locked source: arXiv:2408.07818v3, Definitions 3.10--3.12 and the final
paragraph of Definition 3.17, printed pages 28--31; Definition 7.3 and
Remark 7.4, printed pages 64--65. Existing canonical site deletion proves
that every FULL well-formed molecule admits a complete actual all-O
deletion. Its constructed regular state and assembled trajectory are now
transported along that actual deletion, with no target existence or
phase/particle alignment supplied by the caller.

Any two certified terminal choices yield the SAME trajectory on the
original physical particle indices. This follows by comparison with the
actual source assembly, not by assuming covariance under a target
isomorphism. The explicit finite-count casts retain all original lines,
including empty ones, and the zero-step C-molecule case is included.

Fullness is used for existence because the current literal splice relation
does not cover fixed ends. Regularity and strict parent order suffice for
the trajectory statements; no positive diameter, dimension bound, atom-
time injectivity or nonnegative-clock assumption is added. These are
actual C-assembly existence/coherence results, NOT prescribed dynamics,
a shortened-prefix oracle, exceptional-set removal, a singular-measure
identity or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical
open scoped NNReal

noncomputable section

variable {data : MoleculeData} {d : ℕ}

/-- A full well-formed regular source has an actual C-molecule deletion
whose constructed state is regular for every genuine target presentation,
strictly ordered, and has exactly the original physical trajectory. -/
theorem exists_allODeletedCMolecule_regular_assembledTrajectory
    (hWF : data.WellFormed) (hfull : data.IsFull)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, data.incidence.Parent parent child →
      state.2 child < state.2 parent) :
    ∃ result : AllODeletedCMolecule data,
      result.target.IsCMolecule ∧
      (∀ targetPresentations : result.target.incidence.Definition73AtomBranchPresentationFamily,
        ∀ atom, result.deletion.definition73RealAssociatedStateTransport state ∈
          (targetPresentations atom).definition73RegularContactStateSet epsilon) ∧
      (∀ parent child, result.target.incidence.Parent parent child →
        (result.deletion.definition73RealAssociatedStateTransport state).2 child <
          (result.deletion.definition73RealAssociatedStateTransport state).2 parent) ∧
      (fun query particle ↦
        result.wellFormed.linePathWellFormed.definition73AssembledTrajectory
          (result.deletion.transportNormalizedLineLabeling labels)
          (result.deletion.definition73RealAssociatedStateTransport state).1
          (result.deletion.definition73RealAssociatedStateTransport state).2
          query (finCongr result.deletion.lineCount_eq particle)) =
        hWF.linePathWellFormed.definition73AssembledTrajectory labels state.1 state.2 := by
  obtain ⟨result⟩ := allODeletedCMolecule_nonempty_full data hWF hfull
  refine ⟨result, result.isCMolecule, ?_, ?_, ?_⟩
  · exact result.deletion.all_mem_regularContactStateSet_definition73RealAssociatedStateTransport
      presentations epsilon state hregular
  · exact result.deletion.strictParentOrder_definition73RealAssociatedStateTransport state horder
  · exact result.deletion.definition73AssembledTrajectory_eq
      labels presentations epsilon state hregular horder

/-- Any two actual terminal deletion choices have exactly the same physical
assembly after their explicit pullbacks to original particle indices. -/
theorem allODeletedCMolecule_assembledTrajectory_choice_independent
    (first second : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, data.incidence.Parent parent child →
      state.2 child < state.2 parent) :
    (fun query particle ↦
      first.wellFormed.linePathWellFormed.definition73AssembledTrajectory
        (first.deletion.transportNormalizedLineLabeling labels)
        (first.deletion.definition73RealAssociatedStateTransport state).1
        (first.deletion.definition73RealAssociatedStateTransport state).2
        query (finCongr first.deletion.lineCount_eq particle)) =
      (fun query particle ↦
        second.wellFormed.linePathWellFormed.definition73AssembledTrajectory
          (second.deletion.transportNormalizedLineLabeling labels)
          (second.deletion.definition73RealAssociatedStateTransport state).1
          (second.deletion.definition73RealAssociatedStateTransport state).2
          query (finCongr second.deletion.lineCount_eq particle)) :=
  (first.deletion.definition73AssembledTrajectory_eq
    labels presentations epsilon state hregular horder).trans
      (second.deletion.definition73AssembledTrajectory_eq
        labels presentations epsilon state hregular horder).symm

end

end Boltzmann.Molecule
