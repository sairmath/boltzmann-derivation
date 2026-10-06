module

public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakCountsActual
public import Boltzmann.Molecule.Cutting.Section15OptionOneChronologyOriginal
public import Boltzmann.Molecule.Cutting.Section15Select2MacroForest

/-!
# Option 1: original-base rank and exception bounds for the actual free macro

Locked source: arXiv:2408.07818v3, Proposition 15.10(1), pages 184--185.
This specializes the recorded UP accounting to the genuine free output
selected from the original full molecule. The exceptional atoms and all
cut ranks are decoded by the already constructed original-atom equivalence;
the bound uses the literal original induced multigraph rank of `A`.
No physical-goodness or output-profile assumption is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Exact induced-bond graph transport gives ordinary connectedness of
the actual free macro as well as the ov-connectedness used by UP. -/
theorem section15OptionOne_macro_preconnected
    (S : Finset M.Atom) {data : MoleculeData}
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (wf : data.WellFormed)
    (A : Finset M.Atom) (inside : A ⊆ S) (orientation : M.BondOrientationWellFormed)
    (connected : (M.bondSimpleGraph A).Preconnected) :
    ((M.section15Select2Macro S stateMap wf A).incidence.bondSimpleGraph Finset.univ).Preconnected := by
  let N := (M.section15Select2Macro S stateMap wf A).incidence
  let hN := M.section15Select2MacroOrientation S stateMap wf A
  let iso := M.section15Select2MacroBondGraphIso S stateMap path allC wf A inside orientation
  intro a b
  have original := (M.bondSimpleGraph_reachable_iff A _ _).mp
    (connected (iso.vertexEquiv a.val) (iso.vertexEquiv b.val))
  have back := iso.sameComponent_symm_map
    ((M.inducedBondMultigraph_sameComponent_iff orientation A _ _).mpr original)
  have same : (N.atomBondMultigraph hN).SameComponent a.val b.val := by
    simpa only [Equiv.symm_apply_apply] using back
  exact (N.bondSimpleGraph_reachable_iff Finset.univ a b).mpr
    (N.section15AtomBondMultigraph_sameComponent hN same)

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- The exact actual central-UP two-plus-A count is the original rank
`rho(A)`, not a rank of a surrogate carrier supplied as an assumption. -/
theorem section15OptionOne_macro_actual_two_add_a_count (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments) (orientation : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom) (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (nonempty : A.Nonempty) :
    let M := data.incidence
    let free := M.section15Select2Macro Finset.univ M.toyCutInitialStateMap wf A
    let freeWF := M.section15Select2Macro_wellFormed Finset.univ M.toyCutInitialStateMap wf A
    let freeC := M.section15Select2Macro_isCMolecule Finset.univ M.toyCutInitialStateMap
      wf.linePathWellFormed allC wf A (Finset.subset_univ A)
    (section15ActualOutputCount (fun R => R.PieceIsTwo Finset.univ Finset.univ)
      (free.section15ActualSweep freeWF freeC .up).outputs : ℤ) +
      section15ActualOutputCount (fun R => R.PieceIsThirtyThreeA Finset.univ Finset.univ)
        (free.section15ActualSweep freeWF freeC .up).outputs = M.recollisionNumber orientation A := by
  let M := data.incidence
  let map := M.toyCutInitialStateMap
  let free := M.section15Select2Macro Finset.univ map wf A
  let freeWF := M.section15Select2Macro_wellFormed Finset.univ map wf A
  let freeC := M.section15Select2Macro_isCMolecule Finset.univ map wf.linePathWellFormed
    allC wf A (Finset.subset_univ A)
  let decoder := M.section15Select2MacroAtomEquiv Finset.univ map wf.linePathWellFormed
    allC wf A (Finset.subset_univ A)
  have freeNonempty : (Finset.univ : Finset free.incidence.Atom).Nonempty := by
    obtain ⟨a, member⟩ := nonempty
    exact ⟨decoder.symm ⟨a, member⟩, Finset.mem_univ _⟩
  have freeConnected := M.section15OptionOne_macro_preconnected Finset.univ map wf.linePathWellFormed
    allC wf A (Finset.subset_univ A) orientation connected
  have count := free.section15OptionOne_actual_two_add_a_count freeWF freeC
    (data.toyCutOutput_noTwoOvSegments wf allC noTwo _ true)
    (data.section15OptionOne_free_full wf full _) freeConnected freeNonempty
  exact count.trans (M.section15Select2Macro_recollisionNumber Finset.univ map wf.linePathWellFormed
    allC wf A (Finset.subset_univ A) orientation)

/-- Every complete chosen run of that same actual macro has at most
`2 rho(A)+1` exceptional original atoms, with no source/actual count premise. -/
theorem section15OptionOne_macro_original_exceptional_card (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments) (orientation : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom) (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (nonempty : A.Nonempty) :
    let M := data.incidence
    let free := M.section15Select2Macro Finset.univ M.toyCutInitialStateMap wf A
    let decoder := M.section15Select2MacroAtomEquiv Finset.univ M.toyCutInitialStateMap
      wf.linePathWellFormed allC wf A (Finset.subset_univ A)
    ∀ (fin : UpState free.incidence) (steps : List (UpState free.incidence × Finset free.incidence.Atom)),
      free.incidence.ToyUpRun free.incidence.initialUpState steps fin → fin.remaining = ∅ →
      ((section15OptionOneDecodeSet decoder
        (free.incidence.section15OptionOneExceptionalAtoms steps)).card : ℤ) ≤
          2 * M.recollisionNumber orientation A + 1 := by
  let M := data.incidence
  let map := M.toyCutInitialStateMap
  let free := M.section15Select2Macro Finset.univ map wf A
  let freeWF := M.section15Select2Macro_wellFormed Finset.univ map wf A
  let freeC := M.section15Select2Macro_isCMolecule Finset.univ map wf.linePathWellFormed
    allC wf A (Finset.subset_univ A)
  let decoder := M.section15Select2MacroAtomEquiv Finset.univ map wf.linePathWellFormed
    allC wf A (Finset.subset_univ A)
  dsimp only
  intro fin steps run done
  have freeNonempty : (Finset.univ : Finset free.incidence.Atom).Nonempty := by
    obtain ⟨a, member⟩ := nonempty
    exact ⟨decoder.symm ⟨a, member⟩, Finset.mem_univ _⟩
  have freeConnected := M.section15OptionOne_macro_preconnected Finset.univ map wf.linePathWellFormed
    allC wf A (Finset.subset_univ A) orientation connected
  have bound := run.section15_exceptional_card_le_rank freeWF.linePathWellFormed freeWF.parentAcyclic
    freeC freeWF.atomsHaveTwoTopPorts freeWF.atomsHaveTwoBottomPorts
    (data.toyCutOutput_noTwoOvSegments wf allC noTwo _ true)
    (data.section15OptionOne_free_full wf full _) freeConnected freeNonempty done
  rw [section15OptionOneDecodeSet_card]
  exact bound.trans_eq (congrArg (fun rank : ℤ => 2 * rank + 1)
    (M.section15Select2Macro_recollisionNumber Finset.univ map wf.linePathWellFormed
      allC wf A (Finset.subset_univ A) orientation))

end
end Boltzmann.Molecule.MoleculeData
