module

public import Boltzmann.Molecule.Cutting.ToyCutModelIIInitial
public import Boltzmann.Molecule.Cutting.ToyCutModelIILower
public import Boltzmann.Molecule.Cutting.ToyCutModelIIUpper

/-!
# Both actual branches of the supplied Model II cutting sequence

Locked source: Proposition 11.19, printed pages 116--119. The whole lower
layer D is cut as free once. DOWN runs on that actual free output; 3COMPUP
runs on the actual fixed upper output saved by the same cut. The original
free-piece and upper-state maps identify the corresponding atoms and ports.

For every supplied pair of complete runs and their position-preserving
encodings, the actual elementary outputs are concatenated in source order,
lower then upper. Their shape counts are transferred from those same runs:
one Four, and exactly the upper trace's ThirtyThree count, which is at least
the original number of components of X divided by ten. This file selects
no new run and assumes no well-formedness certificate for an output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The actual free lower branch and saved fixed upper branch of one cut
realize Proposition 11.19 for the supplied complete traces. Every output
is matched before counting, and the original upper counter is retained. -/
theorem toyCutModelII_actual (data : MoleculeData) (hdata : data.WellFormed)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ} {c : ℚ}
    (hmodel : data.incidence.ToyModelII orientation U D rho c) :
    let M := data.incidence
    let F := M.toyFreePiece D
    let L := data.toyCutOutput hdata D true
    let H := data.toyCutOutput hdata D false
    let hL := data.toyCutOutput_wellFormed hdata D true
    let hH := data.toyCutOutput_wellFormed hdata D false
    let lowerMap := data.toyCutInitialFreeStateMap hdata hmodel.1.cMolecule D
    let upperMap := data.toyCutModelIIUpperStateMap hdata hmodel.1
    ∀ {lowerFin : F.toyReverse.UpState}
      {lowerSteps : List (F.toyReverse.UpState × Finset F.Atom)}
      {lowerOps : List (RawIncidence.ToyMainAction F)}
      {upperFin : RawIncidence.ToyThreeCompState M}
      {upperSteps : List (RawIncidence.ToyThreeCompState M × Finset M.Atom)}
      {upperOps : List (RawIncidence.ToyMainAction M)}
      (_lowerRun : F.ToyDownRun F.toyReverse.initialUpState lowerSteps lowerFin)
      (_lowerPaired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) lowerSteps lowerOps)
      (_lowerEnd : lowerFin.remaining = ∅)
      (_upperRun : M.ToyThreeCompRun (M.toyThreeCompInitial U) upperSteps upperFin)
      (_upperPaired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) upperSteps upperOps)
      (_upperEnd : upperFin.up.remaining = ∅),
      let lowerActual := F.toyCutMainActions (M.toyFreePiece_isCMolecule hmodel.1.cMolecule D)
        Finset.univ L hL lowerMap lowerOps
      let upperActual := M.toyCutMainActions hmodel.1.cMolecule U H hH upperMap upperOps
      (∀ output ∈ lowerActual.outputs ++ upperActual.outputs, output.WellFormed ∧
        output.incidence.PieceIsElementary Finset.univ Finset.univ) ∧
      ((lowerActual.outputs ++ upperActual.outputs).filter fun output => decide
        (output.incidence.PieceIsFour Finset.univ Finset.univ)).length = 1 ∧
      ((lowerActual.outputs ++ upperActual.outputs).filter fun output => decide
        (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length =
          M.toyUpCount M.PieceIsThirtyThree (upperSteps.map fun e => (e.1.up, e.2)) ∧
      (M.bondComponentNumber (M.toyX orientation U D) : ℚ) / 10 ≤
        (((lowerActual.outputs ++ upperActual.outputs).filter fun output => decide
          (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length : ℚ) := by
  dsimp only
  intro lowerFin lowerSteps lowerOps upperFin upperSteps upperOps
    lowerRun lowerPaired lowerEnd upperRun upperPaired upperEnd
  have lower := data.incidence.toyCutModelII_lower_actual hdata.linePathWellFormed
    hdata.parentAcyclic hdata.atomsHaveTwoTopPorts hdata.atomsHaveTwoBottomPorts
    hmodel.1 lowerRun lowerPaired lowerEnd (data.toyCutOutput hdata D true)
    (data.toyCutOutput_wellFormed hdata D true)
    (data.toyCutInitialFreeStateMap hdata hmodel.1.cMolecule D)
  have upper := data.incidence.toyCutModelII_upper_actual hdata.linePathWellFormed
    hdata.parentAcyclic hdata.atomsHaveTwoTopPorts hdata.atomsHaveTwoBottomPorts
    hmodel upperRun upperPaired upperEnd (data.toyCutOutput hdata D false)
    (data.toyCutOutput_wellFormed hdata D false)
    (data.toyCutModelIIUpperStateMap hdata hmodel.1)
  obtain ⟨lowerOutputs, lowerFour, lowerThirtyThree⟩ := lower
  obtain ⟨upperOutputs, upperFour, upperThirtyThree, upperGain⟩ := upper
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro output member
    rcases List.mem_append.mp member with hlower | hupper
    · have h := lowerOutputs output hlower
      exact ⟨h.1, h.2.1⟩
    · exact upperOutputs output hupper
  · rw [List.filter_append, List.length_append, lowerFour, upperFour]
  · rw [List.filter_append, List.length_append, lowerThirtyThree, upperThirtyThree]
    exact Nat.zero_add _
  · rw [List.filter_append, List.length_append, lowerThirtyThree, Nat.zero_add]
    exact upperGain

end
end Boltzmann.Molecule.MoleculeData
