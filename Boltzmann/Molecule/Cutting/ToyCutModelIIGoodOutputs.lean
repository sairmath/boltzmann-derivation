module

public import Boltzmann.Molecule.Cutting.ToyCutModelIIInitial
public import Boltzmann.Molecule.Cutting.ToyCutModelIILower
public import Boltzmann.Molecule.Cutting.ToyCutModelIIUpper
public import Boltzmann.Molecule.Cutting.ToyCutThreeCompGoodOutputs

/-!
# Good actual outputs of the supplied Model II branches

The lower DOWN branch and upper 3COMPUP branch start from the free and
saved fixed outputs of the same original cut D. Their readers both have
the original molecule as source, and every support is the literal image
of the same original support through the complete sequence of readers.

The supplied lower run has no thirty-three output pointwise. On the saved
upper branch, original uniform goodness transfers through each actual
cut and cleanup action. These facts give the exact good-output count of
the same supplied upper run, and its component bound from Proposition
11.19. No inverse reader from the raw lower free piece is required.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Both actual branches of the one Model II cut retain the original
support through their readers. Every thirty-three output is good, and the
good count equals the supplied upper trace's original thirty-three count. -/
theorem toyCutModelII_actual_good_outputs (data : MoleculeData) (hdata : data.WellFormed)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ} {c : ℚ}
    (hmodel : data.incidence.ToyModelII orientation U D rho c)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support) :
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
      let lowerOutputs := (F.toyCutMainActionsReaders
        (M.toyFreePiece_isCMolecule hmodel.1.cMolecule D)
        Finset.univ L hL lowerMap lowerOps M d
        (data.toyCutOutputReader hdata D true d)).1
      let upperOutputs := (M.toyCutMainActionsReaders hmodel.1.cMolecule
        U H hH upperMap upperOps M d
        (data.toyCutOutputReader hdata D false d)).1
      let outputs := lowerOutputs ++ upperOutputs
      (∀ output ∈ outputs,
        output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
        output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ) ∧
      (outputs.filter fun output => decide
        (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ)).length =
        M.toyUpCount M.PieceIsThirtyThree (upperSteps.map fun e => (e.1.up, e.2)) ∧
      (M.bondComponentNumber (M.toyX orientation U D) : ℚ) / 10 ≤
        ((outputs.filter fun output => decide
          (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
            (output.2 '' support) Finset.univ Finset.univ)).length : ℚ) := by
  dsimp only
  intro lowerFin lowerSteps lowerOps upperFin upperSteps upperOps
    lowerRun lowerPaired lowerEnd upperRun upperPaired upperEnd
  let M := data.incidence
  let F := M.toyFreePiece D
  have fc : F.IsCMolecule := M.toyFreePiece_isCMolecule hmodel.1.cMolecule D
  let L := data.toyCutOutput hdata D true
  let H := data.toyCutOutput hdata D false
  let hL := data.toyCutOutput_wellFormed hdata D true
  let hH := data.toyCutOutput_wellFormed hdata D false
  let lowerMap := data.toyCutInitialFreeStateMap hdata hmodel.1.cMolecule D
  let upperMap := data.toyCutModelIIUpperStateMap hdata hmodel.1
  let lowerOutputs := (F.toyCutMainActionsReaders fc Finset.univ
    L hL lowerMap lowerOps M d (data.toyCutOutputReader hdata D true d)).1
  let upperOutputs := (M.toyCutMainActionsReaders hmodel.1.cMolecule U
    H hH upperMap upperOps M d (data.toyCutOutputReader hdata D false d)).1
  let isGood := fun output : ToyCutReadOutput M d => decide
    (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
      (output.2 '' support) Finset.univ Finset.univ)
  have lower := M.toyCutModelII_lower_actual hdata.linePathWellFormed
    hdata.parentAcyclic hdata.atomsHaveTwoTopPorts hdata.atomsHaveTwoBottomPorts
    hmodel.1 lowerRun lowerPaired lowerEnd L hL lowerMap
  have lowerForget := congrArg Prod.fst (F.toyCutMainActionsReaders_forget fc
    Finset.univ L hL lowerMap lowerOps M d (data.toyCutOutputReader hdata D true d))
  dsimp only at lowerForget
  have lowerNoThirtyThree : ∀ output ∈ lowerOutputs,
      ¬ output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ := by
    intro output member
    have actualMember : output.1 ∈
        (F.toyCutMainActions fc Finset.univ L hL lowerMap lowerOps).outputs := by
      rw [← lowerForget]
      exact List.mem_map.mpr ⟨output, member, rfl⟩
    exact (lower.1 output.1 actualMember).2.2
  have lowerFilter : lowerOutputs.filter isGood = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro output member hg
    have good : output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ := of_decide_eq_true hg
    exact lowerNoThirtyThree output member good.pieceIsThirtyThree
  have upperGood := upperRun.toyCut_actual_good_outputs
    hdata.linePathWellFormed hmodel.1.cMolecule upperPaired (Finset.empty_subset _)
    H hH upperMap data.layers d (data.toyCutOutputReader hdata D false d)
    (data.toyCutModelIIUpperStateMap_reader_port hdata hmodel.1 d)
    (data.toyCutModelIIUpperStateMap_atomLayer hdata hmodel.1)
    epsilon support hgood
  have upper := M.toyCutModelII_upper_actual hdata.linePathWellFormed
    hdata.parentAcyclic hdata.atomsHaveTwoTopPorts hdata.atomsHaveTwoBottomPorts
    hmodel upperRun upperPaired upperEnd H hH upperMap
  have count : ((lowerOutputs ++ upperOutputs).filter isGood).length =
      M.toyUpCount M.PieceIsThirtyThree (upperSteps.map fun e => (e.1.up, e.2)) := by
    rw [List.filter_append, lowerFilter, List.nil_append]
    exact upperGood.2
  refine ⟨?_, count, ?_⟩
  · intro output member shape
    rcases List.mem_append.mp member with hlower | hupper
    · exact (lowerNoThirtyThree output hlower shape).elim
    · exact upperGood.1 output hupper shape
  · change (M.bondComponentNumber (M.toyX orientation U D) : ℚ) / 10 ≤
        (((lowerOutputs ++ upperOutputs).filter isGood).length : ℚ)
    rw [count, ← upper.2.2.1]
    exact upper.2.2.2

end
end Boltzmann.Molecule.MoleculeData
