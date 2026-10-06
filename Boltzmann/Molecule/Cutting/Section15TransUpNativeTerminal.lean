module

public import Boltzmann.Molecule.Cutting.Section15TransUpNativeEndpoint
public import Boltzmann.Molecule.Cutting.Section15TransUpProposition156
public import Boltzmann.Molecule.Cutting.Section15OptionOneNativeInventoryTree
public import Boltzmann.Molecule.Cutting.Section15ResidualExecutions
public import Boltzmann.Molecule.Cutting.Section15ResidualMacros

/-!
# Actual terminal leaves for native TRANSUP

Source: arXiv:2408.07818v3, Definition 15.5 and Proposition 15.6.
The continuation is the genuine free lower DOWN macro followed by UP on
the saved fixed remainder. All retained inner and final residual leaves
remain in Definition 8.16 order. The permutation below is used only for
membership, never for earlier-time witnesses. Every nonempty component
leaf is elementary and has none of the Four, B or 44 shapes; residual
leaves have genuinely empty component carriers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Native terminal membership on the literal macro tree, including all
retained component-empty residuals. -/
theorem section15TransUp_native_terminal_leaves
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed)
    (connected : (M.bondSimpleGraph Finset.univ).Preconnected)
    {A S : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (attached : ∀ a : M.AtomIn w.minus, ∃ b : M.AtomIn w.minus, ∃ c ∈ A,
      M.SameBondComponentWithin w.minus a b ∧ M.Parent c b.1)
    (nonempty : A.Nonempty) (finished : A ∩ S = ∅)
    (noTop : M.NoCTopFixedEndIn S (S ∩ w.plus))
    (noBottom : M.NoCBottomFixedEndIn S (S ∩ w.minus))
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (noTwo : data.incidence.NoTwoOvSegments) (noEmpty : data.incidence.emptyEndEdges = ∅)
    (d : ℕ) (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    ∀ leaf ∈ (M.section15NativeMacroFinishTree allC S data wf stateMap
        [(w.minus, .down)] .up M d reader).leaves,
      (leaf.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        ¬ leaf.1.incidence.PieceIsFour Finset.univ Finset.univ ∧
        ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
        ¬ leaf.1.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∨
      IsEmpty leaf.1.incidence.MoleculeComponent := by
  let reads := M.section15MacroFinishReaders allC S data wf stateMap
    [(w.minus, .down)] .up M d reader
  have shapes := M.section15TransUp_terminal_outputs path acyclic allC top bottom orientation
    connected w attached nonempty finished noBottom noTop data wf stateMap noTwo
  have residuals := M.section15Residual_macros_finish allC S data wf stateMap
    [(w.minus, .down)] .up (Or.inl noEmpty)
  have forget := M.section15MacroFinishReaders_forget allC S data wf stateMap
    [(w.minus, .down)] .up M d reader
  have outputs := congrArg Prod.fst forget
  have inner := congrArg (fun fields => fields.2.1) forget
  have last := congrArg (fun fields => fields.2.2) forget
  change reads.outputs.map Sigma.fst = _ at outputs
  change reads.sweepRemainders.map Sigma.fst = _ at inner
  change reads.remainder.1 = _ at last
  dsimp only [Section15MacroSweepResult.dataFields] at outputs inner last
  intro leaf member
  have accounting := M.section15NativeMacroFinishTree_leaves_perm allC S data wf stateMap
    [(w.minus, .down)] .up M d reader
  have member' : leaf ∈ reads.outputs ++ reads.sweepRemainders ++ [reads.remainder] :=
    accounting.mem_iff.mp member
  rcases List.mem_append.mp member' with member' | final
  · rcases List.mem_append.mp member' with emitted | retained
    · apply Or.inl
      apply shapes leaf.1
      rw [← outputs]
      exact List.mem_map.mpr ⟨leaf, emitted, rfl⟩
    · apply Or.inr
      apply residuals.1 leaf.1
      rw [← inner]
      exact List.mem_map.mpr ⟨leaf, retained, rfl⟩
  · have equal := List.mem_singleton.mp final
    exact Or.inr (by rw [equal, last]; exact residuals.2)

end
end Boltzmann.Molecule.RawIncidence
