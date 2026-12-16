module

public import Boltzmann.Molecule.Cutting.Section15ARepairNativeClassification

/-!
# Actual native A-repair block on a physical profile-cell support

Source: Lemma 12.6, Definition 9.4 and Proposition 15.1. This wraps the
constructed original-atom cut list, not an assumed good output. The same
current molecule, original reader, native origin and complete prior list
are retained. Current NoTwo/no-empty and reader/layer/time-cover laws are
explicit execution invariants; they are not new external inputs claiming
the final proposition. Physical parent-time order is needed only on the
chosen support contained in the combined cell.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- Construct the source A-block with native one-component classification,
its literal original cuts and preserved prior original-time coverage.
The optional second output is the actual fixed Two, not a discarded
remainder or an atom-only replacement. -/
theorem section15CombinedCell_exists_native_A_block (source : MoleculeData)
    (sourceWF : source.WellFormed) (allC : source.IsCMolecule)
    (full : source.incidence.IsFull)
    (orientation : source.incidence.BondOrientationWellFormed)
    (profile : source.incidence.Section15CombinedProfile orientation)
    (notPrimitive : ¬ source.Section15StrongProfileHasPrimitive sourceWF orientation profile.1)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (contained : support ⊆ source.incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, source.incidence.Parent a b → z.2 b ≤ z.2 a)
    {prior : List (Section15NativeOutput source d)} {S A : Finset source.incidence.Atom}
    (cover : source.incidence.Section15NativePriorTimeCover d (prior.map Sigma.fst) S)
    {current : MoleculeData} (wf : current.WellFormed)
    (noTwo : current.incidence.NoTwoOvSegments)
    (noEmpty : current.incidence.emptyEndEdges = ∅)
    (stateMap : (source.incidence.toyRefinementPiece S S).ToyCutIncidenceMap current.incidence)
    (reader : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d current.incidence)
    (origin : Section15NativeReadOrigin source d ⟨current, reader⟩)
    (hReader : ∀ (p : (source.incidence.toyRefinementPiece S S).Port)
      (z : Definition73AllEdgeRealAssociatedVariables d source.incidence),
      (reader z).1 (current.incidence.portEdge (stateMap.ports p)) =
        z.1 (source.incidence.portEdge (source.incidence.toyFreePortEquiv S p).val) ∧
      (reader z).2 (current.incidence.portAtom (stateMap.ports p)) =
        z.2 (source.incidence.portAtom (source.incidence.toyFreePortEquiv S p).val))
    (hLayer : ∀ a : (source.incidence.toyRefinementPiece S S).Atom,
      (current.layers.atomLayer (stateMap.atoms a)).val =
        (source.layers.atomLayer (source.incidence.toyFreeAtomEquiv S a).val).val)
    (inside : A ⊆ S) (shape : source.incidence.PieceIsThirtyThreeA S A) :
    ∃ internalCuts : List (Finset source.incidence.Atom), internalCuts.length ≤ 1 ∧
      (∀ cut ∈ internalCuts, cut ⊆ A) ∧
      Section15ARepairNativeClassified epsilon support prior
        (current.section15ARepairNativeOutputs wf
          (source.incidence.toyCutStateSelection S stateMap A)
          (internalCuts.map (source.incidence.toyCutStateSelection S stateMap))
          source d reader origin) ∧
      source.incidence.Section15NativePriorTimeCover d
        ((prior ++ current.section15ARepairNativeOutputs wf
          (source.incidence.toyCutStateSelection S stateMap A)
          (internalCuts.map (source.incidence.toyCutStateSelection S stateMap))
          source d reader origin).map Sigma.fst) (S \ A) := by
  obtain ⟨internalCuts, short, insideCuts, block, nextCover⟩ :=
    source.section15CombinedCell_exists_actual_A_block sourceWF allC full orientation profile
      notPrimitive d epsilon support contained ordered cover wf stateMap reader hReader hLayer inside shape
  have currentC : current.IsCMolecule :=
    stateMap.isCMolecule (source.incidence.toyRefinementPiece_isCMolecule allC S S)
  refine ⟨internalCuts, short, insideCuts,
    current.section15ARepairNativeOutputs_classified wf currentC noTwo noEmpty _ _
      source d reader origin epsilon support prior block, ?_⟩
  rw [List.map_append, current.section15ARepairNativeOutputs_forget]
  exact nextCover

end
end Boltzmann.Molecule.MoleculeData
