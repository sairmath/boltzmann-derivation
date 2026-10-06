module

public import Boltzmann.Molecule.Cutting.Prop1218MainudRepairCrossingCharge

/-!
# Original crossing charge along the recorded lower repair trace

Sum the actual pair/triple macro charges on their same chronological
states. Crossings through removed lower atoms are covered by the union
of successive losses, so repeated original edges are counted only once
in the final affected set. No new repair execution is selected.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The given actual lower repair trace affects at most four original
crossing identities per 33 piece in that same literal step list. -/
theorem p1218_lowerLayer_repairTrace_crossing_charge
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments) (top : M.AtomsHaveTwoTopPorts)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {E : Finset M.Edge} (connections : ∀ e ∈ E, M.proposition1217IsUDConnection U e)
    {hbond : M.BondOrientationWellFormed} {S L T K : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (carrier : L ⊆ S) (lower : L ⊆ U.lower)
    (trace : M.proposition1218LowerLayerRepairTrace hbond S L steps T K) :
    ((L \ K).biUnion (M.proposition1218UDConnectionsThrough E)).card ≤
      4 * steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) := by
  classical
  induction trace with
  | nil proper => simp
  | @cons S L mid midL T K head rest step tail ih =>
      have next : midL ⊆ mid ∧ midL ⊆ L := by
        cases step with
        | pair segment marked witness minimal =>
            exact ⟨fun _ member => Finset.mem_sdiff.mpr
              ⟨carrier (Finset.mem_sdiff.mp member).1, (Finset.mem_sdiff.mp member).2⟩,
              Finset.sdiff_subset⟩
        | triple noPair ha hb hc distinct first last aThree bFour cThree =>
            exact ⟨fun _ member => Finset.mem_sdiff.mpr
              ⟨carrier (Finset.mem_sdiff.mp member).1, (Finset.mem_sdiff.mp member).2⟩,
              Finset.sdiff_subset⟩
      have headBound := p1218_lowerLayer_repairStep_crossing_charge path acyclic regular noTwo top
        noReverse connections carrier lower step
      have restBound := ih next.1 (next.2.trans lower)
      have cover : (L \ K).biUnion (M.proposition1218UDConnectionsThrough E) ⊆
          (L \ midL).biUnion (M.proposition1218UDConnectionsThrough E) ∪
            (midL \ K).biUnion (M.proposition1218UDConnectionsThrough E) := by
        intro e member
        obtain ⟨a, removed, through⟩ := Finset.mem_biUnion.mp member
        by_cases present : a ∈ midL
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨a, Finset.mem_sdiff.mpr ⟨present, (Finset.mem_sdiff.mp removed).2⟩, through⟩)
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨a, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp removed).1, present⟩, through⟩)
      have bound := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
      rw [List.countP_append]
      omega

end Boltzmann.Molecule.RawIncidence
