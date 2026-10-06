module

public import Boltzmann.Molecule.Cutting.Prop1218MainudTripleCrossingCharge
public import Boltzmann.Molecule.Cutting.Prop1218LowerLayerNormalization

/-!
# Original crossing charge of each actual lower repair macro

Read the recorded pair or priority-respecting triple without selecting a
new run. An adjacent pair meets at most three original crossings; a triple
meets at most four by accounting for both internal adjacencies. The same
literal macro contains exactly one 33 piece, proved in its actual states.
This local charge does not settle the original global five/one ledger.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The actual lower repair macro loses at most four original crossing
identities per actual 33 piece; the pair subcase has the sharper bound three. -/
theorem p1218_lowerLayer_repairStep_crossing_charge
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments) (top : M.AtomsHaveTwoTopPorts)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {E : Finset M.Edge} (connections : ∀ e ∈ E, M.proposition1217IsUDConnection U e)
    {S L T K : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (carrier : L ⊆ S) (lower : L ⊆ U.lower)
    (step : M.proposition1218LowerLayerRepairStep S L steps T K) :
    ((L \ K).biUnion (M.proposition1218UDConnectionsThrough E)).card ≤
      4 * steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) := by
  classical
  have cutBound (A : Finset M.Atom) :
      ((L \ (L \ A)).biUnion (M.proposition1218UDConnectionsThrough E)).card ≤
        (A.biUnion (M.proposition1218UDConnectionsThrough E)).card := by
    apply Finset.card_le_card
    intro e member
    obtain ⟨a, removed, through⟩ := Finset.mem_biUnion.mp member
    have selected : a ∈ A := by
      by_contra absent
      exact (Finset.mem_sdiff.mp removed).2
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp removed).1, absent⟩)
    exact Finset.mem_biUnion.mpr ⟨a, selected, through⟩
  cases step with
  | @pair a b segment marked witness minimal =>
      obtain ⟨ha, hb, _distinct, adjacent, aThree, bThree⟩ := marked
      have count : ([(S, {a, b})].countP fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) = 1 := by
        simp [p1218_pieceIsThirtyThree_of_ovAdjacent path regular adjacent aThree bThree]
      have union := p1218_lower_adjacent_crossing_union_card_le_three path top noReverse
        connections (lower ha) (lower hb) adjacent
      have bound := cutBound ({a, b} : Finset M.Atom)
      simp only [Finset.biUnion_insert, Finset.singleton_biUnion] at bound
      rw [count]
      omega
  | @triple a b c noPair ha hb hc distinct first last aThree bFour cThree =>
      have ba : b ≠ a := by intro equal; rw [equal] at bFour; omega
      have unrelated : ¬ M.proposition1218OvAdjacentIn S a c :=
        fun edge => distinct (noPair a ha c hc aThree cThree edge)
      have alive : c ∈ L \ {a} := Finset.mem_sdiff.mpr ⟨hc, by simpa using distinct.symm⟩
      have outside : c ∉ M.proposition1218StageTwoOvBoundary S L {a} := by
        intro boundary
        obtain ⟨_, x, singleton, near⟩ := (p1218_mem_stageTwoOvBoundary S L {a} c).mp boundary
        exact unrelated (((Finset.mem_singleton.mp singleton) ▸ near).symm)
      have cDegree := p1218_boundary_degree_eq_of_not_mem path regular carrier alive outside
      have bDrop := M.degreeIn_erase_of_ovAdjacentIn path acyclic regular noTwo
        (carrier hb) ba first.symm
      rw [← Finset.sdiff_singleton_eq_erase, bFour] at bDrop
      have bThree : M.degreeIn (S \ {a}) b = 3 := by omega
      have pair := p1218_pieceIsThirtyThree_of_ovAdjacent path regular
        (p1218_ovAdjacent_sdiff_singleton_of_unrelated path last distinct unrelated)
        bThree (cDegree.trans cThree)
      have notPair : ¬ M.PieceIsThirtyThree S {a} := by
        intro shape
        have two := M.card_eq_two_of_pieceIsThirtyThree shape
        have one : ({a} : Finset M.Atom).card = 1 := Finset.card_singleton a
        omega
      have count : ([(S, {a}), (S \ {a}, {b, c})].countP
          fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) = 1 := by simp [notPair, pair]
      have triple := p1218_lower_triple_crossing_union_card_le_four path top noReverse
        connections (lower ha) (lower hb) (lower hc) distinct unrelated first last
      have bound := cutBound ({a, b, c} : Finset M.Atom)
      simp only [Finset.biUnion_insert, Finset.singleton_biUnion,
        ← Finset.union_assoc] at bound
      rw [count]
      omega

end Boltzmann.Molecule.RawIncidence
