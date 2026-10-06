module

public import Boltzmann.HardSphere.Proposition72ActualAdjacentLayerMatching
public import Boltzmann.HardSphere.Proposition72FixedCodeCoordinates

/-!
# Full matching graphs in common code-dependent line coordinates

Read every matched pair, not merely the two selected subsets. The graph
retains the full bijection including the empty matching, and its cardinal
is the original crossing count. Its ambient choice carrier consists of ALL
pair subsets of that cardinality. The existing polynomial estimate holds
on this carrier, while equality of two actual graphs proves the forward
matching square through the common line coordinates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

/-- Every original matched pair, expressed in common line coordinates. -/
def proposition72MatchingGraph {α β γ δ : Type*} {P : Finset α} {Q : Finset β} {s : ℕ}
    (matching : Proposition72MatchingChoice P Q s) (left : α ≃ γ) (right : β ≃ δ) :
    Finset (γ × δ) :=
  Finset.univ.image (fun input : matching.1.1 =>
    (left input.1, right (matching.2.2 input).1))

/-- The graph retains exactly the original number of matches. -/
theorem proposition72MatchingGraph_card {α β γ δ : Type*} {P : Finset α} {Q : Finset β} {s : ℕ}
    (matching : Proposition72MatchingChoice P Q s) (left : α ≃ γ) (right : β ≃ δ) :
    (proposition72MatchingGraph matching left right).card = s := by
  rw [proposition72MatchingGraph, Finset.card_image_of_injective]
  · simpa only [Finset.card_univ, Fintype.card_coe] using
      (Finset.mem_powersetCard.mp matching.1.2).2
  · intro first second same
    exact Subtype.ext (left.injective (congrArg Prod.fst same))

/-- Every actual pair is present with the exact two original identities. -/
theorem proposition72MatchingGraph_pair_mem
    {α β γ δ : Type*} {P : Finset α} {Q : Finset β} {s : ℕ}
    (matching : Proposition72MatchingChoice P Q s) (left : α ≃ γ) (right : β ≃ δ)
    (input : matching.1.1) :
    (left input.1, right (matching.2.2 input).1) ∈ proposition72MatchingGraph matching left right :=
  Finset.mem_image.mpr ⟨input, Finset.mem_univ _, rfl⟩

/-- Equality of actual graph codes supplies the forward matching square;
no matching compatibility is assumed. -/
theorem proposition72MatchingGraph_square_of_eq
    {α β α' β' γ δ : Type*} {P : Finset α} {Q : Finset β}
    {P' : Finset α'} {Q' : Finset β'} {s t : ℕ}
    (source : Proposition72MatchingChoice P Q s) (target : Proposition72MatchingChoice P' Q' t)
    (sourceLeft : α ≃ γ) (sourceRight : β ≃ δ)
    (targetLeft : α' ≃ γ) (targetRight : β' ≃ δ)
    (same : proposition72MatchingGraph source sourceLeft sourceRight =
      proposition72MatchingGraph target targetLeft targetRight)
    (first : source.1.1) (second : target.1.1)
    (sameInput : sourceLeft first.1 = targetLeft second.1) :
    sourceRight (source.2.2 first).1 = targetRight (target.2.2 second).1 := by
  have member := proposition72MatchingGraph_pair_mem source sourceLeft sourceRight first
  rw [same] at member
  obtain ⟨other, _, pair⟩ := Finset.mem_image.mp member
  have inputs : other = second :=
    Subtype.ext (targetLeft.injective ((congrArg Prod.fst pair).trans sameInput))
  subst other
  exact (congrArg Prod.snd pair).symm

/-- All pair subsets of prescribed cardinality in the common finite line
carriers; invalid matching graphs are allowed only to enlarge the bound. -/
abbrev Proposition72MatchingGraphChoices (γ δ : Type*) [Fintype γ] [Fintype δ] (s : ℕ) :=
  {graph : Finset (γ × δ) // graph ∈ (Finset.univ : Finset (γ × δ)).powersetCard s}

/-- The entire ambient graph carrier satisfies the same power bound,
including zero-line and zero-match cases. -/
theorem proposition72MatchingGraphChoices_card_le
    (γ δ : Type*) [Fintype γ] [Fintype δ] (s : ℕ) :
    Nat.card (Proposition72MatchingGraphChoices γ δ s) ≤
      (Fintype.card γ * Fintype.card δ) ^ s := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_prod]
  exact Nat.choose_le_pow _ _

/-- The graph read from the actual adjacent-cut matching, on the fixed
incidence-code line coordinates of its two actual cuts. -/
def proposition72ActualCutMatchingGraph (M : LabeledMolecule)
    (previous current : AtomLayer M.data.layers.bounds)
    (adjacent : previous.1 + 1 = current.1) :
    Proposition72MatchingGraphChoices
      (proposition72ActualCutPresentation M previous).realizedCode.Line
      (proposition72ActualCutPresentation M current).realizedCode.Line
      (M.data.layers.linesCrossingAt previous).card :=
  ⟨proposition72MatchingGraph
      (proposition72ActualAdjacentLayerMatching M.data previous current adjacent)
      (proposition72ActualCutPresentation M previous).inCodeFiber.lines
      (proposition72ActualCutPresentation M current).inCodeFiber.lines,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      proposition72MatchingGraph_card _ _ _⟩⟩

end
end Boltzmann.HardSphere
