module

public import Boltzmann.Molecule.Cutting.Definition94

/-!
# Actual cluster good counts survive further support restrictions

Choice 2 reads each native cluster on an image of original contact states
and later intersects all cluster subcases. Definition 9.4 witnesses remain
valid under these restrictions, with the same earlier component list.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

private theorem good_restrict {M : RawIncidence} {d : ℕ} (epsilon : ℝ)
    {small large : Set (Definition94Variables d M)} (subset : small ⊆ large)
    (links : InitialLinkData M) (layers : LayerData M)
    (earlier : M.CutMolecule) (X : M.CutComponent)
    (good : (GoodnessContext.mk epsilon large links layers).IsGood earlier X) :
    (GoodnessContext.mk epsilon small links layers).IsGood earlier X := by
  have restrict {P : Definition94Variables d M → Prop}
      (h : ∀ z ∈ large, P z) : ∀ z ∈ small, P z := fun z hz => h z (subset hz)
  rcases good with three | pairA | pairB | pair44 | four
  · left
    obtain ⟨shape, n, atoms, fixed, fixedForm, owner, witness⟩ := three
    refine ⟨shape, n, atoms, fixed, fixedForm, owner, ?_⟩
    rcases witness with ⟨n', e', prior, close⟩ | ⟨ei, ej, ends, close⟩
    · left; refine ⟨n', e', prior, ?_⟩
      rcases close with time | ⟨e, free, atN, nonserial, near | linked⟩
      · exact Or.inl (restrict time)
      · exact Or.inr ⟨e, free, atN, nonserial, Or.inl (restrict near)⟩
      · exact Or.inr ⟨e, free, atN, nonserial, Or.inr linked⟩
    · right; refine ⟨ei, ej, ends, ?_⟩
      rcases close with velocity | position | linked
      · exact Or.inl (restrict velocity)
      · exact Or.inr (Or.inl (restrict position))
      · exact Or.inr (Or.inr linked)
  · right; left
    obtain ⟨shape, n1, n2, different, atoms, e1, e7, fixed1, owner1, fixed7, owner7, far⟩ := pairA
    refine ⟨shape, n1, n2, different, atoms, e1, e7, fixed1, owner1, fixed7, owner7, ?_⟩
    rcases far with position | velocity | time | layer
    · exact Or.inl (restrict position)
    · exact Or.inr (Or.inl (restrict velocity))
    · exact Or.inr (Or.inr (Or.inl (restrict time)))
    · exact Or.inr (Or.inr (Or.inr layer))
  · right; right; left
    obtain ⟨shape, n1, n2, different, atoms, c1, c2, ⟨a, member, ei, ej, ends, velocity⟩, time⟩ := pairB
    exact ⟨shape, n1, n2, different, atoms, c1, c2,
      ⟨a, member, ei, ej, ends, restrict velocity⟩, restrict time⟩
  · right; right; right; left
    obtain ⟨shape, n1, n2, different, atoms, e1, e7, free1, owner1, free7, owner7, becomes, position, velocity⟩ := pair44
    exact ⟨shape, n1, n2, different, atoms, e1, e7, free1, owner1, free7, owner7,
      becomes, restrict position, restrict velocity⟩
  · right; right; right; right
    obtain ⟨shape, n, atoms, witness⟩ := four
    refine ⟨shape, n, atoms, ?_⟩
    rcases witness with ⟨n', e', prior, e, free, owner, near | linked⟩ | ⟨ei, ej, ends, close⟩
    · exact Or.inl ⟨n', e', prior, e, free, owner, Or.inl (restrict near)⟩
    · exact Or.inl ⟨n', e', prior, e, free, owner, Or.inr linked⟩
    · right; refine ⟨ei, ej, ends, ?_⟩
      rcases close with velocity | position | linked
      · exact Or.inl (restrict velocity)
      · exact Or.inr (Or.inl (restrict position))
      · exact Or.inr (Or.inr linked)

/-- Restrict the support to actual read states or to additional cluster
subcases while retaining the original component order and good count. -/
theorem section14_goodCount_restrict {M : RawIncidence} {d : ℕ} (epsilon : ℝ)
    {small large : Set (Definition94Variables d M)} (subset : small ⊆ large)
    (links : InitialLinkData M) (layers : LayerData M) (pieces : M.CutMolecule) :
    (GoodnessContext.mk epsilon large links layers).goodCount pieces ≤
      (GoodnessContext.mk epsilon small links layers).goodCount pieces := by
  unfold GoodnessContext.goodCount
  simp only [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro i _ counted
  simp only [decide_eq_true_eq] at counted ⊢
  obtain ⟨X, position, good⟩ := counted
  exact ⟨X, position, good_restrict epsilon subset links layers (pieces.take i) X good⟩

end
end Boltzmann.Molecule.RawIncidence
