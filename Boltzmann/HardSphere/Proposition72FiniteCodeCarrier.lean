module

public import Boltzmann.HardSphere.Proposition72BoundedLayerCode
public import Boltzmann.HardSphere.Proposition72CanonicalInitialLinkCount
public import Boltzmann.HardSphere.Proposition72MatchingGraphCoordinates
public import Boltzmann.HardSphere.Proposition72RootLabelCoordinates

/-!
# Complete finite dependent code carrier at a fixed original numerical profile

Every layer contributes its bounded decorated incidence code. On exactly
those code-dependent complete line carriers we store all root subsets,
all adjacent matching pairs, all initial-link pairs at the first layer,
and only the terminal root labels. The full carrier includes all alternatives;
realizability is not counted as additional data. Numerical profiles and their
original real-scale bounds are separate from this finite carrier definition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

local instance (m R s P : ℕ) : Fintype (Proposition72BoundedLayerCode m R s P) :=
  Fintype.ofFinite _

/-- The complete root-subset choice on one code-dependent line carrier. -/
abbrev Proposition72RootSubsetChoices (code : Proposition72RealizedIncidenceCode) (s : ℕ) :=
  {roots : Finset code.Line // roots ∈ (Finset.univ : Finset code.Line).powersetCard s}

/-- The entire root-subset carrier has its uniform line-count power bound. -/
theorem proposition72RootSubsetChoices_card_le (code : Proposition72RealizedIncidenceCode)
    (s P : ℕ) (lines : Fintype.card code.Line ≤ P) :
    Nat.card (Proposition72RootSubsetChoices code s) ≤ P ^ s := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left lines s)

/-- All bounded incidence codes in all fixed physical layers. -/
abbrev Proposition72LayerCodeFamily (Index : Type*) (m R s : Index → ℕ) (P : ℕ) :=
  ∀ layer, Proposition72BoundedLayerCode (m layer) (R layer) (s layer) P

/-- Every remaining original decoration, on the SAME code-dependent line
carriers as reconstruction. The only label coordinate is at the last layer. -/
abbrev Proposition72FullDecorationChoices
    {Index : Type*} (Interface : Type*) {m R s : Index → ℕ} {P : ℕ}
    (codes : Proposition72LayerCodeFamily Index m R s P)
    (lower upper : Interface → Index) (first last : Index) (s0 : ℕ) (H : Finset ℕ) :=
  (∀ layer, Proposition72RootSubsetChoices (codes layer).realized (s layer)) ×
  (∀ boundary, Proposition72MatchingGraphChoices
    (codes (lower boundary)).realized.Line (codes (upper boundary)).realized.Line (s (lower boundary))) ×
  Proposition72CanonicalInitialLinkChoices (codes first).realized s0 ×
  Proposition72RootLabelGraphChoices (codes last).realized H (s last)

/-- The full dependent carrier for all complete layer and decoration
choices at the displayed numerical profile. -/
abbrev Proposition72FullCodeChoices
    (Index Interface : Type*) (m R s : Index → ℕ) (P : ℕ)
    (lower upper : Interface → Index) (first last : Index) (s0 : ℕ) (H : Finset ℕ) :=
  Σ codes : Proposition72LayerCodeFamily Index m R s P,
    Proposition72FullDecorationChoices Interface codes lower upper first last s0 H

/-- All complete layer-code families have the product of their original
atom, two-port recollision and bounded empty-count costs. -/
theorem proposition72LayerCodeFamily_card_le
    (Index : Type*) [Fintype Index] (m R s : Index → ℕ) (P : ℕ) :
    Nat.card (Proposition72LayerCodeFamily Index m R s P) ≤
      ∏ layer, ((3125 * 2 ^ 33) ^ m layer * (4 * m layer) ^ (2 * R layer)) * (s layer + 1) := by
  rw [Nat.card_pi]
  exact Finset.prod_le_prod' (fun layer _ => proposition72BoundedLayerCode_card_le _ _ _ _)

/-- The full decoration fiber has a bound uniform in every allowed actual
incidence-code choice, including all empty and zero-cardinality cases. -/
theorem proposition72FullDecorationChoices_card_le
    {Index Interface : Type*} [Fintype Index] [Fintype Interface]
    {m R s : Index → ℕ} {P : ℕ}
    (codes : Proposition72LayerCodeFamily Index m R s P)
    (lower upper : Interface → Index) (first last : Index) (s0 : ℕ) (H : Finset ℕ) :
    Nat.card (Proposition72FullDecorationChoices Interface codes lower upper first last s0 H) ≤
      (∏ layer, P ^ s layer) *
        ((∏ boundary, (P * P) ^ s (lower boundary)) *
          ((P * P + 1) ^ s0 * (P * H.card) ^ s last)) := by
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_pi, Nat.card_pi]
  apply Nat.mul_le_mul
  · exact Finset.prod_le_prod' (fun layer _ => proposition72RootSubsetChoices_card_le _ _ _
      (codes layer).lines_card_le)
  · apply Nat.mul_le_mul
    · apply Finset.prod_le_prod'
      intro boundary _
      exact (proposition72MatchingGraphChoices_card_le _ _ _).trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul (codes (lower boundary)).lines_card_le
          (codes (upper boundary)).lines_card_le) _)
    · apply Nat.mul_le_mul
      · exact proposition72CanonicalInitialLinkChoices_card_le _ _ _ (codes first).lines_card_le
      · exact (proposition72RootLabelGraphChoices_card_le _ _ _).trans
          (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (codes last).lines_card_le) _)

/-- Count the WHOLE dependent complete code carrier. Each already proved
factor is included once and no selected representative is counted again. -/
theorem proposition72FullCodeChoices_card_le
    (Index Interface : Type*) [Fintype Index] [Fintype Interface]
    (m R s : Index → ℕ) (P : ℕ)
    (lower upper : Interface → Index) (first last : Index) (s0 : ℕ) (H : Finset ℕ) :
    Nat.card (Proposition72FullCodeChoices Index Interface m R s P lower upper first last s0 H) ≤
      (∏ layer, ((3125 * 2 ^ 33) ^ m layer * (4 * m layer) ^ (2 * R layer)) * (s layer + 1)) *
      ((∏ layer, P ^ s layer) *
        ((∏ boundary, (P * P) ^ s (lower boundary)) *
          ((P * P + 1) ^ s0 * (P * H.card) ^ s last))) := by
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _code : Proposition72LayerCodeFamily Index m R s P,
        (∏ layer, P ^ s layer) *
          ((∏ boundary, (P * P) ^ s (lower boundary)) *
            ((P * P + 1) ^ s0 * (P * H.card) ^ s last)) :=
      Finset.sum_le_sum (fun code _ => proposition72FullDecorationChoices_card_le
        code lower upper first last s0 H)
    _ = Nat.card (Proposition72LayerCodeFamily Index m R s P) *
        ((∏ layer, P ^ s layer) *
          ((∏ boundary, (P * P) ^ s (lower boundary)) *
            ((P * P + 1) ^ s0 * (P * H.card) ^ s last))) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ (proposition72LayerCodeFamily_card_le Index m R s P)

end
end Boltzmann.HardSphere
