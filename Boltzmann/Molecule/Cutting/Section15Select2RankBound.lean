module

public import Boltzmann.Molecule.Cutting.Section15Select2RankGrowth
public import Boltzmann.Molecule.Cutting.Section15Select2RankMonotone

/-!
# Proposition 15.8: the original SELECT2 cardinality bound

Locked source: arXiv:2408.07818v3, Proposition 15.8 and its proof, page 183.
Every actual merge reduces the number of current connected sets. Every
actual fresh excursion increases the original multigraph recollision rank.
The integer potential `number of current sets - rho(selected support)`
therefore decreases at every recorded step. The selected support is bounded
by the original ambient rank, with all literal bond identities retained.

This proves the printed constant 10 for the actually constructed SELECT2
output. The separate proper-forest conclusion is not asserted in this file.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The exact integer potential in the proof of Proposition 15.8. -/
def section15Select2RankPotential (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed)
    (family : M.Section15Select2Family) : ℤ :=
  (family.card : ℤ) - M.recollisionNumber orientation (M.section15Select2Support family)

private theorem section15Select2_connected_endpoints_in_support
    {M : RawIncidence} {family : M.Section15Select2Family} {U : Finset M.Atom}
    (hU : U ∈ family) (connected : M.Section15Select2Connected U)
    (a b : M.AtomIn U) :
    M.SameBondComponentWithin (M.section15Select2Support family)
      ⟨a.1, M.section15Select2_member_subset_support hU a.2⟩
      ⟨b.1, M.section15Select2_member_subset_support hU b.2⟩ := by
  have same := connected.2 a b
  induction same with
  | rel a b adjacent => exact Relation.EqvGen.rel _ _ adjacent
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Each legal path operation decreases the actual integer rank potential;
the strict cycle gain in the excursion case is a proved graph theorem. -/
theorem Section15Select2Step.rankPotential_lt
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A : Finset M.Atom} {family next : M.Section15Select2Family}
    (step : M.Section15Select2Step orientation A family next)
    (connected : ∀ U ∈ family, M.Section15Select2Connected U) :
    M.section15Select2RankPotential orientation next <
      M.section15Select2RankPotential orientation family := by
  have monotone := M.section15RecollisionNumber_mono orientation step.support_mono
  cases step with
  | merge step =>
      cases step with
      | @merge U V path hU hV hne _ _ _ =>
          have hu := Finset.card_erase_add_one hU
          have hv := Finset.card_erase_add_one
            (Finset.mem_erase.mpr ⟨hne.symm, hV⟩ : V ∈ family.erase U)
          have hi := Finset.card_insert_le (U ∪ V ∪ path.interior)
            ((family.erase U).erase V)
          have count : (M.section15Select2Merge family U V path.interior).card <
              family.card := by unfold section15Select2Merge; omega
          unfold section15Select2RankPotential
          omega
  | @excursion U path hU first last _ fresh clean _ =>
      have hu := Finset.card_erase_add_one hU
      have hi := Finset.card_insert_le (U ∪ path.interior) (family.erase U)
      have count : (M.section15Select2Excursion family U path.interior).card ≤
          family.card := by unfold section15Select2Excursion; omega
      have same := section15Select2_connected_endpoints_in_support hU (connected U hU)
        ⟨path.first, first⟩ ⟨path.last, last⟩
      have gain := path.recollisionNumber_add_one_le (M.section15Select2Support family)
        (M.section15Select2_member_subset_support hU first)
        (M.section15Select2_member_subset_support hU last) same fresh clean
      rw [← M.section15Select2Excursion_support family hU] at gain
      unfold section15Select2RankPotential
      omega

/-- Telescoping the proved one-step potential decrease along the actual
finite execution, not along an abstract supplied numerical sequence. -/
theorem Section15Select2Run.length_add_rankPotential_le
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A : Finset M.Atom} {family final : M.Section15Select2Family} {steps}
    (run : M.Section15Select2Run orientation A family steps final)
    (connected : ∀ U ∈ family, M.Section15Select2Connected U) :
    (steps.length : ℤ) + M.section15Select2RankPotential orientation final ≤
      M.section15Select2RankPotential orientation family := by
  induction run with
  | nil => simp
  | cons step _ ih =>
      have single := step.rankPotential_lt connected
      have tail := ih (step.connected connected)
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      omega

/-- The initial family counts genuine seed components, so its size is
bounded by the seed's original atom count, including the empty case. -/
theorem section15Select2Initial_card_le (M : RawIncidence) (seed : Finset M.Atom) :
    (M.section15Select2Initial seed).card ≤ seed.card := by
  have h := Finset.card_image_le
    (s := (Finset.univ : Finset (M.AtomIn seed)))
    (f := M.section15Select2SeedComponent seed)
  simpa only [section15Select2Initial, Finset.card_univ, M.card_atomIn] using h

/-- The cycle budget bounds the number of actual path operations. -/
theorem Section15Select2Run.length_le_seed_add_rank
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A seed : Finset M.Atom} {final : M.Section15Select2Family} {steps}
    (run : M.Section15Select2Run orientation A (M.section15Select2Initial seed) steps final)
    (seed_subset : seed ⊆ A) :
    (steps.length : ℤ) ≤ (seed.card : ℤ) + M.recollisionNumber orientation A := by
  have potential := run.length_add_rankPotential_le
    (fun _ member => M.section15Select2Initial_connected seed member)
  have initial := M.section15Select2Initial_card_le seed
  have initialRank := M.recollisionNumber_nonneg orientation seed
  have finalInside := run.support_subset (by
    rw [M.section15Select2Initial_support]
    exact seed_subset)
  have finalRank := M.section15RecollisionNumber_mono orientation finalInside
  unfold section15Select2RankPotential at potential
  rw [M.section15Select2Initial_support] at potential
  omega

/-- A slightly sharper intermediate inequality for the actual selected
support, before relaxing to the paper's constant 10. -/
theorem Section15Select2Run.support_card_le_four_seed_add_three_rank
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A seed : Finset M.Atom} {final : M.Section15Select2Family} {steps}
    (run : M.Section15Select2Run orientation A (M.section15Select2Initial seed) steps final)
    (seed_subset : seed ⊆ A) :
    ((M.section15Select2Support final).card : ℤ) ≤
      4 * (seed.card : ℤ) + 3 * M.recollisionNumber orientation A := by
  have length := run.length_le_seed_add_rank seed_subset
  have growth := run.support_card_le
  rw [M.section15Select2Initial_support] at growth
  have growthInt : ((M.section15Select2Support final).card : ℤ) ≤
      (seed.card : ℤ) + 3 * (steps.length : ℤ) := by exact_mod_cast growth
  omega

/-- Proposition 15.8's original cardinality inequality for the literal
output of the constructed SELECT2 algorithm. Properness remains separate. -/
theorem section15SELECT2_card_le (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A Z Y : Finset M.Atom)
    (hZ : Z ⊆ A) (hY : Y ⊆ A) :
    ((M.section15SELECT2 orientation A Z Y hZ hY).card : ℤ) ≤
      10 * ((Y.card : ℤ) + (Z.card : ℤ) + M.recollisionNumber orientation A) := by
  have spec := M.section15Select2Execution_spec orientation A Y Z hY hZ
  have bound := spec.1.support_card_le_four_seed_add_three_rank (Finset.union_subset hZ hY)
  have seedCard := Finset.card_union_le Z Y
  have rank := M.recollisionNumber_nonneg orientation A
  change ((M.section15Select2Support
    (M.section15Select2Execution orientation A Y Z hY hZ).2).card : ℤ) ≤ _
  omega

end
end Boltzmann.Molecule.RawIncidence
