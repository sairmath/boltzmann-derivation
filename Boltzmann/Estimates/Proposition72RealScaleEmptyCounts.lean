module

public import Boltzmann.HardSphere.Proposition72ActualCutEmptyCount
public import Boltzmann.Estimates.Section10RealScaleSize

/-!
# Count all actual layer empty-edge coordinates within the original rho budget

Each actual empty-edge count lies in Fin(s_layer+1), by the existing
induced-empty root theorem. The whole product carrier, including all
alternative counts, has at most 2^(sum s_layer) choices. The original
Definition 7.1 sum and |log epsilon| >= 2 absorb this into |log epsilon|^rho.
No atom factor or layer-count constant is introduced, including zero cases.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Boltzmann.HardSphere
noncomputable section

/-- All alternative empty-edge counts in every original physical layer. -/
abbrev Proposition72LayerEmptyCountChoices (M : LabeledMolecule) :=
  ∀ layer : AtomLayer M.data.layers.bounds, Fin (M.layerCrossingNumber layer + 1)

/-- Read every actual count from the original real-scale source clauses,
using the already proved exact cut carrier and induced-empty root map. -/
def proposition72ActualLayerEmptyCounts
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
    (source : RealScaleRegularFClauses scales Gamma ell M) :
    Proposition72LayerEmptyCountChoices M :=
  fun layer => proposition72ActualCutEmptyCountCode M layer (source.roots layer)

/-- Every bounded coordinate is exactly the corresponding component of
the actual cut incidence code used by the complete line decoder. -/
theorem proposition72ActualLayerEmptyCounts_readback
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
    (source : RealScaleRegularFClauses scales Gamma ell M)
    (layer : AtomLayer M.data.layers.bounds) :
    (proposition72ActualLayerEmptyCounts source layer).1 =
      (proposition72ActualCutIncidenceCode M layer).2 := rfl

/-- The complete product of count choices costs only the original sum of
crossing numbers. In particular all zero-root layers contribute exactly one. -/
theorem proposition72LayerEmptyCountChoices_card_le_two_pow_rho (M : LabeledMolecule) :
    Nat.card (Proposition72LayerEmptyCountChoices M) ≤ 2 ^ M.definition71Rho := by
  classical
  have budget : (∑ layer : AtomLayer M.data.layers.bounds, M.layerCrossingNumber layer) ≤
      M.definition71Rho := by
    unfold LabeledMolecule.definition71Rho
    omega
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∏ layer : AtomLayer M.data.layers.bounds, 2 ^ M.layerCrossingNumber layer :=
      Finset.prod_le_prod' (fun layer _ => (M.layerCrossingNumber layer).lt_two_pow_self)
    _ = 2 ^ (∑ layer : AtomLayer M.data.layers.bounds, M.layerCrossingNumber layer) := by
      rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ 2 ^ M.definition71Rho := Nat.pow_le_pow_right (by decide) budget

/-- On the original real scales the entire empty-count factor is absorbed
by one logarithmic power per original rho unit, independently of layer count. -/
theorem proposition72LayerEmptyCountChoices_card_le_log_pow_rho
    (scales : RealScaleSequence) (large : 2 ≤ |Real.log scales.epsilon|)
    (M : LabeledMolecule) :
    (Nat.card (Proposition72LayerEmptyCountChoices M) : ℝ) ≤
      |Real.log scales.epsilon| ^ M.definition71Rho := by
  calc
    _ ≤ (2 : ℝ) ^ M.definition71Rho := by
      exact_mod_cast proposition72LayerEmptyCountChoices_card_le_two_pow_rho M
    _ ≤ _ := pow_le_pow_left₀ (by positivity) large _

end
end Boltzmann.Molecule.Section10
