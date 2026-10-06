module

public import Boltzmann.Molecule.Section10.RealScaleSource
public import Boltzmann.Molecule.Proposition325ParameterConstruction

/-!
# A proved auxiliary cap adapter for structural cut/reassembly only

A single auxiliary natural-parameter family dominates all original real
ceilings on the fixed finite layer interval. Every original regular-F
representative therefore belongs to that SAME auxiliary exact-F family,
with its original molecule, carriers and structural clauses unchanged.

The auxiliary epsilon is chosen only to instantiate the existing structural
cut/reassembly API. It is NOT the source epsilon, is never substituted in a
real-scale count or rho, and establishes no equality of the two families.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- Positive scale dimension makes every earlier natural particle cap at
least the terminal cap. This uses only the existing exact recurrence. -/
theorem Proposition325Parameters.terminal_le_A (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension) {k : ℕ} (index : k ≤ parameters.L) :
    parameters.A parameters.L ≤ parameters.A k := by
  induction index using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ k index induction =>
    have previous : parameters.A k = parameters.Lambda (k + 1) ^ (10 * parameters.scaleDimension) := by
      simpa only [Nat.add_sub_cancel] using parameters.A_previous_eq (k + 1) (by omega) index
    have positive := parameters.A_positive (k + 1) index
    have exponent : 10 * parameters.scaleDimension ≠ 0 := by omega
    rw [previous, parameters.Lambda_eq (k + 1) index]
    exact induction.trans ((le_self_pow₀ positive exponent).trans
      (le_self_pow₀ (one_le_pow₀ positive) exponent))

/-- The natural cluster cap also dominates its same-layer particle cap. -/
theorem Proposition325Parameters.A_le_Lambda (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension) {k : ℕ} (index : k ≤ parameters.L) :
    parameters.A k ≤ parameters.Lambda k := by
  rw [parameters.Lambda_eq k index]
  exact le_self_pow₀ (parameters.A_positive k index) (by omega)

namespace Section10

open Classical
noncomputable section

/-- One cap dominating every original real ceiling on the finite interval.
It is used only by the structural API adapter. -/
def proposition72StructuralCap (scales : RealScaleSequence) : ℕ :=
  1 + (Finset.range (scales.layers + 1)).sup
    (fun k => max ⌈scales.A k⌉₊ ⌈scales.Lambda k⌉₊)

private theorem structuralCap_positive (scales : RealScaleSequence) :
    1 ≤ proposition72StructuralCap scales := Nat.le_add_right _ _

private theorem ceil_le_structuralCap (scales : RealScaleSequence)
    {k : ℕ} (index : k ≤ scales.layers) :
    ⌈scales.A k⌉₊ ≤ proposition72StructuralCap scales ∧
      ⌈scales.Lambda k⌉₊ ≤ proposition72StructuralCap scales := by
  have bound := Finset.le_sup (f := fun k => max ⌈scales.A k⌉₊ ⌈scales.Lambda k⌉₊)
    (Finset.mem_range.mpr (show k < scales.layers + 1 by omega))
  exact ⟨(le_max_left _ _).trans (bound.trans (Nat.le_add_left _ _)),
    (le_max_right _ _).trans (bound.trans (Nat.le_add_left _ _))⟩

/-- The source-independent adapter record contains only actual auxiliary
parameters and proved numerical domination, never a reconstruction premise. -/
structure Proposition72AuxiliaryStructuralCaps (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers) where
  parameters : Proposition325Parameters
  layers_eq : parameters.L = scales.layers
  layer : PositiveCumulantLayerIndex parameters.L
  layer_value : layer.1 = ell.1
  particleCap_ge : ∀ k, k ≤ scales.layers → ⌈scales.A k⌉₊ ≤ parameters.A k
  clusterCap_ge : ∀ k, k ≤ scales.layers → ⌈scales.Lambda k⌉₊ ≤ parameters.Lambda k
  recollisionCap_ge : Gamma ≤ parameters.Gamma

/-- Construct one auxiliary family for ALL original real-source regular-F
representatives at these fixed scales. Its epsilon is for structural reuse
only and is kept distinct from the source epsilon. -/
def proposition72AuxiliaryStructuralCaps (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers) :
    Proposition72AuxiliaryStructuralCaps scales Gamma ell := by
  let cap := proposition72StructuralCap scales
  have capPositive : 1 ≤ cap := structuralCap_positive scales
  let auxiliaryEpsilon := Real.exp (-(cap : ℝ))
  have epsilonPositive : 0 < auxiliaryEpsilon := Real.exp_pos _
  have epsilonSmall : auxiliaryEpsilon < 1 := Real.exp_lt_one_iff.mpr (by
    have positive : (0 : ℝ) < cap := by exact_mod_cast (show 0 < cap by omega)
    linarith)
  have auxiliaryLog : |Real.log auxiliaryEpsilon| = (cap : ℝ) := by
    rw [Real.log_exp, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  have logLarge : 1 ≤ |Real.log auxiliaryEpsilon| := by
    rw [auxiliaryLog]
    exact_mod_cast capPositive
  let parameters := Proposition325Parameters.ofFixedScales 1 scales.layers
    ⟨1, zero_lt_one⟩ auxiliaryEpsilon
    ((Finset.mem_Icc.mp ell.2).1.trans (Finset.mem_Icc.mp ell.2).2)
    epsilonPositive epsilonSmall logLarge (max Gamma 1) (le_max_right _ _) 1 zero_lt_one
  have terminal : cap ≤ parameters.A parameters.L :=
    (parameters.A_terminal_spec cap).mpr auxiliaryLog.ge
  have allA (k : ℕ) (index : k ≤ scales.layers) : cap ≤ parameters.A k :=
    terminal.trans (parameters.terminal_le_A (show 1 ≤ 1 from le_rfl) index)
  refine ⟨parameters, rfl, ell, rfl, ?_, ?_, le_max_left _ _⟩
  · intro k index
    exact (ceil_le_structuralCap scales index).1.trans (allA k index)
  · intro k index
    exact (ceil_le_structuralCap scales index).2.trans
      ((allA k index).trans (parameters.A_le_Lambda (show 1 ≤ 1 from le_rfl) index))

/-- Every original regular-F source qualifies in the SAME constructed
auxiliary family. Each membership clause is proved on the unchanged source
molecule; the map does not identify real and natural scale families. -/
theorem RealScaleRegularFClauses.toAuxiliaryExactRepresentative
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
    (source : RealScaleRegularFClauses scales Gamma ell M)
    (auxiliary : Proposition72AuxiliaryStructuralCaps scales Gamma ell) :
    MoleculeData.ExactIsFRepresentative (auxiliary.parameters.fParameters auxiliary.layer) M := by
  refine ⟨source.lowest, source.highest.trans auxiliary.layer_value.symm, source.lifespans,
    ?_, source.roots, source.forests, source.previous⟩
  intro layer
  have index : layer.1 ≤ scales.layers :=
    layer.le_upper.trans (source.highest.le.trans (Finset.mem_Icc.mp ell.2).2)
  have original := source.toExactRepresentative.2.2.2.1 layer
  refine ⟨original.1.trans (auxiliary.particleCap_ge layer.1 index), ?_, ?_⟩
  · intro component
    exact (original.2.1 component).trans_le (auxiliary.clusterCap_ge layer.1 index)
  · intro cluster
    exact ⟨(original.2.2 cluster).1.trans (auxiliary.clusterCap_ge layer.1 index),
      (original.2.2 cluster).2.trans (by exact_mod_cast auxiliary.recollisionCap_ge)⟩

end
end Section10
end Boltzmann.Molecule
