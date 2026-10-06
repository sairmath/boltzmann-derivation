module

public import Boltzmann.Molecule.Section15ExactTruncationLayerCount
public import Boltzmann.HardSphere.ExactDefinition320FRootFiberFinite

/-!
# Actual raw carrier bounds for corrected truncation representatives

Source: Definition 3.20(4), equation (3.20), and the size argument in
Proposition 7.2. The lower layers use the corrected complete cluster and
component clauses. The exceptional top uses its ORIGINAL occurring-line
bound 3 Lambda_ell and induced recollision bound 2 Gamma; the actual
temporal-cut bond bijection proves its atom bound. Lifespan coverage
counts every raw particle line, including atom-free lines. The initial
link forest, four-port valence and line paths bound the other raw carriers.

These auxiliary parameter-only bounds establish finiteness inputs, not
the physical (3.20) inequality or a legacy/corrected identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical
open scoped BigOperators

def Definition320Parameters.section15TruncationLayerLineBound
    (parameters : Definition320Parameters) (k : ℕ) : ℕ :=
  if k = parameters.ell then 3 * parameters.clusterCap parameters.ell
  else parameters.particleCap k * parameters.clusterCap k ^ 2

def Definition320Parameters.section15TruncationLayerAtomBound
    (parameters : Definition320Parameters) (k : ℕ) : ℕ :=
  if k = parameters.ell then 3 * parameters.clusterCap parameters.ell + 2 * parameters.recollisionCap
  else parameters.particleCap k * parameters.clusterCap k ^ 2 * (1 + parameters.recollisionCap) +
    parameters.particleCap k * parameters.clusterCap k

def Definition320Parameters.section15TruncationLineBound
    (parameters : Definition320Parameters) : ℕ :=
  ∑ k ∈ Finset.Icc 1 parameters.ell, parameters.section15TruncationLayerLineBound k

def Definition320Parameters.section15TruncationAtomBound
    (parameters : Definition320Parameters) : ℕ :=
  ∑ k ∈ Finset.Icc 1 parameters.ell, parameters.section15TruncationLayerAtomBound k

theorem ExactIsFTruncationErrorRepresentative.section15_layer_lines_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) :
    (M.data.layers.linesOccurringAt layer).card ≤ parameters.section15TruncationLayerLineBound layer.1 := by
  rcases hF with ⟨_, hi, _, clauseA, clauseB, _, _, _, top⟩
  by_cases equal : layer.1 = parameters.ell
  · have layerEq : layer = M.data.layers.bounds.top := Subtype.ext (equal.trans hi.symm)
    rw [Definition320Parameters.section15TruncationLayerLineBound, ite_eq_left equal, layerEq]
    exact top.2.2.1
  · have earlier : layer.1 < parameters.ell := lt_of_le_of_ne
      ((AtomLayer.le_upper layer).trans_eq hi) equal
    rw [Definition320Parameters.section15TruncationLayerLineBound, ite_eq_right equal]
    exact card_linesOccurringAt_le_particleCap_mul_clusterCap_sq parameters M.data M.wellFormed
      layer (clauseA layer earlier) (clauseB layer earlier)

theorem ExactIsFTruncationErrorRepresentative.section15_layer_atoms_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) :
    (M.data.layers.atomsAt layer).card ≤ parameters.section15TruncationLayerAtomBound layer.1 := by
  rcases hF with ⟨_, hi, _, clauseA, clauseB, forests, _, _, top⟩
  by_cases equal : layer.1 = parameters.ell
  · have layerEq : layer = M.data.layers.bounds.top := Subtype.ext (equal.trans hi.symm)
    rw [Definition320Parameters.section15TruncationLayerAtomBound, ite_eq_left equal, layerEq]
    have raw := M.data.section15ExactLayer_atom_count_le_lines_add_rank
      M.wellFormed M.data.layers.bounds.top
    have lines := top.2.2.1
    have rank := top.2.2.2.1
    omega
  · have earlier : layer.1 < parameters.ell := lt_of_le_of_ne
      ((AtomLayer.le_upper layer).trans_eq hi) equal
    rw [Definition320Parameters.section15TruncationLayerAtomBound, ite_eq_right equal,
      M.data.card_atomsAt_eq_card_layerCAtom_add_card_layerOAtom]
    exact Nat.add_le_add
      (M.card_layerCAtom_le_particleCap_mul_clusterCap_sq_mul_succ_recollisionCap parameters
        layer (clauseA layer earlier) (clauseB layer earlier))
      (M.data.card_layerOAtom_le_particleCap_mul_clusterCap parameters M.wellFormed layer
        (clauseA layer earlier) (clauseB layer earlier) (forests layer earlier))

/-- Complete raw-line bound, using the corrected lifespan condition. -/
theorem ExactIsFTruncationErrorRepresentative.section15_lineCount_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentative parameters M) :
    M.data.incidence.lineCount ≤ parameters.section15TruncationLineBound := by
  calc
    M.data.incidence.lineCount ≤ ∑ layer : AtomLayer M.data.layers.bounds,
        (M.data.layers.linesOccurringAt layer).card :=
      M.data.layers.lineCount_le_sum_card_linesOccurringAt_of_allParticleLines
        hF.allParticleLinesHaveNonemptyLifespan
    _ ≤ ∑ layer : AtomLayer M.data.layers.bounds,
        parameters.section15TruncationLayerLineBound layer.1 :=
      Finset.sum_le_sum fun layer _ => hF.section15_layer_lines_le layer
    _ = parameters.section15TruncationLineBound := by
      rw [LayerBounds.sum_atomLayer_eq_sum_Icc, hF.1, hF.2.1]
      rfl

/-- Complete raw-atom bound, including the exceptional highest layer. -/
theorem ExactIsFTruncationErrorRepresentative.section15_atomCount_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentative parameters M) :
    M.data.incidence.atomCount ≤ parameters.section15TruncationAtomBound := by
  calc
    M.data.incidence.atomCount = ∑ layer : AtomLayer M.data.layers.bounds,
        (M.data.layers.atomsAt layer).card := M.data.atomCount_eq_sum_card_atomsAt
    _ ≤ ∑ layer : AtomLayer M.data.layers.bounds,
        parameters.section15TruncationLayerAtomBound layer.1 :=
      Finset.sum_le_sum fun layer _ => hF.section15_layer_atoms_le layer
    _ = parameters.section15TruncationAtomBound := by
      rw [LayerBounds.sum_atomLayer_eq_sum_Icc, hF.1, hF.2.1]
      rfl

theorem ExactIsFTruncationErrorRepresentative.section15_linkCount_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentative parameters M) :
    M.data.incidence.linkCount ≤ parameters.section15TruncationLineBound := by
  have forest := hF.2.2.2.2.2.2.1
  have first := M.data.linkCount_le_card_linesOccurringAt_bottom M.wellFormed hF.1 forest
  have bounded : (M.data.layers.linesOccurringAt M.data.layers.bounds.bottom).card ≤
      M.data.incidence.lineCount := by
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq
      (by simp only [Finset.card_univ, Identity.card])
  exact first.trans (bounded.trans hF.section15_lineCount_le)

/-- All five actual raw carrier bounds needed by the finite-code pipeline. -/
theorem ExactIsFTruncationErrorRepresentative.section15_raw_counts
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentative parameters M) :
    M.data.incidence.atomCount ≤ parameters.section15TruncationAtomBound ∧
      M.data.incidence.edgeCount ≤ 4 * parameters.section15TruncationAtomBound +
        parameters.section15TruncationLineBound ∧
      M.data.incidence.portCount ≤ 4 * parameters.section15TruncationAtomBound ∧
      M.data.incidence.lineCount ≤ parameters.section15TruncationLineBound ∧
      M.data.incidence.linkCount ≤ parameters.section15TruncationLineBound := by
  have ports : M.data.incidence.portCount ≤ 4 * parameters.section15TruncationAtomBound := by
    rw [M.data.incidence.portCount_eq_four_mul_atomCount M.wellFormed.atomsHaveTwoTopPorts
      M.wellFormed.atomsHaveTwoBottomPorts]
    exact Nat.mul_le_mul_left 4 hF.section15_atomCount_le
  exact ⟨hF.section15_atomCount_le,
    (M.data.incidence.edgeCount_le_portCount_add_lineCount M.wellFormed.linePathWellFormed).trans
      (Nat.add_le_add ports hF.section15_lineCount_le), ports,
    hF.section15_lineCount_le, hF.section15_linkCount_le⟩

end
end Boltzmann.Molecule.MoleculeData
