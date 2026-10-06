module

public import Boltzmann.Estimates.Prop97BlueprintInterface
public import Boltzmann.Estimates.Section6InitialGainSourceSize
public import Boltzmann.Estimates.Prop97ClassSizeBounds

/-!
# Actual initial-gain carrier bounds for the original class parameters

The two-family source keeps its own Definition 3.20 caps. The counting
proof reads A, B, C and the all-line lifespan field; it does not forget the
author-corrected bottom support into the older Clause D. Bounded error
membership supplies the original retained top caps. No ceiling parameters
or logarithmic cap comparison are introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Blueprint

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open scoped BigOperators

noncomputable section

private theorem class_raw_bounds
    (p : MoleculeData.Definition320Parameters) (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (highest : M.data.layers.bounds.ellHi = p.ell)
    (lifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (bounded : ∀ layer : AtomLayer M.data.layers.bounds,
      ExactLayerCarrierBounded M.data M.wellFormed layer
        (p.particleCap layer.1) (p.clusterCap layer.1) p.recollisionCap)
    (roots : ∀ layer : AtomLayer M.data.layers.bounds,
      M.data.Definition320ClauseBAt M.wellFormed layer)
    (forests : ∀ layer : AtomLayer M.data.layers.bounds,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed layer) :
    M.data.incidence.lineCount ≤ p.exactFLineBound ∧
      M.data.incidence.atomCount ≤ p.exactFAtomBound := by
  constructor
  · calc
      M.data.incidence.lineCount ≤
          ∑ layer : AtomLayer M.data.layers.bounds,
            (M.data.layers.linesOccurringAt layer).card :=
        M.data.layers.lineCount_le_sum_card_linesOccurringAt_of_allParticleLines lifespans
      _ ≤ ∑ layer : AtomLayer M.data.layers.bounds,
          p.particleCap layer.1 * p.clusterCap layer.1 ^ 2 :=
        Finset.sum_le_sum fun layer _ =>
          card_linesOccurringAt_le_of_bounded M.data M.wellFormed layer
            (bounded layer) (roots layer)
      _ = ∑ k ∈ Finset.Icc M.data.layers.bounds.ellLo M.data.layers.bounds.ellHi,
          p.particleCap k * p.clusterCap k ^ 2 :=
        LayerBounds.sum_atomLayer_eq_sum_Icc M.data.layers.bounds
          (fun k => p.particleCap k * p.clusterCap k ^ 2)
      _ = p.exactFLineBound := by
        unfold MoleculeData.Definition320Parameters.exactFLineBound
        rw [lowest, highest]
  · calc
      M.data.incidence.atomCount =
          ∑ layer : AtomLayer M.data.layers.bounds, (M.data.layers.atomsAt layer).card :=
        M.data.atomCount_eq_sum_card_atomsAt
      _ ≤ ∑ layer : AtomLayer M.data.layers.bounds,
          (p.particleCap layer.1 * p.clusterCap layer.1 ^ 2 *
            (1 + p.recollisionCap) + p.particleCap layer.1 * p.clusterCap layer.1) :=
        Finset.sum_le_sum fun layer _ =>
          card_atomsAt_le_of_bounded M layer (bounded layer) (roots layer) (forests layer)
      _ = ∑ k ∈ Finset.Icc M.data.layers.bounds.ellLo M.data.layers.bounds.ellHi,
          (p.particleCap k * p.clusterCap k ^ 2 *
            (1 + p.recollisionCap) + p.particleCap k * p.clusterCap k) :=
        LayerBounds.sum_atomLayer_eq_sum_Icc M.data.layers.bounds
          (fun k => p.particleCap k * p.clusterCap k ^ 2 *
            (1 + p.recollisionCap) + p.particleCap k * p.clusterCap k)
      _ = p.exactFAtomBound := by
        unfold MoleculeData.Definition320Parameters.exactFAtomBound
        rw [lowest, highest]

private theorem class_error_layer_bounded
    (p : MoleculeData.Definition320Parameters) (source : InitialGainMolecule)
    (member : source.ExactIsFErrorRepresentativeBounded p)
    (layer : AtomLayer source.molecule.data.layers.bounds) :
    ExactLayerCarrierBounded source.molecule.data source.molecule.wellFormed layer
      (p.particleCap layer.1) (p.clusterCap layer.1) p.recollisionCap := by
  by_cases below : layer.1 < p.ell
  · exact exactLayerCarrierBounded_of_clauseA p source.molecule.data
      source.molecule.wellFormed layer (member.1.2.2.2.1 layer below)
  · have upper := (Finset.mem_Icc.mp layer.2).2
    have highest : source.molecule.data.layers.bounds.ellHi = p.ell := member.1.2.1
    have value : layer.1 = p.ell := by omega
    have top : layer = source.molecule.data.layers.bounds.top :=
      Subtype.ext (show layer.1 = source.molecule.data.layers.bounds.ellHi by omega)
    rw [value, top]
    exact ⟨member.2.1, member.1.2.2.2.2.1.1, member.2.2⟩

/-- The literal shared source clauses pay the original line and atom caps.
The original counting algorithm is used once, without a family cast. -/
theorem q97_actual_source_size_bounds
    (p : MoleculeData.Definition320Parameters) (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (highest : M.data.layers.bounds.ellHi = p.ell)
    (lifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (carrier : ∀ layer : AtomLayer M.data.layers.bounds,
      ExactLayerCarrierBounded M.data M.wellFormed layer
        (p.particleCap layer.1) (p.clusterCap layer.1) p.recollisionCap)
    (clauseB : ∀ layer : AtomLayer M.data.layers.bounds,
      M.data.Definition320ClauseBAt M.wellFormed layer)
    (forests : ∀ layer : AtomLayer M.data.layers.bounds,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed layer) :
    M.data.incidence.lineCount ≤ p.exactFLineBound ∧
      M.data.incidence.atomCount ≤ p.exactFAtomBound := by
  exact class_raw_bounds p M lowest highest lifespans carrier clauseB forests

/-- Each genuine bounded family supplies its own per-layer carrier caps,
including the retained exceptional top caps of the error family. -/
theorem q97_bounded_member_layer_carrier
    (p : MoleculeData.Definition320Parameters) (family : Family)
    (source : InitialGainMolecule) (member : BoundedMember p family source)
    (layer : AtomLayer source.molecule.data.layers.bounds) :
    ExactLayerCarrierBounded source.molecule.data source.molecule.wellFormed layer
      (p.particleCap layer.1) (p.clusterCap layer.1) p.recollisionCap := by
  cases family with
  | regular =>
      exact exactLayerCarrierBounded_of_clauseA p source.molecule.data
        source.molecule.wellFormed layer (member.2.2.2.1 layer)
  | error => exact class_error_layer_bounded p source member layer


end
end Boltzmann.HardSphere.Proposition97Blueprint
