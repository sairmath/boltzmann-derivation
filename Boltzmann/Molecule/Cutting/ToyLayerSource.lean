module

public import Boltzmann.Molecule.Cutting.ToyLayerConnections
public import Boltzmann.Molecule.Equation588AdjacentInterface
public import Boltzmann.HardSphere.Proposition72NaturalCapCountingScope

/-!
# The actual Definition 7.1 source parameter in Section 11.6

The source parameter is the existing labeled-molecule `definition71Rho`.
Empty canonical initial-link support removes its initial-link contribution.
An actual forest hypothesis for each induced layer multigraph removes each
recollision contribution individually. The resulting crossing sum has an
actual maximizing physical layer, with the full layer-count dependence.
No assertion of Proposition 10.4 is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open scoped BigOperators

noncomputable section

/-- Empty canonical `H0` excludes an initial link on every original line. -/
theorem toy_no_initialLink_of_empty (M : LabeledMolecule)
    (hH0 : initialLinkLabelSet M = ∅) (line : M.data.incidence.Line) :
    ¬ M.data.LineHasInitialLink M.wellFormed line := by
  intro hlink
  have hm := (mem_initialLinkLabelSet M (M.labels line)).mpr ⟨line, hlink, rfl⟩
  rw [hH0] at hm
  exact Finset.notMem_empty _ hm

/-- The `s0` term vanishes because its actual line carrier is empty. -/
theorem toy_initialLinkParticleNumber_zero (M : LabeledMolecule)
    (hH0 : initialLinkLabelSet M = ∅) : M.initialLinkParticleNumber = 0 := by
  classical
  unfold initialLinkParticleNumber
  apply Finset.card_eq_zero.mpr
  exact Finset.filter_eq_empty_iff.mpr fun line _ => M.toy_no_initialLink_of_empty hH0 line

/-- Each actual layer forest has zero recollision number, before summation. -/
theorem toy_layerRecollisionNumber_zero (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (hforest : (M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
      (M.data.layers.atomsAt layer)).IsForest) : M.layerRecollisionNumber layer = 0 := by
  have hz := (M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
    (M.data.layers.atomsAt layer)).circuitRank_eq_zero_iff_isForest.mpr hforest
  rw [RawIncidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber] at hz
  exact hz

/-- Equation (7.1), specialized to the literal simplifying assumptions of
Section 11.1: `rho` is exactly the sum of the original crossing counts. -/
theorem toy_definition71Rho_eq_sum_crossings (M : LabeledMolecule)
    (hH0 : initialLinkLabelSet M = ∅)
    (hforests : ∀ layer, (M.data.incidence.inducedBondMultigraph
      M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)).IsForest) :
    M.definition71Rho = ∑ layer, M.data.layers.toyCrossingCount layer := by
  unfold definition71Rho
  rw [M.toy_initialLinkParticleNumber_zero hH0]
  have hz : ∀ layer, (M.layerRecollisionNumber layer).toNat = 0 := fun layer => by
    rw [M.toy_layerRecollisionNumber_zero layer (hforests layer), Int.toNat_zero]
  simp only [hz, Finset.sum_const_zero, Nat.zero_add, Nat.add_zero]
  rfl

/-- Every individual original crossing count is bounded by the source sum. -/
theorem toy_crossingCount_le_definition71Rho (M : LabeledMolecule)
    (hH0 : initialLinkLabelSet M = ∅)
    (hforests : ∀ layer, (M.data.incidence.inducedBondMultigraph
      M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)).IsForest)
    (layer : AtomLayer M.data.layers.bounds) :
    M.data.layers.toyCrossingCount layer ≤ M.definition71Rho := by
  rw [M.toy_definition71Rho_eq_sum_crossings hH0 hforests]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ layer)

/-- An actual maximizing physical layer, with exact finite-layer comparison
`max s ≤ rho ≤ (ellHi + 1 - ellLo) * max s`. -/
theorem toy_crossing_maximum (M : LabeledMolecule)
    (hH0 : initialLinkLabelSet M = ∅)
    (hforests : ∀ layer, (M.data.incidence.inducedBondMultigraph
      M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)).IsForest) :
    ∃ maximum : AtomLayer M.data.layers.bounds,
      (∀ layer, M.data.layers.toyCrossingCount layer ≤ M.data.layers.toyCrossingCount maximum) ∧
      M.data.layers.toyCrossingCount maximum ≤ M.definition71Rho ∧
      M.definition71Rho ≤ (M.data.layers.bounds.ellHi + 1 - M.data.layers.bounds.ellLo) *
        M.data.layers.toyCrossingCount maximum := by
  classical
  obtain ⟨maximum, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (AtomLayer M.data.layers.bounds)) M.data.layers.toyCrossingCount
    ⟨M.data.layers.bounds.bottom, Finset.mem_univ _⟩
  refine ⟨maximum, fun layer => hmax layer (Finset.mem_univ _),
    M.toy_crossingCount_le_definition71Rho hH0 hforests maximum, ?_⟩
  rw [M.toy_definition71Rho_eq_sum_crossings hH0 hforests]
  calc
    ∑ layer, M.data.layers.toyCrossingCount layer ≤
        ∑ _layer : AtomLayer M.data.layers.bounds, M.data.layers.toyCrossingCount maximum :=
      Finset.sum_le_sum fun layer hlayer => hmax layer hlayer
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, LayerBounds.card_atomLayer]

end
end Boltzmann.Molecule.LabeledMolecule
