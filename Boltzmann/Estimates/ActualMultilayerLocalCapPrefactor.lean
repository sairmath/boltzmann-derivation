module

public import Boltzmann.Estimates.ActualLayerLocalCapPrefactor
public import Boltzmann.Estimates.ActualPointwiseLayerClockProduct
public import Boltzmann.Estimates.ActualMultilayerFeedbackPrefactor

/-!
# One multilayer prefactor from the original local cluster caps

Locked arXiv:2408.07818v3, printed93--94, equations(9.102)--(9.108).
Choose each actual layer's C-only feedback deletion and prefactor ONCE
from the original source clauses. Their product is the SAME B for the
original incoming velocity product and the whole projected clock domain,
chosen before dimension, velocities, cutoff, L, K and omitted sets.

The velocity and boundary assembly retain the literal original incident
bottom-plus-top energy and TWICE the distinct original crossing-bond
energy. Synthetic empty ends are not charged; all original physical
layers, empty components and isolated empty lines remain present. The
deletion budget is the exact sum of original layer-cluster ranks.

The clock size hypothesis now concerns only the explicit component cap
clusterCap(layer)^2*(1+recollisionCap)+clusterCap(layer), at each layer.
No global or layer atom-count bound is supplied. The constructed local
estimates and the proved pointwise layer product give the whole clock
bound, using the SAME chosen local prefactors throughout. No independent
clock law, momentum or assumed target analytic estimate is introduced.
Gaussian/logarithmic absorption and the entire printed Proposition9.8
remain separate consumers.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMultilayerLocalCapPrefactor

open Classical MeasureTheory
open ActualLayerCutEnergyFrontier ActualLayerBoundaryCopyCount
open scoped ENNReal BigOperators

noncomputable section

/-- Choose one original layer family and its product B before all analytic
parameters. The whole clock estimate needs only the explicit local caps. -/
theorem exists_multilayer_local_cap_prefactor
    (M : LabeledMolecule) (parameters : MoleculeData.Definition320Parameters)
    (clauseA : ∀ layer : AtomLayer M.data.layers.bounds,
      MoleculeData.ExactDefinition320ClauseAAt parameters M.data M.wellFormed layer)
    (clauseC : M.data.ExactDefinition320ClauseC M.wellFormed)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    ∃ removed : ∀ layer : AtomLayer M.data.layers.bounds,
        Finset (M.data.layerCutMoleculeData M.wellFormed layer).incidence.Atom,
      ∃ B : ℝ,
        ((∑ layer : AtomLayer M.data.layers.bounds, ((removed layer).card : ℤ)) ≤
          ∑ layer : AtomLayer M.data.layers.bounds, ∑ cluster : M.data.ExactLayerCluster layer,
            M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster) ∧
        1 ≤ B ∧
        (∀ (d : ℕ) (velocity : M.data.incidence.Edge → Velocity d) (V : ℝ),
          0 ≤ V → (∀ edge : M.data.incidence.Edge, ‖velocity edge‖ ≤ V) →
          (∀ atom : M.data.incidence.Atom,
            ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
                ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
              ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
                ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
          (∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
            velocity ((presentations atom).bottomEdgeAtSlot slot) =
              velocity ((presentations atom).topEdgeAtSlot slot)) →
          (∏ atom : M.data.incidence.Atom,
            (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
              velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
            (1 + 2 * V) ^ (∑ layer : AtomLayer M.data.layers.bounds, (removed layer).card) * B *
              Real.exp (c * (1 + 8 * (parameters.recollisionCap : ℝ)) *
                (((∑ edge ∈ M.data.incidence.bottomEndEdges.filter (fun edge =>
                    ∃ atom, M.data.incidence.EdgeAtAtomOnSide atom .bottom edge),
                      ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
                  ∑ edge ∈ M.data.incidence.topEndEdges.filter (fun edge =>
                    ∃ atom, M.data.incidence.EdgeAtAtomOnSide atom .top edge),
                      ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
                    2 * ∑ edge : CrossLayerBond M.data, ‖velocity edge.1‖ ^ (4 / 3 : ℝ)))) ∧
        ∀ (L K : ℝ), 1 ≤ L → 0 ≤ K →
          (∀ layer : AtomLayer M.data.layers.bounds,
            ((parameters.clusterCap layer.1 ^ 2 * (1 + parameters.recollisionCap) +
              parameters.clusterCap layer.1 : ℕ) : ℝ) ≤ L ^ K) →
          (tau.1 : ℝ)⁻¹ ≤ L →
          ∀ omitted : Finset M.data.incidence.Atom,
            ENNReal.ofReal B *
                volume (ActualProjectedClockDomain.projectedDomain M.data.layers tau omitted) ≤
              ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ M.data.incidence.atomCount *
                L ^ ((K + 1) * (omitted.card : ℝ))) := by
  let data := M.data
  let wellFormed := M.wellFormed
  let rho := parameters.recollisionCap
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  have cOne : 1 ≤ c := by
    dsimp only [c]
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  choose removed coefficient localLaw using fun layer : AtomLayer data.layers.bounds =>
    ActualLayerLocalCapPrefactor.exists_actual_layer_local_cap_prefactor
      M parameters layer (clauseA layer) (clauseC.1 layer) presentations tau
  have coefficientOne (layer : AtomLayer data.layers.bounds) : 1 ≤ coefficient layer :=
    (localLaw layer).2.1
  refine ⟨removed, ∏ layer : AtomLayer data.layers.bounds, coefficient layer,
    Finset.sum_le_sum (fun layer _ => (localLaw layer).1),
    Finset.one_le_prod₀ (fun layer _ => coefficientOne layer), ?_, ?_⟩
  · intro d velocity V vNonnegative speedBound localEnergy oCopy
    let incoming (atom : data.incidence.Atom) : ℝ :=
      1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
        velocity ((presentations atom).bottomEdgeAtSlot 1)‖
    let weight (edge : data.incidence.Edge) : ℝ := ‖velocity edge‖ ^ (4 / 3 : ℝ)
    let emptyWeight := fun (layer : AtomLayer data.layers.bounds)
      (_ : data.LayerEmptyEdge layer) => (0 : ℝ)
    let boundary (layer : AtomLayer data.layers.bounds) : ℝ :=
      (∑ named ∈ (data.layerCutMoleculeData wellFormed layer).incidence.bottomEndEdges.filter
        (fun named => ∃ atom,
          (data.layerCutMoleculeData wellFormed layer).incidence.EdgeAtAtomOnSide atom .bottom named),
        ActualLayerBoundaryWeightSum.transportedWeight data wellFormed weight emptyWeight layer named) +
      ∑ named ∈ (data.layerCutMoleculeData wellFormed layer).incidence.topEndEdges.filter
        (fun named => ∃ atom,
          (data.layerCutMoleculeData wellFormed layer).incidence.EdgeAtAtomOnSide atom .top named),
        ActualLayerBoundaryWeightSum.transportedWeight data wellFormed weight emptyWeight layer named
    have weightRead (layer : AtomLayer data.layers.bounds)
        (edge : (data.layerCutMoleculeData wellFormed layer).incidence.Edge) :
        ‖cutVelocity data wellFormed layer velocity (fun _ => 0) edge‖ ^ (4 / 3 : ℝ) =
          ActualLayerBoundaryWeightSum.transportedWeight data wellFormed weight emptyWeight layer edge := by
      obtain ⟨original, rfl⟩ := (data.layerCutEdgeEquivIdentity layer).surjective edge
      cases original with
      | inl retained =>
          simp only [cutVelocity, ActualLayerBoundaryWeightSum.transportedWeight,
            Equiv.symm_apply_apply, weight]
      | inr empty =>
          simp only [cutVelocity, ActualLayerBoundaryWeightSum.transportedWeight,
            Equiv.symm_apply_apply, norm_zero, emptyWeight]
          norm_num
    dsimp only [data, wellFormed] at weightRead
    have perLayer (layer : AtomLayer data.layers.bounds) :
        (∏ atom ∈ data.layers.atomsAt layer, incoming atom) ≤
          (1 + 2 * V) ^ (removed layer).card * coefficient layer *
            Real.exp (c * (1 + 8 * (rho : ℝ)) * boundary layer) := by
      have estimate := (localLaw layer).2.2.1 d velocity V
        vNonnegative speedBound localEnergy oCopy
      dsimp only at estimate
      simpa only [weightRead] using estimate
    have boundarySum := ActualLayerBoundaryWeightSum.sum_layer_bottom_top_weights
      data wellFormed weight emptyWeight
    calc
      _ = ∏ layer : AtomLayer data.layers.bounds,
          ∏ atom ∈ data.layers.atomsAt layer, incoming atom :=
        (Finset.prod_fiberwise (Finset.univ : Finset data.incidence.Atom)
          data.layers.atomLayer incoming).symm
      _ ≤ ∏ layer : AtomLayer data.layers.bounds,
          ((1 + 2 * V) ^ (removed layer).card * coefficient layer *
            Real.exp (c * (1 + 8 * (rho : ℝ)) * boundary layer)) :=
        Finset.prod_le_prod₀ (fun layer _ => Finset.prod_nonneg fun atom _ => by
          dsimp only [incoming]
          positivity) (fun layer _ => perLayer layer)
      _ = (1 + 2 * V) ^ (∑ layer : AtomLayer data.layers.bounds, (removed layer).card) *
          (∏ layer : AtomLayer data.layers.bounds, coefficient layer) *
            Real.exp (c * (1 + 8 * (rho : ℝ)) * ∑ layer : AtomLayer data.layers.bounds,
              boundary layer) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, ← Real.exp_sum, ← Finset.mul_sum]
      _ = _ := by
        exact congrArg (fun total : ℝ =>
          (1 + 2 * V) ^ (∑ layer : AtomLayer data.layers.bounds, (removed layer).card) *
            (∏ layer : AtomLayer data.layers.bounds, coefficient layer) *
              Real.exp (c * (1 + 8 * (rho : ℝ)) * total)) boundarySum
  · intro L K oneLeL kNonnegative localCaps inverseWidth
    exact (ActualPointwiseLayerClockProduct.product_prefactors_mul_projected_volume_le_of_pointwise
      data wellFormed tau c cOne coefficient coefficientOne L K oneLeL
        (fun layer omitted => (localLaw layer).2.2.2 L K oneLeL kNonnegative
          (localCaps layer) inverseWidth omitted)).2

end

end Boltzmann.Molecule.ActualMultilayerLocalCapPrefactor
