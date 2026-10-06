module

public import Boltzmann.Estimates.ActualLayerFeedbackPrefactor
public import Boltzmann.Estimates.ActualLayerBoundaryWeightSum
public import Boltzmann.Estimates.ActualLayerClockPrefactorProduct

/-!
# One constructed feedback prefactor on the whole original molecule

Locked arXiv:2408.07818v3, printed93--94, (9.102)--(9.103).
Choose the actual feedback construction on each ORIGINAL physical layer.
The choices precede every velocity assignment and every omitted clock set.
Their product is one B for both the original incoming product and the
WHOLE original projected clock domain. Exact original atom fibers reindex
the velocity product; the proved native clock product supplies the clock
bound. No independence or native target law is assumed.

The literal boundary sum is the original incident bottom-plus-top sum
plus twice the distinct original crossing-bond sum. Synthetic empty edges
are not charged, but every empty component and physical layer is retained.
The deletion budget remains the exact sum of original cluster ranks.
Its comparison with Definition7.1 rho and the final Gaussian absorption
are separate consumers, not assumed here. This does not claim full P9.8.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMultilayerFeedbackPrefactor

open Classical MeasureTheory
open ActualLayerCutEnergyFrontier ActualLayerBoundaryCopyCount
open scoped ENNReal BigOperators

noncomputable section

/-- Actual layer feedback sets and one global prefactor, chosen before
all analytic inputs; both conclusions use the SAME product of local B's. -/
theorem exists_multilayer_feedback_prefactor
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (auxiliaryForest : ∀ layer : AtomLayer data.layers.bounds,
      data.ExactLayerClusterGraphIsForest wellFormed layer)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (rho : ℕ)
    (rankBound : ∀ layer : AtomLayer data.layers.bounds,
      ∀ cluster : data.ExactLayerCluster layer,
        data.exactLayerClusterRecollisionNumber wellFormed layer cluster ≤ (rho : ℤ))
    (tau : PositiveLayerWidth) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    ∃ removed : ∀ layer : AtomLayer data.layers.bounds,
        Finset (data.layerCutMoleculeData wellFormed layer).incidence.Atom,
      ∃ B : ℝ,
        ((∑ layer : AtomLayer data.layers.bounds, ((removed layer).card : ℤ)) ≤
          ∑ layer : AtomLayer data.layers.bounds, ∑ cluster : data.ExactLayerCluster layer,
            data.exactLayerClusterRecollisionNumber wellFormed layer cluster) ∧
        1 ≤ B ∧
        (∀ (d : ℕ) (velocity : data.incidence.Edge → Velocity d) (V : ℝ),
          0 ≤ V → (∀ edge : data.incidence.Edge, ‖velocity edge‖ ≤ V) →
          (∀ atom : data.incidence.Atom,
            ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
                ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
              ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
                ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
          (∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
            velocity ((presentations atom).bottomEdgeAtSlot slot) =
              velocity ((presentations atom).topEdgeAtSlot slot)) →
          (∏ atom : data.incidence.Atom,
            (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
              velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
            (1 + 2 * V) ^ (∑ layer : AtomLayer data.layers.bounds, (removed layer).card) * B *
              Real.exp (c * (1 + 8 * (rho : ℝ)) *
                (((∑ edge ∈ data.incidence.bottomEndEdges.filter (fun edge =>
                    ∃ atom, data.incidence.EdgeAtAtomOnSide atom .bottom edge),
                      ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
                  ∑ edge ∈ data.incidence.topEndEdges.filter (fun edge =>
                    ∃ atom, data.incidence.EdgeAtAtomOnSide atom .top edge),
                      ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
                    2 * ∑ edge : CrossLayerBond data, ‖velocity edge.1‖ ^ (4 / 3 : ℝ)))) ∧
        ∀ (L K : ℝ), 1 ≤ L → 0 ≤ K →
          (data.incidence.atomCount : ℝ) ≤ L ^ K → (tau.1 : ℝ)⁻¹ ≤ L →
          ∀ omitted : Finset data.incidence.Atom,
            ENNReal.ofReal B *
                volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤
              ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ data.incidence.atomCount *
                L ^ ((K + 1) * (omitted.card : ℝ))) := by
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  have cOne : 1 ≤ c := by
    dsimp only [c]
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  choose removed coefficient localLaw using fun layer : AtomLayer data.layers.bounds =>
    ActualLayerFeedbackPrefactor.exists_actual_layer_feedback_prefactor
      data wellFormed layer (auxiliaryForest layer) presentations rho (rankBound layer) tau
  have coefficientOne (layer : AtomLayer data.layers.bounds) : 1 ≤ coefficient layer :=
    (localLaw layer).2.1
  have clocks := ActualLayerClockPrefactorProduct.product_prefactors_mul_projected_volume_le
    data wellFormed tau c cOne coefficient coefficientOne
      (fun layer => (localLaw layer).2.2.2)
  refine ⟨removed, ∏ layer : AtomLayer data.layers.bounds, coefficient layer,
    Finset.sum_le_sum (fun layer _ => (localLaw layer).1), clocks.1, ?_, clocks.2⟩
  intro d velocity V vNonnegative speedBound localEnergy oCopy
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

end

end Boltzmann.Molecule.ActualMultilayerFeedbackPrefactor
