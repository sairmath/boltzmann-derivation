module

public import Boltzmann.Estimates.RealTruncationGaussianSource
public import Boltzmann.Estimates.ActualRhoGammaGaussianClock

/-!
# Reuse the original Gaussian/clock proof on the exceptional truncation source

The existing prefactor theorem uses its auxiliary cardinality parameters
only to obtain cluster-rank caps; their particle/cluster caps do not occur
in its conclusion. Finite maxima supply those harmless bounding caps here,
while the genuine source supplies all forests and the derived rank cap
2 Gamma. This is a proved one-way bounding interface, not regular-F
membership or a replacement of any original real truncation clause.

The existing Gaussian construction, original-rho charging and clock proof
are reused unchanged. The same B still precedes all velocities, dimension,
logarithmic comparisons and omitted clocks. No analytic bound is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10.RealScaleTruncationFClauses
open Classical MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

private def finiteClusterCap (M : LabeledMolecule) : ℕ :=
  (Finset.univ.sup fun layer : AtomLayer M.data.layers.bounds =>
    max (Finset.univ.sup (M.data.exactLayerComponentClusterNumber layer))
      (Finset.univ.sup (M.data.exactLayerClusterParticleNumber layer))) + 1

private theorem component_lt_finiteClusterCap (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (component : M.data.ExactLayerComponent layer) :
    M.data.exactLayerComponentClusterNumber layer component < finiteClusterCap M := by
  apply Nat.lt_succ_of_le
  exact (Finset.le_sup (f := M.data.exactLayerComponentClusterNumber layer)
      (Finset.mem_univ component)).trans ((Nat.le_max_left _ _).trans
        (Finset.le_sup (f := fun k : AtomLayer M.data.layers.bounds =>
          max (Finset.univ.sup (M.data.exactLayerComponentClusterNumber k))
            (Finset.univ.sup (M.data.exactLayerClusterParticleNumber k))) (Finset.mem_univ layer)))

private theorem particles_le_finiteClusterCap (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (cluster : M.data.ExactLayerCluster layer) :
    M.data.exactLayerClusterParticleNumber layer cluster ≤ finiteClusterCap M := by
  apply Nat.le_succ_of_le
  exact (Finset.le_sup (f := M.data.exactLayerClusterParticleNumber layer)
      (Finset.mem_univ cluster)).trans ((Nat.le_max_right _ _).trans
        (Finset.le_sup (f := fun k : AtomLayer M.data.layers.bounds =>
          max (Finset.univ.sup (M.data.exactLayerComponentClusterNumber k))
            (Finset.univ.sup (M.data.exactLayerClusterParticleNumber k))) (Finset.mem_univ layer)))

private def boundingParameters (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule) :
    MoleculeData.Definition320Parameters :=
  { scales.ceilParameters (2 * Gamma) ell with
    particleCap := fun _ => Fintype.card M.data.incidence.Line
    clusterCap := fun _ => finiteClusterCap M }

private theorem boundingClauseA {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
    (source : RealScaleTruncationFClauses scales Gamma ell M)
    (layer : AtomLayer M.data.layers.bounds) :
    MoleculeData.ExactDefinition320ClauseAAt (boundingParameters scales Gamma ell M)
      M.data M.wellFormed layer := by
  refine ⟨Finset.card_le_univ _, component_lt_finiteClusterCap M layer, ?_⟩
  intro cluster
  exact ⟨particles_le_finiteClusterCap M layer cluster,
    source.clusterRecollisions_le_twiceGamma layer cluster⟩

/-- Original truncation clauses supply the same common Gaussian/clock
prefactor construction, with its original rho and all omitted clocks.
Only the source-derived cluster cap 2 Gamma enters its constants. -/
theorem exists_gaussian_clock_prefactor
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
    (source : RealScaleTruncationFClauses scales Gamma ell M)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (V : ℝ) (vNonnegative : 0 ≤ V)
    (gamma : ℝ) (gammaPositive : 0 < gamma) (gammaLeOne : gamma ≤ 1) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * ((2 * Gamma : ℕ) : ℝ))
    let nLayers := (Fintype.card (AtomLayer M.data.layers.bounds) : ℝ)
    let crossingGaussian := Real.exp ((2 * A) ^ 3 / (1 / (2 * nLayers)) ^ 2)
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ (d : ℕ) (velocity : M.data.incidence.Edge → Velocity d),
        (∀ edge : M.data.incidence.Edge, ‖velocity edge‖ ≤ V) →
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
          B * Real.exp (gamma *
            ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2)) ∧
      ∀ (L K : ℝ), 1 ≤ L → 0 ≤ K →
        (M.data.incidence.atomCount : ℝ) ≤ L ^ K → (tau.1 : ℝ)⁻¹ ≤ L →
        ∀ omitted : Finset M.data.incidence.Atom,
          ENNReal.ofReal B *
              volume (ActualProjectedClockDomain.projectedDomain M.data.layers tau omitted) ≤
            ENNReal.ofReal ((1 + 2 * V) ^ M.definition71Rho *
              crossingGaussian ^ M.definition71Rho *
              ((Real.sqrt gamma)⁻¹ * Real.exp (64 * A ^ 3) * c * (tau.1 : ℝ)) ^
                M.data.incidence.atomCount * L ^ ((K + 1) * (omitted.card : ℝ))) := by
  exact ActualRhoGammaGaussianClock.exists_rho_gamma_gaussian_clock_prefactor
    M (boundingParameters scales Gamma ell M) (boundingClauseA source)
    ⟨source.auxiliaryForests, source.initialForest⟩
    presentations tau V vNonnegative gamma gammaPositive gammaLeOne

end
end Boltzmann.Molecule.Section10.RealScaleTruncationFClauses
