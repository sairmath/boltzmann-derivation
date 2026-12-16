module

public import Boltzmann.Estimates.Section6InitialGainSourceSize
public import Boltzmann.Estimates.Section92ErrorProposition98
public import Boltzmann.Estimates.RealTruncationGaussianSource
public import Boltzmann.Molecule.InitialGainTruncationRepresentative
public import Boltzmann.Molecule.Definition320TruncationClusterRecollisionCap
public import Boltzmann.Molecule.Section15ExactTruncationLayerCount

/-!
# The source facts of the per-leaf (9.81) engine for `F`, bounded `F^err` and `F^trc.err`

Locked arXiv:2408.07818v3: Definition 3.20(1)–(4) with equation (3.7) (printed
pp. 31–32), Definition 3.13 (p. 28), the size argument of Proposition 7.2, and the
remark of Section 15 that the Section 9.2 analysis applies to `F^trc.err` "with
slightly worse constants".

The per-leaf (9.81) engine of Section 9.2
(`Section92ActualNinePointTwoClosure.ninePointTwoPerLeafInputsBoundedDeficitNB_holds`)
reads from its source membership `ExactIsFRepresentative ∨ ExactIsFErrorRepresentativeBounded`
exactly the facts collected in `PerLeafSourceFacts`:

* the lowest and the highest layer (`ellLo = 1`, `ellHi = ell`);
* the complete forest clause (1c), at every layer and at the bottom initial links
  (the latter excludes diagonal links);
* the atom count `atomCount ≤ exactFAtomBound`, which fixes the logarithmic radius of
  the original PLUS line tube;
* clause (1a) at every layer, for an auxiliary numerical envelope, which feeds the
  common Gaussian/projected-clock prefactor of Proposition 9.8.

A truncation-error representative is neither in `F` nor in bounded `F^err`: its top
layer is one connected C-only component with up to `3 Λ_ℓ` particle lines and
`ρ(M_ℓ) ≤ 2 Γ`. The envelope recorded here is therefore WIDE: particle cap
`A_k + 3 Λ_k`, cluster cap `3 Λ_k + 1` and recollision cap `2 Γ` (`wideEnvelope`).
The original molecule and its classes are not changed; the envelope is a number
record used only by the existing prefactor factory.

## What is proved

* `wideEnvelope`, `PerLeafSourceFacts`.
* `PerLeafSourceFacts.of_member`: a regular `F` or bounded `F^err` source has the facts
  (the strict successor envelope of `Section92ErrorProposition98` widens to the wide
  one).
* `PerLeafSourceFacts.of_truncation`: a truncation-error source has the facts when
  `1 ≤ A_ℓ` and `2 ≤ Λ_ℓ`. The top layer uses the literal clause (3.7): its exact
  clusters have at most `#p(M_ℓ) ≤ 3 Λ_ℓ` lines, every top cluster has recollision
  number at most `ρ(M_ℓ) ≤ 2 Γ`
  (`definition320TruncationTopClause_clusterRecollisionNumber_le`), the all-C top
  has an edge-free auxiliary cluster graph, and its atom count is at most
  `#p(M_ℓ) + ρ(M_ℓ) ≤ 3 Λ_ℓ + 2 Γ ≤ A_ℓ Λ_ℓ^2 (1 + Γ) + A_ℓ Λ_ℓ`.
* `PerLeafSourceFacts.of_truncation_fParameters`, `PerLeafSourceFacts.of_any`: the same at
  the parameters `p.fParameters capLayer` of the chain, for each of the three families.

## Nonclaims

No integral, rate or Section 9.2 estimate is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92TruncationMemberFacts

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open scoped BigOperators

noncomputable section

/-! ## The wide envelope and the facts -/

/-- The wide numerical envelope: particle cap `A_k + 3 Λ_k`, cluster cap `3 Λ_k + 1`
and recollision cap `2 Γ`. Only the numbers change; no molecule class is changed. -/
def wideEnvelope (parameters : MoleculeData.Definition320Parameters) :
    MoleculeData.Definition320Parameters :=
  { parameters with
    particleCap := fun k => parameters.particleCap k + 3 * parameters.clusterCap k
    clusterCap := fun k => 3 * parameters.clusterCap k + 1
    recollisionCap := 2 * parameters.recollisionCap }

@[simp] theorem wideEnvelope_ell (parameters : MoleculeData.Definition320Parameters) :
    (wideEnvelope parameters).ell = parameters.ell := rfl

@[simp] theorem wideEnvelope_clusterCap (parameters : MoleculeData.Definition320Parameters)
    (k : ℕ) : (wideEnvelope parameters).clusterCap k = 3 * parameters.clusterCap k + 1 := rfl

@[simp] theorem wideEnvelope_recollisionCap
    (parameters : MoleculeData.Definition320Parameters) :
    (wideEnvelope parameters).recollisionCap = 2 * parameters.recollisionCap := rfl

/-- **The facts of a source read by the per-leaf (9.81) engine.** -/
structure PerLeafSourceFacts (parameters : MoleculeData.Definition320Parameters)
    (source : InitialGainMolecule) : Prop where
  /-- The lowest layer is `1`. -/
  lowest : source.molecule.data.layers.bounds.ellLo = 1
  /-- The highest layer is `ℓ`. -/
  highest : source.molecule.data.layers.bounds.ellHi = parameters.ell
  /-- Clause (1c) at every layer and at the bottom initial links. -/
  clauseC : source.molecule.data.ExactDefinition320ClauseC source.molecule.wellFormed
  /-- Clause (1a) at every layer, for the wide envelope. -/
  clauseA : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
    MoleculeData.ExactDefinition320ClauseAAt (wideEnvelope parameters)
      source.molecule.data source.molecule.wellFormed layer
  /-- The complete atom count is at most the regular cap `exactFAtomBound`. -/
  atoms : source.molecule.data.incidence.atomCount ≤ parameters.exactFAtomBound

/-! ## Counting helpers -/

/-- The complete atom count from per-layer atom bounds of the regular shape. -/
theorem atomCount_le_exactFAtomBound_of_layers
    (parameters : MoleculeData.Definition320Parameters) (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (highest : M.data.layers.bounds.ellHi = parameters.ell)
    (layers : ∀ layer : AtomLayer M.data.layers.bounds,
      (M.data.layers.atomsAt layer).card ≤
        parameters.particleCap layer.1 * parameters.clusterCap layer.1 ^ 2 *
            (1 + parameters.recollisionCap) +
          parameters.particleCap layer.1 * parameters.clusterCap layer.1) :
    M.data.incidence.atomCount ≤ parameters.exactFAtomBound := by
  calc
    M.data.incidence.atomCount =
        ∑ layer : AtomLayer M.data.layers.bounds, (M.data.layers.atomsAt layer).card :=
      M.data.atomCount_eq_sum_card_atomsAt
    _ ≤ ∑ layer : AtomLayer M.data.layers.bounds,
        (parameters.particleCap layer.1 * parameters.clusterCap layer.1 ^ 2 *
            (1 + parameters.recollisionCap) +
          parameters.particleCap layer.1 * parameters.clusterCap layer.1) :=
      Finset.sum_le_sum fun layer _ => layers layer
    _ = ∑ k ∈ Finset.Icc M.data.layers.bounds.ellLo M.data.layers.bounds.ellHi,
        (parameters.particleCap k * parameters.clusterCap k ^ 2 *
            (1 + parameters.recollisionCap) +
          parameters.particleCap k * parameters.clusterCap k) :=
      LayerBounds.sum_atomLayer_eq_sum_Icc M.data.layers.bounds
        (fun k => parameters.particleCap k * parameters.clusterCap k ^ 2 *
            (1 + parameters.recollisionCap) +
          parameters.particleCap k * parameters.clusterCap k)
    _ = parameters.exactFAtomBound := by
      unfold MoleculeData.Definition320Parameters.exactFAtomBound
      rw [lowest, highest]

/-- An exact cluster has at most all the occurring lines of its layer. -/
theorem exactLayerClusterParticleNumber_le_card_linesOccurringAt (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (cluster : data.ExactLayerCluster layer) :
    data.exactLayerClusterParticleNumber layer cluster ≤
      (data.layers.linesOccurringAt layer).card := by
  unfold MoleculeData.exactLayerClusterParticleNumber
  calc
    (data.exactLayerClusterLines layer cluster).card ≤
        (Finset.univ : Finset (data.ExactLayerLine layer)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card (data.ExactLayerLine layer) := Finset.card_univ
    _ = (data.layers.linesOccurringAt layer).card :=
      Fintype.card_coe (data.layers.linesOccurringAt layer)

/-- A complete component has at most as many exact clusters as its layer has
occurring lines. -/
theorem exactLayerComponentClusterNumber_le_card_linesOccurringAt (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (component : data.ExactLayerComponent layer) :
    data.exactLayerComponentClusterNumber layer component ≤
      (data.layers.linesOccurringAt layer).card := by
  have onto : Function.Surjective (data.exactLayerClusterOfLine layer) := by
    intro cluster
    refine Quotient.inductionOn cluster ?_
    intro line
    exact ⟨line, rfl⟩
  unfold MoleculeData.exactLayerComponentClusterNumber
  calc
    (data.exactLayerClustersInComponent layer component).card ≤
        (Finset.univ : Finset (data.ExactLayerCluster layer)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card (data.ExactLayerCluster layer) := Finset.card_univ
    _ ≤ Fintype.card (data.ExactLayerLine layer) := Fintype.card_le_of_surjective _ onto
    _ = (data.layers.linesOccurringAt layer).card :=
      Fintype.card_coe (data.layers.linesOccurringAt layer)

/-- The numerical comparison of the top layer: `3 Λ + 2 Γ ≤ A Λ^2 (1 + Γ) + A Λ` when
`1 ≤ A` and `2 ≤ Λ`. -/
theorem top_atom_bound_le {a l g : ℕ} (positive : 1 ≤ a) (two : 2 ≤ l) :
    3 * l + 2 * g ≤ a * l ^ 2 * (1 + g) + a * l := by
  have square : 2 * l ≤ l ^ 2 := by nlinarith
  have squareGamma : 4 * g ≤ l ^ 2 * g := by nlinarith
  have scaled : l ^ 2 * (1 + g) ≤ a * l ^ 2 * (1 + g) := by
    have := Nat.mul_le_mul_right (l ^ 2 * (1 + g)) positive
    simpa only [one_mul, mul_assoc] using this
  have linear : l ≤ a * l := by
    have := Nat.mul_le_mul_right l positive
    simpa only [one_mul] using this
  nlinarith

/-! ## The regular and bounded error families -/

/-- The strict successor envelope of `Section92ErrorProposition98` widens to the wide
envelope. -/
theorem wide_clauseA_of_strict (parameters : MoleculeData.Definition320Parameters)
    (data : MoleculeData) (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (strict : MoleculeData.ExactDefinition320ClauseAAt
      (Section92ErrorProposition98.strictClusterEnvelope parameters) data h layer) :
    MoleculeData.ExactDefinition320ClauseAAt (wideEnvelope parameters) data h layer := by
  obtain ⟨crossings, components, clusters⟩ := strict
  change (data.layers.linesCrossingAt layer).card ≤ parameters.particleCap layer.1 at crossings
  change ∀ component : data.ExactLayerComponent layer,
    data.exactLayerComponentClusterNumber layer component < parameters.clusterCap layer.1 + 1
    at components
  change ∀ cluster : data.ExactLayerCluster layer,
    data.exactLayerClusterParticleNumber layer cluster ≤ parameters.clusterCap layer.1 + 1 ∧
      data.exactLayerClusterRecollisionNumber h layer cluster ≤
        ((parameters.recollisionCap : ℕ) : ℤ) at clusters
  change (data.layers.linesCrossingAt layer).card ≤
      parameters.particleCap layer.1 + 3 * parameters.clusterCap layer.1 ∧
    (∀ component : data.ExactLayerComponent layer,
      data.exactLayerComponentClusterNumber layer component <
        3 * parameters.clusterCap layer.1 + 1) ∧
    ∀ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterParticleNumber layer cluster ≤
          3 * parameters.clusterCap layer.1 + 1 ∧
        data.exactLayerClusterRecollisionNumber h layer cluster ≤
          ((2 * parameters.recollisionCap : ℕ) : ℤ)
  refine ⟨crossings.trans (Nat.le_add_right _ _), fun component => ?_, fun cluster => ?_⟩
  · have := components component
    omega
  · obtain ⟨particles, recollisions⟩ := clusters cluster
    refine ⟨by omega, ?_⟩
    push_cast
    omega

/-- Clause (1a) for the original caps implies clause (1a) for the wide envelope. -/
theorem wide_clauseA_of_clauseA (parameters : MoleculeData.Definition320Parameters)
    (data : MoleculeData) (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (clauseA : MoleculeData.ExactDefinition320ClauseAAt parameters data h layer) :
    MoleculeData.ExactDefinition320ClauseAAt (wideEnvelope parameters) data h layer := by
  obtain ⟨crossings, components, clusters⟩ := clauseA
  change (data.layers.linesCrossingAt layer).card ≤
      parameters.particleCap layer.1 + 3 * parameters.clusterCap layer.1 ∧
    (∀ component : data.ExactLayerComponent layer,
      data.exactLayerComponentClusterNumber layer component <
        3 * parameters.clusterCap layer.1 + 1) ∧
    ∀ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterParticleNumber layer cluster ≤
          3 * parameters.clusterCap layer.1 + 1 ∧
        data.exactLayerClusterRecollisionNumber h layer cluster ≤
          ((2 * parameters.recollisionCap : ℕ) : ℤ)
  refine ⟨crossings.trans (Nat.le_add_right _ _), fun component => ?_, fun cluster => ?_⟩
  · have := components component
    omega
  · obtain ⟨particles, recollisions⟩ := clusters cluster
    refine ⟨by omega, ?_⟩
    push_cast
    omega

/-- **A regular `F` or bounded `F^err` source has the facts.** -/
theorem PerLeafSourceFacts.of_member {parameters : MoleculeData.Definition320Parameters}
    {source : InitialGainMolecule}
    (member : source.ExactIsFRepresentative parameters ∨
      source.ExactIsFErrorRepresentativeBounded parameters) :
    PerLeafSourceFacts parameters source := by
  have lowest : source.molecule.data.layers.bounds.ellLo = 1 := by
    rcases member with regular | error
    · exact regular.1
    · exact error.1.1
  have highest : source.molecule.data.layers.bounds.ellHi = parameters.ell := by
    rcases member with regular | error
    · exact regular.2.1
    · exact error.1.2.1
  have clauseC : source.molecule.data.ExactDefinition320ClauseC source.molecule.wellFormed := by
    rcases member with regular | error
    · exact regular.2.2.2.2.2.1
    · exact error.1.2.2.2.2.2.2.1
  have bounded : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      ExactLayerCarrierBounded source.molecule.data source.molecule.wellFormed layer
        (parameters.particleCap layer.1) (parameters.clusterCap layer.1)
        parameters.recollisionCap := by
    intro layer
    rcases member with regular | error
    · exact exactLayerCarrierBounded_of_clauseA parameters source.molecule.data
        source.molecule.wellFormed layer (regular.2.2.2.1 layer)
    · by_cases below : layer.1 < parameters.ell
      · exact exactLayerCarrierBounded_of_clauseA parameters source.molecule.data
          source.molecule.wellFormed layer (error.1.2.2.2.1 layer below)
      · have upper := AtomLayer.le_upper layer
        have value : layer.1 = parameters.ell := by omega
        have top : layer = source.molecule.data.layers.bounds.top :=
          Subtype.ext (show layer.1 = source.molecule.data.layers.bounds.ellHi by omega)
        rw [value, top]
        exact ⟨error.2.1, error.1.2.2.2.2.1.1, error.2.2⟩
  have roots : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer := by
    rcases member with regular | error
    · exact regular.2.2.2.2.1
    · exact error.1.2.2.2.2.2.1
  refine ⟨lowest, highest, clauseC, fun layer => ?_, ?_⟩
  · exact wide_clauseA_of_strict parameters source.molecule.data source.molecule.wellFormed layer
      (Section92ErrorProposition98.naturalFamily_strictClusterEnvelope_clauseA parameters source
        member layer)
  · exact atomCount_le_exactFAtomBound_of_layers parameters source.molecule lowest highest
      fun layer => card_atomsAt_le_of_bounded source.molecule layer (bounded layer) (roots layer)
        (clauseC.1 layer)

/-! ## The truncation-error family -/

/-- **A truncation-error source has the facts**, when `1 ≤ A_ℓ` and `2 ≤ Λ_ℓ`. -/
theorem PerLeafSourceFacts.of_truncation {parameters : MoleculeData.Definition320Parameters}
    {source : InitialGainMolecule}
    (positive : 1 ≤ parameters.particleCap parameters.ell)
    (two : 2 ≤ parameters.clusterCap parameters.ell)
    (truncation : source.ExactIsFTruncationErrorRepresentative parameters) :
    PerLeafSourceFacts parameters source := by
  obtain ⟨lowest, highest, _lifespans, clauseA, clauseB, forests, bottomForest, _clauseD,
    topClause⟩ := truncation
  let data := source.molecule.data
  let wf := source.molecule.wellFormed
  have topOf : ∀ layer : AtomLayer data.layers.bounds, ¬ layer.1 < parameters.ell →
      layer.1 = parameters.ell ∧ layer = data.layers.bounds.top := by
    intro layer notBelow
    have upper := AtomLayer.le_upper layer
    have value : layer.1 = parameters.ell := by
      change layer.1 ≤ source.molecule.data.layers.bounds.ellHi at upper
      omega
    exact ⟨value, Subtype.ext (show layer.1 = data.layers.bounds.ellHi by
      change layer.1 = source.molecule.data.layers.bounds.ellHi
      omega)⟩
  have topLines : (data.layers.linesOccurringAt data.layers.bounds.top).card ≤
      3 * parameters.clusterCap parameters.ell := topClause.2.2.1
  have forest : ∀ layer : AtomLayer data.layers.bounds,
      data.ExactLayerClusterGraphIsForest wf layer := by
    intro layer
    by_cases below : layer.1 < parameters.ell
    · exact forests layer below
    · rw [(topOf layer below).2]
      exact MoleculeData.exactLayerClusterGraphIsForest_of_onlyC data wf _ topClause.2.1
  refine ⟨lowest, highest, ⟨forest, bottomForest⟩, fun layer => ?_, ?_⟩
  · by_cases below : layer.1 < parameters.ell
    · exact wide_clauseA_of_clauseA parameters source.molecule.data source.molecule.wellFormed
        layer (clauseA layer below)
    · obtain ⟨value, top⟩ := topOf layer below
      subst top
      change (data.layers.linesCrossingAt data.layers.bounds.top).card ≤
          parameters.particleCap data.layers.bounds.top.1 +
            3 * parameters.clusterCap data.layers.bounds.top.1 ∧
        (∀ component : data.ExactLayerComponent data.layers.bounds.top,
          data.exactLayerComponentClusterNumber data.layers.bounds.top component <
            3 * parameters.clusterCap data.layers.bounds.top.1 + 1) ∧
        ∀ cluster : data.ExactLayerCluster data.layers.bounds.top,
          data.exactLayerClusterParticleNumber data.layers.bounds.top cluster ≤
              3 * parameters.clusterCap data.layers.bounds.top.1 + 1 ∧
            data.exactLayerClusterRecollisionNumber wf data.layers.bounds.top cluster ≤
              ((2 * parameters.recollisionCap : ℕ) : ℤ)
      rw [value]
      refine ⟨?_, fun component => ?_, fun cluster => ⟨?_, ?_⟩⟩
      · have subset := Finset.card_le_card
          (data.layers.linesCrossingAt_subset_linesOccurringAt data.layers.bounds.top)
        omega
      · have := exactLayerComponentClusterNumber_le_card_linesOccurringAt data
          data.layers.bounds.top component
        omega
      · have := exactLayerClusterParticleNumber_le_card_linesOccurringAt data
          data.layers.bounds.top cluster
        omega
      · exact MoleculeData.definition320TruncationTopClause_clusterRecollisionNumber_le data wf
          parameters topClause cluster
  · refine atomCount_le_exactFAtomBound_of_layers parameters source.molecule lowest highest
      fun layer => ?_
    by_cases below : layer.1 < parameters.ell
    · exact card_atomsAt_le_of_bounded source.molecule layer
        (exactLayerCarrierBounded_of_clauseA parameters data wf layer (clauseA layer below))
        (clauseB layer below) (forests layer below)
    · obtain ⟨value, top⟩ := topOf layer below
      have raw := data.section15ExactLayer_atom_count_le_lines_add_rank wf
        data.layers.bounds.top
      have rank := topClause.2.2.2.1
      have numeric := top_atom_bound_le (g := parameters.recollisionCap) positive two
      rw [value, top]
      have cast : ((data.layers.atomsAt data.layers.bounds.top).card : ℤ) ≤
          ((3 * parameters.clusterCap parameters.ell +
            2 * parameters.recollisionCap : ℕ) : ℤ) := by
        push_cast at raw rank ⊢
        have lines : ((data.layers.linesOccurringAt data.layers.bounds.top).card : ℤ) ≤
            3 * (parameters.clusterCap parameters.ell : ℤ) := by exact_mod_cast topLines
        linarith
      exact (Int.ofNat_le.mp cast).trans numeric

/-- **A truncation-error source at the chain's parameters has the facts**, from
`2 ≤ Λ_k` (the standing hypothesis `two` of the chain) and `1 ≤ A_k`. -/
theorem PerLeafSourceFacts.of_truncation_fParameters (p : Proposition325Parameters)
    (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
    (capLayer : PositiveCumulantLayerIndex p.L) {source : InitialGainMolecule}
    (truncation : source.ExactIsFTruncationErrorRepresentative (p.fParameters capLayer)) :
    PerLeafSourceFacts (p.fParameters capLayer) source :=
  PerLeafSourceFacts.of_truncation
    (p.A_positive capLayer.1 (Finset.mem_Icc.mp capLayer.2).2)
    (two capLayer.1 (Finset.mem_Icc.mp capLayer.2).1 (Finset.mem_Icc.mp capLayer.2).2)
    truncation

/-- **Each of the three families at the chain's parameters has the facts.** -/
theorem PerLeafSourceFacts.of_any (p : Proposition325Parameters)
    (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
    (capLayer : PositiveCumulantLayerIndex p.L) {source : InitialGainMolecule}
    (member : source.ExactIsFRepresentative (p.fParameters capLayer) ∨
      source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer) ∨
      source.ExactIsFTruncationErrorRepresentative (p.fParameters capLayer)) :
    PerLeafSourceFacts (p.fParameters capLayer) source := by
  rcases member with regular | error | truncation
  · exact PerLeafSourceFacts.of_member (Or.inl regular)
  · exact PerLeafSourceFacts.of_member (Or.inr error)
  · exact PerLeafSourceFacts.of_truncation_fParameters p two capLayer truncation

end

end Boltzmann.Estimates.Section92TruncationMemberFacts
