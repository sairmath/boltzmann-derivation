module

public import Boltzmann.HardSphere.ExactDefinition57Definition320RegularFBaseBridge
public import Boltzmann.HardSphere.ExactDefinition320FErrorRootFiberFinite

/-!
# The error family: Definition 3.20(2) and Definition 5.7(3b) at layer one

Locked source: arXiv:2408.07818v3, Definition 3.20(2), printed page 31;
Definition 5.7(3), printed page 41; the error sum (5.53), printed page 51.

Definition 3.20(2) defines `F^err_{Λ_ℓ}` by the clauses of (1), "except that
for `ℓ' = ℓ`, instead of (1a) we assume that each component of `M_ℓ` contains
`≤ Λ_ℓ` clusters and there exists a unique component that contains exactly
`Λ_ℓ` clusters".  Read literally, this drops the root cap `|r(M_ℓ)| ≤ A_ℓ`
and the per-cluster caps `|M_j|_p ≤ Λ_ℓ`, `ρ(M_j) ≤ Γ` at the top layer.
Definition 5.7(3b), the one-layer family the error molecules of (5.53)
actually come from, keeps both: "In either case, each cluster `M_j`
satisfies `|M_j|_p ≤ Λ` and `ρ(M_j) ≤ Γ`", and the sum in (5.53) runs over
`r(M_ℓ) = Q_ℓ` with `|Q_ℓ| ≤ A_ℓ`.

The corrected carrier `ExactIsFErrorRepresentativeBounded` is the reading of
Definition 3.20(2) that retains those caps at the top layer.  This file shows
that at layer one it is exactly Definition 5.7(3b): every bounded-reading
representative is a Definition-5.7(3b) representative, and every
Definition-5.7(3b) representative with no initial link and root set of size
at most `A` is a bounded-reading representative.  So the bounded reading
neither adds molecules to nor omits molecules from the family Section 5 sums
over, which is the coverage question the finiteness result left open.

Not claimed: the multi-layer identification of `F^err` classes with glued
sequences, and anything about the sums themselves.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- Definition 5.7(3b) with an arbitrary literal root-label set. -/
def Definition57ExactIsFErrorRepresentativeAtRoot
    (parameters : Definition57Parameters) (ell : ℕ) (H : Finset ℕ)
    (M : LabeledMolecule) : Prop :=
  Definition57ExactCommonRepresentativeConditionsAtRoot parameters ell H M ∧
    (∀ component : Definition57ExactComponent M,
      definition57ExactComponentClusterNumber M component ≤ parameters.Lambda) ∧
    ∃! component : Definition57ExactComponent M,
      definition57ExactComponentClusterNumber M component = parameters.Lambda

/-- The arbitrary-root predicate specializes definitionally to the existing
initial-segment predicate. -/
theorem definition57ExactIsFErrorRepresentativeAtRoot_Icc_iff
    (parameters : Definition57Parameters) (ell s : ℕ) (M : LabeledMolecule) :
    Definition57ExactIsFErrorRepresentativeAtRoot parameters ell (Finset.Icc 1 s) M ↔
      Definition57ExactIsFErrorRepresentative parameters ell s M :=
  Iff.rfl

/-- Every layer of a one-layer molecule is its top layer. -/
private theorem atomLayer_eq_top_of_single {M : LabeledMolecule}
    (hsingle : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)
    (layer : AtomLayer M.data.layers.bounds) :
    layer = M.data.layers.bounds.top := by
  apply Subtype.ext
  have hmem := Finset.mem_Icc.mp layer.2
  change layer.1 = M.data.layers.bounds.ellHi
  omega

/-- **Bounded Definition 3.20(2) at layer one implies Definition 5.7(3b).** -/
theorem exactIsFErrorRepresentativeBounded_to_definition57ExactIsFErrorRepresentativeAtRoot_one
    (parameters : Definition57Parameters) (H : Finset ℕ)
    (earlier : MoleculeData.Definition320Parameters)
    (agreement : Definition57320ExactFOneLayerParameterAgreement parameters earlier)
    (M : LabeledMolecule)
    (hroot : M.labels.rootLabelSet M.data.layers = H)
    (hF : MoleculeData.ExactIsFErrorRepresentativeBounded earlier M) :
    Definition57ExactIsFErrorRepresentativeAtRoot parameters 1 H M := by
  rcases hF with
    ⟨⟨hlow, hhigh, _hcoverage, _hclauseA, htopA, hclauseB, hclauseC, _hclauseD⟩, hcaps⟩
  have hsingle : Definition57IsSingleLayerAt 1 M :=
    ⟨hlow, hhigh.trans agreement.layer_eq⟩
  let bridge := definition57320CanonicalCarrierBridge hsingle
  refine ⟨⟨le_rfl, hsingle, hroot, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact bridge.componentsContainRoot_iff_clauseB.mpr (hclauseB M.data.layers.bounds.top)
  · apply bridge.clusterBounds_from_definition320
    intro cluster
    have hbounds := hcaps.2 cluster
    simpa [agreement.layer_eq, agreement.clusterCap_eq, agreement.recollisionCap_eq]
      using hbounds
  · exact bridge.clusterGraphForest_iff.mpr (hclauseC.1 M.data.layers.bounds.top)
  · intro component
    rw [bridge.componentClusterNumber_map component]
    have hle := htopA.1 (bridge.componentEquiv component)
    simpa [agreement.layer_eq, agreement.clusterCap_eq] using hle
  · obtain ⟨component, hcomponent, huniq⟩ := htopA.2
    refine ⟨bridge.componentEquiv.symm component, ?_, ?_⟩
    · show definition57ExactComponentClusterNumber M (bridge.componentEquiv.symm component) =
        parameters.Lambda
      rw [bridge.componentClusterNumber_map, Equiv.apply_symm_apply]
      simpa [agreement.layer_eq, agreement.clusterCap_eq] using hcomponent
    · intro other hother
      change definition57ExactComponentClusterNumber M other = parameters.Lambda at hother
      rw [bridge.componentClusterNumber_map] at hother
      refine bridge.componentEquiv.eq_symm_apply.mpr (huniq _ ?_)
      simpa [agreement.layer_eq, agreement.clusterCap_eq] using hother

/-- **Definition 5.7(3b) implies bounded Definition 3.20(2) at layer one**,
given the two conditions the paper's sum (5.53) supplies from outside the
one-layer family: no initial link, and `|r(M)| ≤ A_ℓ`. -/
theorem definition57ExactIsFErrorRepresentativeAtRoot_one_to_exactIsFErrorRepresentativeBounded
    (parameters : Definition57Parameters) (H : Finset ℕ)
    (earlier : MoleculeData.Definition320Parameters)
    (agreement : Definition57320ExactFOneLayerParameterAgreement parameters earlier)
    (M : LabeledMolecule)
    (noInitialLinks : M.data.incidence.linkCount = 0)
    (hrootCap : H.card ≤ earlier.particleCap earlier.ell)
    (hF : Definition57ExactIsFErrorRepresentativeAtRoot parameters 1 H M) :
    MoleculeData.ExactIsFErrorRepresentativeBounded earlier M := by
  rcases hF with
    ⟨⟨_hpos, hsingle, hrootLabels, hcomponentsRoot, hclusterBounds, hclusterForest⟩,
      hle, huniq⟩
  let bridge := definition57320CanonicalCarrierBridge hsingle
  have hbounds : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi :=
    hsingle.1.trans hsingle.2.symm
  have hclauseBTop := bridge.componentsContainRoot_iff_clauseB.mp hcomponentsRoot
  have hforestTop := bridge.clusterGraphForest_iff.mp hclusterForest
  have hnoLower : ∀ layer : AtomLayer M.data.layers.bounds, ¬ layer.1 < earlier.ell := by
    intro layer hlt
    have hmem := Finset.mem_Icc.mp layer.2
    have hlo := hsingle.1
    rw [agreement.layer_eq] at hlt
    omega
  refine ⟨⟨hsingle.1, hsingle.2.trans agreement.layer_eq.symm,
    M.data.layers.allParticleLinesHaveNonemptyLifespan_of_ellLo_eq_ellHi hbounds,
    fun layer hlt => absurd hlt (hnoLower layer), ⟨?_, ?_⟩,
    fun layer => ?_, ⟨fun layer => ?_,
      bottomInitialLinkGraphIsForest_of_linkCount_eq_zero M noInitialLinks⟩,
    fun layer hlt => absurd hlt (hnoLower layer)⟩, ?_, ?_⟩
  · intro component
    have h := hle (bridge.componentEquiv.symm component)
    rw [bridge.componentClusterNumber_map, Equiv.apply_symm_apply] at h
    simpa [agreement.layer_eq, agreement.clusterCap_eq] using h
  · obtain ⟨component, hcomponent, hunique⟩ := huniq
    refine ⟨bridge.componentEquiv component, ?_, ?_⟩
    · change definition57ExactComponentClusterNumber M component = parameters.Lambda at hcomponent
      rw [bridge.componentClusterNumber_map] at hcomponent
      simpa [agreement.layer_eq, agreement.clusterCap_eq] using hcomponent
    · intro other hother
      have h := hunique (bridge.componentEquiv.symm other) (by
        show definition57ExactComponentClusterNumber M (bridge.componentEquiv.symm other) =
          parameters.Lambda
        rw [bridge.componentClusterNumber_map, Equiv.apply_symm_apply]
        simpa [agreement.layer_eq, agreement.clusterCap_eq] using hother)
      exact bridge.componentEquiv.symm_apply_eq.mp h
  · rw [atomLayer_eq_top_of_single hbounds layer]
    exact hclauseBTop
  · rw [atomLayer_eq_top_of_single hbounds layer]
    exact hforestTop
  · rw [M.data.layers.linesCrossingAt_top_eq_rootLines]
    have hcard : M.data.layers.rootLines.card = H.card := by
      rw [← hrootLabels, LineLabeling.card_rootLabelSet]
      rfl
    rw [hcard]
    exact hrootCap
  · intro cluster
    have h := bridge.clusterBounds_to_definition320 hclusterBounds cluster
    simpa [agreement.layer_eq, agreement.clusterCap_eq, agreement.recollisionCap_eq] using h

/-- **At layer one the bounded reading of Definition 3.20(2) is Definition
5.7(3b).**  The two side conditions are the ones (5.53) supplies. -/
theorem exactIsFErrorRepresentativeBounded_iff_definition57ExactIsFErrorRepresentativeAtRoot_one
    (parameters : Definition57Parameters) (H : Finset ℕ)
    (earlier : MoleculeData.Definition320Parameters)
    (agreement : Definition57320ExactFOneLayerParameterAgreement parameters earlier)
    (M : LabeledMolecule)
    (hroot : M.labels.rootLabelSet M.data.layers = H)
    (noInitialLinks : M.data.incidence.linkCount = 0)
    (hrootCap : H.card ≤ earlier.particleCap earlier.ell) :
    MoleculeData.ExactIsFErrorRepresentativeBounded earlier M ↔
      Definition57ExactIsFErrorRepresentativeAtRoot parameters 1 H M :=
  ⟨exactIsFErrorRepresentativeBounded_to_definition57ExactIsFErrorRepresentativeAtRoot_one
      parameters H earlier agreement M hroot,
    definition57ExactIsFErrorRepresentativeAtRoot_one_to_exactIsFErrorRepresentativeBounded
      parameters H earlier agreement M noInitialLinks hrootCap⟩

end Boltzmann.HardSphere
