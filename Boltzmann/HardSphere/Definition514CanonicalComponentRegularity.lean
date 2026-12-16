module

public import Boltzmann.HardSphere.Definition514CanonicalComponentDecomposition
public import Boltzmann.HardSphere.RootedPenroseRetainedRepresentative
public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization

/-!
# Regularity and label transport for Definition 5.14 components

This module records two structural facts needed by the analytic component
decomposition.  Canonical restriction to complete molecule components preserves
the exact Definition-5.7 regularity fields, and the explicit residual/single
line equivalence preserves the inherited physical labels on both branches.

Both results use the literal canonical restriction and line equivalence from
`Definition514CanonicalComponentDecomposition`; no replacement carrier or
cardinality-only identification is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Classical

noncomputable section

private theorem canonical_component_owner_map
    (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (line : ComponentRestrictionLine source.data
      source.wellFormed.lineEndWellFormed components) :
    let R := canonicalComponentRestrictionLabeledMolecule source components
    let realization := canonicalComponentRestrictionRealization
      source.wellFormed components
    (realization.moleculeComponentEquivSelectedSource
      (definition57ExactComponentOfLine R (realization.lineEquiv line))).1 =
      definition57ExactComponentOfLine source line.1 := by
  let realization := canonicalComponentRestrictionRealization
    source.wellFormed components
  have h := congrArg (fun cluster : ComponentRestrictionDeletedCluster
      source.data components =>
      source.data.incidence.deletedClusterToMoleculeComponent cluster.1)
    (realization.deletedClusterEquivSelectedSource_lineEquiv line)
  exact (realization.moleculeComponentEquivSelectedSource_deletedCluster _).trans h

/-- Any canonical complete-component restriction of an exact regular source
inherits all exact regular fields, at its literal root-label set and with the
same two numerical caps.  No nonempty-component or initial-link premise is
needed. -/
theorem definition57ExactFAtRoot_canonicalComponentRestriction
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q)
    (components : Finset M.1.data.incidence.MoleculeComponent) :
    let R := canonicalComponentRestrictionLabeledMolecule M.1 components
    Definition57ExactIsFRepresentativeAtRoot parameters ell
      (R.labels.rootLabelSet R.data.layers) R := by
  let source := M.1
  let R := canonicalComponentRestrictionLabeledMolecule source components
  let realization := canonicalComponentRestrictionRealization
    source.wellFormed components
  have hcoverage : ∀ component : Definition57ExactComponent R,
      Definition57ExactComponentContainsRoot R component := by
    intro component
    let selected := realization.moleculeComponentEquivSelectedSource component
    obtain ⟨root, hroot, howner⟩ := M.2.1.2.2.2.1 selected.1
    have hkeep : definition57ExactComponentOfLine source root ∈ components :=
      howner ▸ selected.2
    let line : ComponentRestrictionLine source.data
        source.wellFormed.lineEndWellFormed components :=
      ⟨root, (source.data.mem_linesInMoleculeComponents_iff
        source.wellFormed.lineEndWellFormed components root).mpr hkeep⟩
    refine ⟨realization.lineEquiv line,
      (realization.isRootLine_iff line).mpr hroot, ?_⟩
    apply realization.moleculeComponentEquivSelectedSource.injective
    apply Subtype.ext
    exact (canonical_component_owner_map source components line).trans howner
  have hbounds : Definition57ExactEveryClusterWithinBounds parameters R := by
    intro cluster
    let selected := realization.deletedClusterEquivSelectedSource cluster
    have hsource := M.2.1.2.2.2.2.1 selected.1
    constructor
    · have heq : definition57ExactClusterParticleNumber R cluster =
          definition57ExactClusterParticleNumber source selected.1 := by
        rw [definition57ExactClusterParticleNumber_eq_card_deletedClusterLine,
          definition57ExactClusterParticleNumber_eq_card_deletedClusterLine]
        exact realization.card_deletedClusterLine_eq_selectedSource cluster
      exact heq ▸ hsource.1
    · have heq : definition57ExactClusterRecollisionNumber R cluster =
          definition57ExactClusterRecollisionNumber source selected.1 := by
        rw [definition57ExactClusterRecollisionNumber_eq_deletedClusterRecollisionNumber,
          definition57ExactClusterRecollisionNumber_eq_deletedClusterRecollisionNumber]
        exact realization.deletedClusterRecollisionNumber_eq_selectedSource cluster
      exact heq ▸ hsource.2
  refine ⟨⟨M.2.1.1, M.2.1.2.1, rfl, hcoverage, hbounds, ?_⟩, ?_⟩
  · exact realization.deletedClusterGraph_isForest_of_source M.2.1.2.2.2.2.2
  · intro component
    have heq : definition57ExactComponentClusterNumber R component =
        definition57ExactComponentClusterNumber source
          (realization.moleculeComponentEquivSelectedSource component).1 := by
      rw [definition57ExactComponentClusterNumber_eq_card_deletedClusterFiber,
        definition57ExactComponentClusterNumber_eq_card_deletedClusterFiber]
      exact realization.card_deletedClusterInComponent_eq component
    exact heq ▸ M.2.2
      (realization.moleculeComponentEquivSelectedSource component).1

/-- Both branches of the residual/single line equivalence preserve the actual
inherited physical label, without freshening or quotienting line identities. -/
theorem definition514LineEquivResidualAndSingleComponents_symm_label
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    let components := definition514CanonicalResidualComponents M.1 Hprev
    let R := canonicalComponentRestrictionLabeledMolecule M.1 components
    let single := fun root : Definition514SingleRoot M Hprev =>
      canonicalComponentRestrictionLabeledMolecule M.1
        {definition57ExactComponentOfLine M.1 root.1}
    ∀ part : R.data.incidence.Line ⊕
        (Σ root : Definition514SingleRoot M Hprev,
          (single root).data.incidence.Line),
      M.1.labels
          ((definition514LineEquivResidualAndSingleComponents M Hprev).symm part) =
        Sum.elim R.labels (fun entry => (single entry.1).labels entry.2) part := by
  intro components R single part
  cases part <;> rfl

end

end Boltzmann.HardSphere
