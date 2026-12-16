module

public import Boltzmann.HardSphere.TruncatedDynamics
public import Boltzmann.Molecule.ExactClusterIsomorphism
public import Boltzmann.Molecule.Definition71IsomorphismInvariance

/-!
# Definition 4.3 cluster gates under genuine labeled prefix isomorphism

Locked source: arXiv:2408.07818v3, Definitions 3.6 and 3.13,
Definition 4.3 and equation (4.2), printed pages 27--29 and 35;
the complete Proposition 4.5 discussion in Appendix A, pages 186--188.

The actual complete-component quotient, its atom and line subtypes, and
its induced bond graph are transported by the supplied molecule-data
isomorphism. Physical `Fin N` particles are fixed. Thus BOTH separately
defined size readings preserve the literal two-branch gate, including the
integer subtraction in the same-component recollision threshold.

The last corollaries apply only to views accepted by the SAME oracle's
existing relation. They prove invariance of the finite test, not semantic
soundness or measurability of that oracle, construction of a history-local
reduction, a T-flow branch partition, or equality of the two size readings.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidenceIso

noncomputable section

variable {source target : RawIncidence}

private theorem mem_moleculeComponentAtoms_map_iff
    (iso : RawIncidenceIso source target)
    (component : source.MoleculeComponent) (atom : source.Atom) :
    iso.atomEquiv atom ∈ target.moleculeComponentAtoms
        (iso.moleculeComponentEquiv component) ↔
      atom ∈ source.moleculeComponentAtoms component := by
  rw [target.mem_moleculeComponentAtoms, source.mem_moleculeComponentAtoms]
  constructor
  · rintro ⟨edge, side, hcomponent, hincidence⟩
    let pulled := iso.edgeEquiv.symm edge
    have hpulled : iso.edgeEquiv pulled = edge :=
      iso.edgeEquiv.apply_symm_apply edge
    refine ⟨pulled, side, ?_, ?_⟩
    · apply iso.moleculeComponentEquiv.injective
      rw [iso.moleculeComponentEquiv_componentOfEdge, hpulled]
      exact hcomponent
    · apply (iso.edgeAtAtomOnSide_iff atom side pulled).mp
      rw [hpulled]
      exact hincidence
  · rintro ⟨edge, side, hcomponent, hincidence⟩
    refine ⟨iso.edgeEquiv edge, side, ?_, iso.edgeAtAtomOnSide hincidence⟩
    rw [← iso.moleculeComponentEquiv_componentOfEdge, hcomponent]

/-- The actual atoms of a complete component are the literal image under
the atom equivalence, not just an equal-cardinality replacement. -/
theorem moleculeComponentAtoms_image (iso : RawIncidenceIso source target)
    (component : source.MoleculeComponent) :
    iso.atomSetImage (source.moleculeComponentAtoms component) =
      target.moleculeComponentAtoms (iso.moleculeComponentEquiv component) := by
  classical
  ext atom
  obtain ⟨atom, rfl⟩ := iso.atomEquiv.surjective atom
  rw [iso.mem_atomSetImage, iso.mem_moleculeComponentAtoms_map_iff]

end

end Boltzmann.Molecule.RawIncidenceIso

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

namespace Definition43PositiveCMoleculePrefixViewIso

variable {N : ℕ} {first second : Definition43PositiveCMoleculePrefixView N}
    (iso : Definition43PositiveCMoleculePrefixViewIso first second)

/-- The genuine complete-component equivalence of the supplied prefix iso. -/
def componentEquiv : first.data.incidence.MoleculeComponent ≃
    second.data.incidence.MoleculeComponent :=
  iso.moleculeIso.incidenceIso.moleculeComponentEquiv

/-- Component ownership of the actual corresponding line is preserved. -/
theorem componentOfLine_map (line : first.data.incidence.Line) :
    iso.componentEquiv
        (first.data.incidence.moleculeComponentOfLine
          first.wellFormed.lineEndWellFormed line) =
      second.data.incidence.moleculeComponentOfLine
        second.wellFormed.lineEndWellFormed
        (iso.moleculeIso.incidenceIso.lineEquiv line) := by
  have hends : iso.moleculeIso.incidenceIso.lineEndWellFormed
      first.wellFormed.lineEndWellFormed =
        second.wellFormed.lineEndWellFormed := Subsingleton.elim _ _
  simpa only [componentEquiv, hends] using
    iso.moleculeIso.incidenceIso.moleculeComponentEquiv_componentOfLine
      first.wellFormed.lineEndWellFormed line

/-- The component square fixes the SAME physical particle, not a relabeled
`Fin N` index. -/
theorem componentOfParticle_map (particle : Fin N) :
    iso.componentEquiv
        ((Definition43CMoleculePrefixView.positiveLayers first).componentOfParticle
          particle) =
      (Definition43CMoleculePrefixView.positiveLayers second).componentOfParticle
        particle := by
  have hline : iso.moleculeIso.incidenceIso.lineEquiv
      (first.particleLabelEquiv.symm particle) =
        second.particleLabelEquiv.symm particle := by
    apply second.particleLabelEquiv.injective
    rw [iso.particleLabel_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simpa only [Definition43CMoleculePrefixView.componentOfParticle, hline] using
    iso.componentOfLine_map (first.particleLabelEquiv.symm particle)

/-- Actual component atom subtypes are equivalent under the original atom
map of the supplied molecule isomorphism. -/
def componentAtomEquiv (component : first.data.incidence.MoleculeComponent) :
    {atom // atom ∈ first.data.incidence.moleculeComponentAtoms component} ≃
      {atom // atom ∈ second.data.incidence.moleculeComponentAtoms
        (iso.componentEquiv component)} :=
  Equiv.subtypeEquiv iso.moleculeIso.incidenceIso.atomEquiv fun atom => by
    change atom ∈ first.data.incidence.moleculeComponentAtoms component ↔
      iso.moleculeIso.incidenceIso.atomEquiv atom ∈
        second.data.incidence.moleculeComponentAtoms
          (iso.moleculeIso.incidenceIso.moleculeComponentEquiv component)
    rw [← iso.moleculeIso.incidenceIso.moleculeComponentAtoms_image,
      iso.moleculeIso.incidenceIso.mem_atomSetImage]

/-- Actual component line subtypes are equivalent, including isolated
empty-end lines. -/
def componentLineEquiv (component : first.data.incidence.MoleculeComponent) :
    {line // line ∈ first.data.incidence.moleculeComponentLines
      first.wellFormed.lineEndWellFormed component} ≃
      {line // line ∈ second.data.incidence.moleculeComponentLines
        second.wellFormed.lineEndWellFormed (iso.componentEquiv component)} :=
  Equiv.subtypeEquiv iso.moleculeIso.incidenceIso.lineEquiv fun line => by
    rw [first.data.incidence.mem_moleculeComponentLines,
      second.data.incidence.mem_moleculeComponentLines,
      ← iso.componentOfLine_map]
    exact iso.componentEquiv.injective.eq_iff.symm

/-- The literal atom-count reading is preserved component by component. -/
theorem componentAtomNumber_map
    (component : first.data.incidence.MoleculeComponent) :
    (Definition43CMoleculePrefixView.positiveLayers second).componentAtomNumber
        (iso.componentEquiv component) =
      (Definition43CMoleculePrefixView.positiveLayers first).componentAtomNumber
        component := by
  simpa only [Definition43CMoleculePrefixView.componentAtomNumber,
    RawIncidence.moleculeComponentAtomNumber, Fintype.card_coe] using
      (Fintype.card_congr (iso.componentAtomEquiv component)).symm

/-- The separately defined particle-line reading is preserved too. -/
theorem componentParticleLineNumber_map
    (component : first.data.incidence.MoleculeComponent) :
    (Definition43CMoleculePrefixView.positiveLayers second).componentParticleLineNumber
        (iso.componentEquiv component) =
      (Definition43CMoleculePrefixView.positiveLayers first).componentParticleLineNumber
        component := by
  simpa only [Definition43CMoleculePrefixView.componentParticleLineNumber,
    RawIncidence.moleculeComponentParticleLineNumber, Fintype.card_coe] using
      (Fintype.card_congr (iso.componentLineEquiv component)).symm

/-- The exact integer recollision number is preserved through the induced
bond graph, retaining loops and parallel bond identities. -/
theorem componentRecollisionNumber_map
    (component : first.data.incidence.MoleculeComponent) :
    (Definition43CMoleculePrefixView.positiveLayers second).componentRecollisionNumber
        (iso.componentEquiv component) =
      (Definition43CMoleculePrefixView.positiveLayers first).componentRecollisionNumber
        component := by
  have horientation : iso.moleculeIso.incidenceIso.bondOrientationWellFormed
      first.wellFormed.bondOrientation =
        second.wellFormed.bondOrientation := Subsingleton.elim _ _
  have hmap := iso.moleculeIso.incidenceIso.recollisionNumber_map
    first.wellFormed.bondOrientation
    (first.data.incidence.moleculeComponentAtoms component)
  rw [horientation, iso.moleculeIso.incidenceIso.moleculeComponentAtoms_image] at hmap
  exact hmap

/-- Either selected size reading commutes with the same component map;
this does not equate the two different readings. -/
theorem clusterSize_map (reading : Definition43ClusterSizeReading)
    (component : first.data.incidence.MoleculeComponent) :
    definition43ClusterSize reading (.positiveLayers second)
        (iso.componentEquiv component) =
      definition43ClusterSize reading (.positiveLayers first) component := by
  cases reading with
  | printedAtomCount => exact iso.componentAtomNumber_map component
  | particleLineCount => exact iso.componentParticleLineNumber_map component

include iso

/-- Both branches of the literal equation-(4.2) test are invariant, with
the same physical pair and the same integer recollision thresholds. -/
theorem orderedClusterGate_iff
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (firstParticle secondParticle : Fin N) :
    Definition43OrderedClusterGate reading Lambda Gamma
        (.positiveLayers first) firstParticle secondParticle ↔
      Definition43OrderedClusterGate reading Lambda Gamma
        (.positiveLayers second) firstParticle secondParticle := by
  unfold Definition43OrderedClusterGate
  dsimp only
  rw [← iso.componentOfParticle_map firstParticle,
    ← iso.componentOfParticle_map secondParticle,
    iso.componentRecollisionNumber_map, iso.componentRecollisionNumber_map,
    iso.clusterSize_map, iso.clusterSize_map]
  exact or_congr
    (and_congr iso.componentEquiv.injective.eq_iff.symm Iff.rfl)
    (and_congr iso.componentEquiv.injective.ne_iff.symm Iff.rfl)

end Definition43PositiveCMoleculePrefixViewIso

/-- Full zero/positive prefix-view equivalence preserves the ordered
Definition-4.3 gate; the zero-layer case retains its isolated particles. -/
theorem definition43OrderedClusterGate_iff_of_prefixViewEquivalent
    {N : ℕ} {first second : Definition43CMoleculePrefixView N}
    (equivalent : Definition43CMoleculePrefixViewEquivalent first second)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (firstParticle secondParticle : Fin N) :
    Definition43OrderedClusterGate reading Lambda Gamma first
        firstParticle secondParticle ↔
      Definition43OrderedClusterGate reading Lambda Gamma second
        firstParticle secondParticle := by
  cases equivalent with
  | zeroLayer => exact Iff.rfl
  | positiveLayers existsIso =>
      obtain ⟨iso⟩ := existsIso
      exact iso.orderedClusterGate_iff reading Lambda Gamma firstParticle secondParticle

/-- The SAME physical unordered pair has the same Definition-4.3 gate
under the existing genuine labeled prefix-view equivalence. -/
theorem definition43ClusterGate_iff_of_prefixViewEquivalent
    {N : ℕ} {first second : Definition43CMoleculePrefixView N}
    (equivalent : Definition43CMoleculePrefixViewEquivalent first second)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (pair : DistinctParticlePair N) :
    Definition43ClusterGate reading Lambda Gamma first pair ↔
      Definition43ClusterGate reading Lambda Gamma second pair := by
  unfold Definition43ClusterGate
  rcases pair with ⟨pair, _different⟩
  dsimp only
  refine Sym2.inductionOn pair ?_
  intro firstParticle secondParticle
  exact definition43OrderedClusterGate_iff_of_prefixViewEquivalent
    equivalent reading Lambda Gamma firstParticle secondParticle

/-- All views accepted by one oracle's own relation yield the selected
finite gate. Acceptance is NOT inferred from mere history admissibility. -/
theorem SemanticallyUnresolvedUniqueCMoleculePrefixReductionOracle.clusterGate_iff_selected
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (oracle : SemanticallyUnresolvedUniqueCMoleculePrefixReductionOracle d N epsilon tau)
    (terminal : ℝ≥0) (history : AdmissibleHistory d N epsilon terminal)
    (candidate : Definition43CMoleculePrefixView N)
    (accepted : oracle.reduces terminal history candidate)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (pair : DistinctParticlePair N) :
    Definition43ClusterGate reading Lambda Gamma candidate pair ↔
      Definition43ClusterGate reading Lambda Gamma (oracle.selected terminal history) pair :=
  definition43ClusterGate_iff_of_prefixViewEquivalent
    (oracle.uniqueUpToIso terminal history candidate accepted) reading Lambda Gamma pair

/-- Evaluate the existing governing Boolean through any genuinely
relation-accepted candidate, without changing the oracle or its history. -/
theorem definition43GoverningProperty_eq_true_iff_of_reduces
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (reading : Definition43ClusterSizeReading)
    (context : Definition43TruncationContext d N epsilon tau Lambda Gamma)
    (terminal : ℝ≥0) (history : AdmissibleHistory d N epsilon terminal)
    (candidate : Definition43CMoleculePrefixView N)
    (accepted : context.reductionOracle.reduces terminal history candidate)
    (pair : DistinctParticlePair N) :
    definition43GoverningProperty reading context terminal history pair = true ↔
      Definition43ClusterGate reading Lambda Gamma candidate pair := by
  rw [definition43GoverningProperty_eq_true_iff]
  exact (context.reductionOracle.clusterGate_iff_selected terminal history
    candidate accepted reading Lambda Gamma pair).symm

end

end Boltzmann.HardSphere
