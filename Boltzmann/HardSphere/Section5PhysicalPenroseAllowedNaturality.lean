module

public import Boltzmann.Combinatorics.Section5PenroseOrderedNaturality
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525SourceCoherence
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525AllowedFactorNaturality

/-!
# Actual Penrose allowed-set transport for physical source presentations

Source: arXiv:2408.07818v3, equations (5.20)--(5.25), printed pp. 43--47.
The existing physical source isomorphism carries the actual edge order,
root labels, and selected forest. The allowed-set membership clause of
`Definition510Equation525PhysicalAllowedFactorNaturality` is proved here
from those source data, not included as an additional interface premise.
This remains the physical-label-preserving source relation, not arbitrary
Definition-3.3 naturality of the artificial Penrose operator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

namespace Definition510Equation525PhysicalExtensionalSourcePresentationIso

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  {first second : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N}

/-- The original external root label picks the transported base particle
line. This is a literal-label consequence, not a chosen root bijection. -/
theorem section5_rootLine_map
    (iso : Definition510Equation525PhysicalExtensionalSourcePresentationIso first second)
    (root : Definition510Root s) :
    iso.baseIso.dataIso.incidenceIso.lineEquiv
        (definition510RootLine (definition510Equation525PhysicalUnderlyingBase first.1) s_le_N root) =
      definition510RootLine (definition510Equation525PhysicalUnderlyingBase second.1) s_le_N root := by
  apply (definition510BaseLineLabeling
    (definition510Equation525PhysicalUnderlyingBase second.1)).injective
  change (definition510BaseLabeledMolecule
    (definition510Equation525PhysicalUnderlyingBase second.1)).labels
      (iso.baseIso.dataIso.incidenceIso.lineEquiv _) = _
  rw [iso.baseIso.label_map]
  exact (definition510RootLine_particleLabel
    (definition510Equation525PhysicalUnderlyingBase first.1) s_le_N root).trans
    (definition510RootLine_particleLabel
      (definition510Equation525PhysicalUnderlyingBase second.1) s_le_N root).symm

/-- The concrete ordered graph isomorphism underlying the already supplied
physical source-presentation isomorphism. -/
def section5_orderedPenroseIso
    (iso : Definition510Equation525PhysicalExtensionalSourcePresentationIso first second) :
    RootedTruncatedPenroseData.OrderedIso
      (definition510RootedTruncatedPenroseData
        (definition510Equation525PhysicalUnderlyingBase first.1) s_le_N)
      (definition510RootedTruncatedPenroseData
        (definition510Equation525PhysicalUnderlyingBase second.1) s_le_N) := by
  let firstBase := definition510Equation525PhysicalUnderlyingBase first.1
  let secondBase := definition510Equation525PhysicalUnderlyingBase second.1
  let raw : RawIncidenceIso firstBase.1.data.incidence
      secondBase.1.data.incidence := iso.baseIso.dataIso.incidenceIso
  refine
    { clusterEquiv := raw.moleculeComponentEquiv
      edgeOrderIso :=
        { toEquiv := iso.overlapEquiv
          map_rel_iff' := fun {left right} => by
            simpa only [not_lt] using not_congr (iso.order_iff right left) }
      rootOrderIso := OrderIso.refl _
      connects_iff := ?_
      rootCluster_map := ?_ }
  · intro edge left right
    have firstEdge : (iso.overlapEquiv edge).firstEdge = raw.edgeEquiv edge.firstEdge :=
      (iso.firstEdge_map edge).symm
    have secondEdge : (iso.overlapEquiv edge).secondEdge = raw.edgeEquiv edge.secondEdge :=
      (iso.secondEdge_map edge).symm
    change Sym2.mk
        (secondBase.1.data.incidence.moleculeComponentOfEdge (iso.overlapEquiv edge).firstEdge)
        (secondBase.1.data.incidence.moleculeComponentOfEdge (iso.overlapEquiv edge).secondEdge) =
        Sym2.mk (raw.moleculeComponentEquiv left) (raw.moleculeComponentEquiv right) ↔ _
    rw [firstEdge, secondEdge, ← raw.moleculeComponentEquiv_componentOfEdge,
      ← raw.moleculeComponentEquiv_componentOfEdge]
    simp only [FiniteUndirectedMultigraph.Connects,
      definition510RootedTruncatedPenroseData, definition510PossibleOverlapGraph,
      definition510PossibleOverlapEndpoints, Sym2.eq_iff,
      raw.moleculeComponentEquiv.injective.eq_iff]
    rfl
  · intro root
    have component := raw.moleculeComponentEquiv_componentOfLine
      firstBase.1.wellFormed.lineEndWellFormed (definition510RootLine firstBase s_le_N root)
    have rootLine : raw.lineEquiv (definition510RootLine firstBase s_le_N root) =
        definition510RootLine secondBase s_le_N root := iso.section5_rootLine_map root
    change secondBase.1.data.incidence.moleculeComponentOfLine
        secondBase.1.wellFormed.lineEndWellFormed (definition510RootLine secondBase s_le_N root) =
      raw.moleculeComponentEquiv (firstBase.1.data.incidence.moleculeComponentOfLine
        firstBase.1.wellFormed.lineEndWellFormed (definition510RootLine firstBase s_le_N root))
    exact (component.trans (congrArg
      (secondBase.1.data.incidence.moleculeComponentOfLine secondBase.1.wellFormed.lineEndWellFormed)
      rootLine)).symm

set_option maxHeartbeats 800000 in
/-- The exact allowed-set membership law formerly required as a field of
the physical equation-(5.25) naturality boundary. -/
theorem section5_allowed_mem_iff
    (iso : Definition510Equation525PhysicalExtensionalSourcePresentationIso first second)
    (two : 2 ≤ parameters.Lambda)
    (edge : Definition510PossibleOverlap (definition510Equation525PhysicalUnderlyingBase first.1)) :
    edge ∈ definition510PenroseAllowedSet
        (definition510Equation525PhysicalUnderlyingBase first.1)
        s_le_N parameters.Lambda two first.2.1 ↔
      iso.overlapEquiv edge ∈ definition510PenroseAllowedSet
        (definition510Equation525PhysicalUnderlyingBase second.1)
        s_le_N parameters.Lambda two second.2.1 := by
  classical
  let ordered := iso.section5_orderedPenroseIso
  let sourceAmbient := definition510PossibleOverlapSet
    (definition510Equation525PhysicalUnderlyingBase first.1)
  let targetAmbient := definition510PossibleOverlapSet
    (definition510Equation525PhysicalUnderlyingBase second.1)
  have ambient : ordered.mapEdges sourceAmbient = targetAmbient := by
    change Finset.univ.map iso.overlapEquiv.toEmbedding = Finset.univ
    simp
  have forest : ordered.mapEdges first.2.1.1 = second.2.1.1 := by
    change first.2.1.1.map iso.overlapEquiv.toEmbedding = second.2.1.1
    exact iso.forest_map
  have natural := RootedTruncatedPenroseData.OrderedIso.allowed_mem_iff_of_forest_eq
    (source := definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase first.1) s_le_N)
    (target := definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase second.1) s_le_N)
    ordered parameters.Lambda sourceAmbient targetAmbient two first.2.1 second.2.1 ambient forest edge
  simpa only [sourceAmbient, targetAmbient, ordered, section5_orderedPenroseIso,
    RelIso.coe_fn_mk, definition510PenroseAllowedSet, definition510SelectionForestRegime,
    RootedTruncatedPenroseData.RootedTruncatedPenroseCertificate.regime] using natural.symm

end Definition510Equation525PhysicalExtensionalSourcePresentationIso

/-- The physical source naturality boundary no longer needs an allowed-set
membership premise. Only the separate, genuinely dynamical factor law
remains; the combinatorial field is supplied by the proved selection. -/
theorem section5Equation525AllowedFactorNaturalityOfFactorEq
    {d N ell s : ℕ} {epsilon : ℝ} {tau : NNReal}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two : 2 ≤ parameters.Lambda)
    (boundaries : (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) → Definition510Equation525PhysicalSourceAllowedBoundary truncated source)
    (factor_eq : ∀
      (first second : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
      (iso : Definition510Equation525PhysicalExtensionalSourcePresentationIso first second)
      (edge : Definition510PossibleOverlap (definition510Equation525PhysicalUnderlyingBase first.1)),
      edge ∈ definition510PenroseAllowedSet
        (definition510Equation525PhysicalUnderlyingBase first.1) s_le_N parameters.Lambda two first.2.1 →
      ∀ z0 : Definition51FullConfiguration d N,
        (boundaries first).interaction.noninteractionFactor edge z0 =
          (boundaries second).interaction.noninteractionFactor (iso.overlapEquiv edge) z0) :
    Definition510Equation525PhysicalAllowedFactorNaturality truncated two boundaries where
  allowed_mem_iff _first _second iso edge := iso.section5_allowed_mem_iff two edge
  factor_eq := factor_eq

end
end Boltzmann.HardSphere
