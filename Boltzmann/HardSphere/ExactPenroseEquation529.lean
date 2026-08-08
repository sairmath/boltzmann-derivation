import Boltzmann.HardSphere.ExactPenroseEquation510
import Boltzmann.HardSphere.PenroseOperatorBridge
import Boltzmann.HardSphere.RootedPenroseMolecule

/-!
# The finite and operator algebra of equation (5.29)

Equation (5.29) is applied only after the components of `M_F` containing no
external root have been discarded.  Consequently the molecule denoted by
`M` in that equation is not the full creation target `M_F`.  This file keeps
the retained-molecule extraction as an explicit boundary and proves the
operator identity only relative to that boundary.

The common phase carrier is the exact one-based ambient configuration on
`[N]`.  The Definition-3.22 transport is first conjugated from its normalized
zero-based carrier to the retained particle subset, and is then lifted
fiberwise while the complementary coordinates are held fixed.  The
equation-(5.10) truncated indicator and every residual Definition-5.3
interaction factor therefore act on precisely the same type without
renumbering an arbitrary retained subset as `[|M|_p]`.  A Definition-5.3
context is required only on the support of its two reconstructed cluster
events; off that support the interaction is totalized by `False` and its
noninteraction factor by the neutral value `1`.

No existence of the retained molecule, no extraction from `M_F`, and no
positivity property of the associated transport is asserted here.  The last
section records the exact zero-one product estimate available before those
geometric and dynamical constructions are supplied.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

/-! ## The exact residual index and its retained edge-pair realization -/

/-- The literal finite carrier `AL'(F)` in equations (5.29)--(5.31). -/
abbrev Definition510AllowedPrimeIndex {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (two_le_Lambda : 2 ≤ Lambda)
    (F : Definition510SelectionForest base s_le_N Lambda) :=
  {overlap : Definition510PossibleOverlap base //
    overlap ∈ definition510PenroseAllowedPrime
      base s_le_N Lambda two_le_Lambda F}

noncomputable instance definition510AllowedPrimeIndexFintype
    {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
    (Lambda : ℕ) (two_le_Lambda : 2 ≤ Lambda)
    (F : Definition510SelectionForest base s_le_N Lambda) :
    Fintype (Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F) :=
  Fintype.ofFinite _

/-- A possible interaction in `AL'(F)`, realized by two exact deleted edges
of distinct clusters in one retained complete component and by concrete raw
edges in their standalone Definition-5.3 reconstructions.

Unlike `Definition57ExactJoinedPairCarrierRealization`, this structure has no
joining O-atom: an `AL'(F)` edge is a possible additional interaction, not an
O-atom already present in the selected forest. -/
structure Definition510RetainedPotentialPairRealization
    {n ell : ℕ} (retained : Definition57OneLayerMolecule ell)
    (clusters : Definition57ExactClusterReconstructionFamily n ell retained)
    where
  first : Definition57ExactClusterEdge retained
  second : Definition57ExactClusterEdge retained
  clusters_ne : first.1 ≠ second.1
  component_eq :
    definition57ExactComponentOfCluster retained.molecule first.1 =
      definition57ExactComponentOfCluster retained.molecule second.1
  firstEdge : (clusters.molecule first.1).data.incidence.Edge
  secondEdge : (clusters.molecule second.1).data.incidence.Edge
  firstEdge_eq :
    (clusters.realizes first.1).deletedEdgeEquiv
        ((clusters.molecule first.1).data.incidence.maximalOvSegmentOf
          firstEdge) = first.2
  secondEdge_eq :
    (clusters.realizes second.1).deletedEdgeEquiv
        ((clusters.molecule second.1).data.incidence.maximalOvSegmentOf
          secondEdge) = second.2

/-! ## The explicit retained-molecule and coordinate boundary -/

/-- The unresolved geometric boundary needed to interpret equation (5.29).

The retained molecule is a separate exact `F_Lambda` representative; it is
deliberately not set equal to a full iterated-creation target.  `lineEmbedding` and
`sourceDeletedEdge` express its coordinate and edge ancestry in the fixed
base C-molecule.  The two source equations ensure that each residual index is
realized by the corresponding canonically oriented base edge pair.

The field `regular` restricts the construction to the paper's regular family
`F in script F`.  Equation (5.22) then puts both endpoints of every member of
`AL'(F)` in one retained root-containing component.  The Case-2 error family
does not use equation (5.29); it is bounded by `O_1(1)` in the paper.

The remaining fields carry the source-facing data: equation (5.10)
supplies `1_M^{Lambda,Gamma}`, Definition 3.22 supplies `S_M`, and a fixed
Definition-5.3 context supplies each noninteraction factor on the support of
the two corresponding reconstructed cluster events.  The noninteraction
factor is exact only relative to the boundary's context choice: a
`Definition53InteractionContext` constrains its composed trajectory on the
current layer window alone, so two admissible choices differing in the free
pre-window segment may yield different factor values at the same ambient
configuration.  Pinning the factor to the canonical paper indicator
`1_{(M_j,e) ~/~ (M_j',e')}` requires a context-robustness law that is not
stated here.  Constructing these fields from the selected forest after
deleting non-root components is outside the present algebraic layer. -/
structure Definition510Equation529RetainedBoundary
    {N ell s d : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N) (Lambda : ℕ) (two_le_Lambda : 2 ≤ Lambda)
    (Gamma : ℕ) (F : Definition510SelectionForest base s_le_N Lambda)
    (epsilon : ℝ) (tau : PositiveLayerWidth) where
  regular : (definition510RootedTruncatedPenroseData base s_le_N)
    |>.AllRootComponentsSmall Lambda F.1
  retained : Definition57OneLayerMolecule ell
  retained_isF : Definition57ExactIsFRepresentative
    { Lambda := Lambda, Gamma := Gamma } ell s retained.molecule
  selectedOAtomEquiv : retained.molecule.data.incidence.OAtom ≃
    {overlap : Definition510PossibleOverlap base // overlap ∈ F.1}
  lineEmbedding : retained.molecule.data.incidence.Line ↪
    base.1.data.incidence.Line
  lineLabel_eq : ∀ line,
    retained.molecule.labels line =
      definition510BaseLineLabeling base (lineEmbedding line)
  sourceDeletedEdge : retained.molecule.data.incidence.CSkeletonEdge →
    base.1.data.incidence.Edge
  selectedOAtom_source_pair : ∀ atom,
    Sym2.map
        (fun endpoint : Definition57ExactClusterEdge retained ↦
          sourceDeletedEdge endpoint.2.1)
        (definition57ExactOAtomClusterEdgePair retained
          (retained.layerOAtom atom)) =
      Sym2.mk (selectedOAtomEquiv atom).1.firstEdge
        (selectedOAtomEquiv atom).1.secondEdge
  sourceDeletedEdge_on_line : ∀ deletedEdge line,
    Definition57DeletedEdgeOnLine retained.molecule.data deletedEdge line →
      base.1.data.incidence.lineOfEdge (sourceDeletedEdge deletedEdge) =
        lineEmbedding line
  rule : Definition51ModifiedEvolutionRule d N epsilon
  truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau.1 Lambda Gamma rule
  equation510Boundary : Definition57ExactEquation510CarrierBoundary
    N ell retained
  associated : Definition57AssociatedTransportRealization
    d ell retained epsilon tau
  allowedPrimePair :
    Definition510AllowedPrimeIndex base s_le_N Lambda two_le_Lambda F →
      Definition510RetainedPotentialPairRealization retained
        equation510Boundary.clusters
  allowedPrimePair_first_source : ∀ index,
    sourceDeletedEdge (allowedPrimePair index).first.2.1 =
      index.1.firstEdge
  allowedPrimePair_second_source : ∀ index,
    sourceDeletedEdge (allowedPrimePair index).second.2.1 =
      index.1.secondEdge
  interactionContext : ∀
      (z0 : Definition51FullConfiguration d N)
      (index : Definition510AllowedPrimeIndex
        base s_le_N Lambda two_le_Lambda F),
    Definition53TruncatedMoleculeEvent truncated
        (equation510Boundary.clusters.molecule
          (allowedPrimePair index).first.1) z0 →
      Definition53TruncatedMoleculeEvent truncated
        (equation510Boundary.clusters.molecule
          (allowedPrimePair index).second.1) z0 →
        Definition57FixedInteractionContext truncated
          (equation510Boundary.clusters.molecule
            (allowedPrimePair index).first.1)
          (equation510Boundary.clusters.molecule
            (allowedPrimePair index).second.1) z0

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
  {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
  {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
  {F : Definition510SelectionForest base s_le_N Lambda}
  {epsilon : ℝ} {tau : PositiveLayerWidth}

/-- Every residual `AL'(F)` index is internal to one root-containing selected
component.  This is the exact regular-family content of equation (5.22). -/
theorem allowedPrime_internalToRootedComponent
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F) :
    (definition510RootedTruncatedPenroseData base s_le_N)
      |>.EdgeInternalToRootedComponent F.1 index.1 :=
  definition510Equation522 base s_le_N Lambda two_le_Lambda F
    realization.regular index.2

/-- Lift an operator on a selected particle subset to the full ambient
configuration carrier.  At a full evaluation point, the complementary
coordinates are frozen and the selected coordinates are the only variables
seen by `operator`. -/
def liftPartialLinearOperator
    (lambda : Definition51ParticleSubset N)
    (operator : Definition57LinearOperator
      (Definition51PartialConfiguration d lambda)) :
    Definition57LinearOperator (Definition51FullConfiguration d N) where
  toFun f := fun z0 ↦
    operator
      (fun selected ↦ f (definition51MergeConfiguration lambda selected
        (definition51RestrictComplementConfiguration lambda z0)))
      (definition51RestrictConfiguration lambda z0)
  map_add' first second := by
    funext z0
    have hfunction :
        (fun selected ↦ (first + second)
          (definition51MergeConfiguration lambda selected
            (definition51RestrictComplementConfiguration lambda z0))) =
          (fun selected ↦ first
              (definition51MergeConfiguration lambda selected
                (definition51RestrictComplementConfiguration lambda z0))) +
            (fun selected ↦ second
              (definition51MergeConfiguration lambda selected
                (definition51RestrictComplementConfiguration lambda z0))) := by
      rfl
    rw [hfunction, map_add]
    rfl
  map_smul' scalar f := by
    funext z0
    have hfunction :
        (fun selected ↦ (scalar • f)
          (definition51MergeConfiguration lambda selected
            (definition51RestrictComplementConfiguration lambda z0))) =
          scalar • (fun selected ↦ f
            (definition51MergeConfiguration lambda selected
              (definition51RestrictComplementConfiguration lambda z0))) := by
      rfl
    rw [hfunction, map_smul]
    rfl

/-- The common exact one-based phase carrier used by all three composed
operators in equation (5.29). -/
abbrev Phase
    (_realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau) :=
  Definition51FullConfiguration d N

/-- The retained subset carrier supplied by the exact equation-(5.10)
ambient realization. -/
abbrev RetainedPhase
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau) :=
  Definition51PartialConfiguration d
    realization.equation510Boundary.ambient.particleSet

/-- Exact coordinate equivalence from retained physical labels to the
normalized `Fin |M|_p` carrier of the associated transport. -/
def retainedPhaseEquiv
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau) :
    realization.RetainedPhase ≃
      Boltzmann.Configuration d
        realization.retained.molecule.data.incidence.lineCount :=
  finiteLabelConfigurationEquiv
    (realization.equation510Boundary.ambient.lineLabelEquiv.symm.trans
      Identity.equivFin)

/-- The exact Definition-3.22 transport on retained physical coordinates. -/
def transportOnRetainedPhase
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau) :
    Definition57LinearOperator realization.RetainedPhase :=
  definition57ConjugateLinearOperator realization.retainedPhaseEquiv.symm
    realization.associated.transportOperator

/-- The exact Definition-3.22 transport on the common ambient carrier.
Complementary particle coordinates are held fixed by the fiberwise lift. -/
def transportOnPhase
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau) :
    Definition57LinearOperator (realization.Phase) :=
  liftPartialLinearOperator
    realization.equation510Boundary.ambient.particleSet
    realization.transportOnRetainedPhase

/-- The exact certified-boundary equation-(5.10) multiplier
`1_M^{Lambda,Gamma}` on the common carrier. -/
def truncatedIndicator
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau) :
    Definition57Function realization.Phase :=
  definition57ExactTruncatedMoleculeIndicator realization.truncated
    realization.retained realization.equation510Boundary

/-- The first reconstructed cluster event on whose support Definition 5.3's
edge-interaction predicate is defined. -/
def allowedPrimeFirstClusterEvent
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F)
    (z0 : realization.Phase) : Prop :=
  Definition53TruncatedMoleculeEvent realization.truncated
    (realization.equation510Boundary.clusters.molecule
      (realization.allowedPrimePair index).first.1) z0

/-- The second reconstructed cluster event on whose support Definition 5.3's
edge-interaction predicate is defined. -/
def allowedPrimeSecondClusterEvent
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F)
    (z0 : realization.Phase) : Prop :=
  Definition53TruncatedMoleculeEvent realization.truncated
    (realization.equation510Boundary.clusters.molecule
      (realization.allowedPrimePair index).second.1) z0

/-- If the exact equation-(5.10) multiplier is one, every residual pair's two
reconstructed cluster events hold.  Thus the neutral off-support
totalization is never used on the support of equation (5.29). -/
theorem allowedPrimeClusterEvents_of_truncatedIndicator_eq_one
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (z0 : realization.Phase)
    (hone : realization.truncatedIndicator z0 = 1) :
    ∀ index : Definition510AllowedPrimeIndex
        base s_le_N Lambda two_le_Lambda F,
      realization.allowedPrimeFirstClusterEvent index z0 ∧
        realization.allowedPrimeSecondClusterEvent index z0 := by
  have hevent : Definition57ExactTruncatedMoleculeEvent
      realization.truncated realization.retained
        realization.equation510Boundary z0 := by
    apply (definition57ExactTruncatedMoleculeIndicator_eq_one_iff
      realization.truncated realization.retained
        realization.equation510Boundary z0).mp
    exact hone
  intro index
  exact ⟨hevent.1 (realization.allowedPrimePair index).first.1,
    hevent.1 (realization.allowedPrimePair index).second.1⟩

/-- The exact Definition-5.3 interaction event for one member of `AL'(F)`,
totalized by `False` off the support of its two reconstructed cluster
indicators.  This is the source-compatible totalization used after the
equation-(5.10) multiplier in equation (5.29). -/
def allowedPrimeInteraction
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F)
    (z0 : realization.Phase) : Prop := by
  classical
  exact if hfirst : realization.allowedPrimeFirstClusterEvent index z0 then
    if hsecond : realization.allowedPrimeSecondClusterEvent index z0 then
      Definition53EdgeInteraction
        ((realization.interactionContext z0 index hfirst hsecond)
          |>.toDefinition53InteractionContext)
        (realization.allowedPrimePair index).firstEdge
        (realization.allowedPrimePair index).secondEdge
    else False
  else False

/-- The zero-one interaction indicator for one residual possible overlap. -/
def allowedPrimeInteractionIndicator
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F)
    (z0 : realization.Phase) : ℝ :=
  penroseEventIndicator (realization.allowedPrimeInteraction index z0)

/-- Definition 5.3's noninteraction factor on the support of its two cluster
events, totalized by `1` off that support.  The off-support value is the
neutral product factor and is immaterial after multiplication by the exact
equation-(5.10) indicator. -/
def allowedPrimeNoninteractionFactor
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F)
    (z0 : realization.Phase) : ℝ := by
  classical
  exact if hfirst : realization.allowedPrimeFirstClusterEvent index z0 then
    if hsecond : realization.allowedPrimeSecondClusterEvent index z0 then
      definition53EdgeNoninteractionIndicator
        ((realization.interactionContext z0 index hfirst hsecond)
          |>.toDefinition53InteractionContext)
        (realization.allowedPrimePair index).firstEdge
        (realization.allowedPrimePair index).secondEdge
    else 1
  else 1

/-- The pointwise product
`product_(o in AL'(F)) 1_(A_o^c)` from equation (5.29). -/
def allowedPrimeNoninteractionMultiplier
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau) :
    Definition57Function realization.Phase :=
  fun z0 ↦ ∏ index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F,
    (1 - realization.allowedPrimeInteractionIndicator index z0)

/-- On the support of both reconstructed cluster events, the total factor is
literally Definition 5.3's noninteraction indicator. -/
theorem allowedPrimeNoninteractionFactor_eq_definition53
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F)
    (z0 : realization.Phase)
    (hfirst : realization.allowedPrimeFirstClusterEvent index z0)
    (hsecond : realization.allowedPrimeSecondClusterEvent index z0) :
    realization.allowedPrimeNoninteractionFactor index z0 =
      definition53EdgeNoninteractionIndicator
        ((realization.interactionContext z0 index hfirst hsecond)
          |>.toDefinition53InteractionContext)
        (realization.allowedPrimePair index).firstEdge
        (realization.allowedPrimePair index).secondEdge := by
  classical
  simp [allowedPrimeNoninteractionFactor, hfirst, hsecond]

/-- The complement of the totalized interaction indicator is exactly the
totalized noninteraction factor, both on and off cluster support. -/
theorem one_sub_allowedPrimeInteractionIndicator_eq_noninteractionFactor
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F)
    (z0 : realization.Phase) :
    1 - realization.allowedPrimeInteractionIndicator index z0 =
      realization.allowedPrimeNoninteractionFactor index z0 := by
  classical
  by_cases hfirst : realization.allowedPrimeFirstClusterEvent index z0
  · by_cases hsecond : realization.allowedPrimeSecondClusterEvent index z0
    · let context :=
        (realization.interactionContext z0 index hfirst hsecond)
          |>.toDefinition53InteractionContext
      by_cases hnon : Definition53EdgeNoninteraction context
          (realization.allowedPrimePair index).firstEdge
          (realization.allowedPrimePair index).secondEdge
      · simp [allowedPrimeInteractionIndicator, allowedPrimeInteraction,
          allowedPrimeNoninteractionFactor, hfirst, hsecond,
          penroseEventIndicator, Definition53EdgeInteraction,
          definition53EdgeNoninteractionIndicator, context, hnon]
      · simp [allowedPrimeInteractionIndicator, allowedPrimeInteraction,
          allowedPrimeNoninteractionFactor, hfirst, hsecond,
          penroseEventIndicator, Definition53EdgeInteraction,
          definition53EdgeNoninteractionIndicator, context, hnon]
    · simp [allowedPrimeInteractionIndicator, allowedPrimeInteraction,
        allowedPrimeNoninteractionFactor, hfirst, hsecond,
        penroseEventIndicator]
  · simp [allowedPrimeInteractionIndicator, allowedPrimeInteraction,
      allowedPrimeNoninteractionFactor, hfirst, penroseEventIndicator]

/-- The whole `AL'(F)` multiplier is exactly the finite product of the
source-compatible total noninteraction factors. -/
theorem allowedPrimeNoninteractionMultiplier_eq_product
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (z0 : realization.Phase) :
    realization.allowedPrimeNoninteractionMultiplier z0 =
      ∏ index : Definition510AllowedPrimeIndex
          base s_le_N Lambda two_le_Lambda F,
        realization.allowedPrimeNoninteractionFactor index z0 := by
  apply Finset.prod_congr rfl
  intro index _
  exact realization
    |>.one_sub_allowedPrimeInteractionIndicator_eq_noninteractionFactor
      index z0

/-- On simultaneous cluster support, the residual multiplier is the literal
finite product of Definition-5.3 noninteraction indicators. -/
theorem allowedPrimeNoninteractionMultiplier_eq_definition53_product
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (z0 : realization.Phase)
    (hsupport : ∀ index : Definition510AllowedPrimeIndex
        base s_le_N Lambda two_le_Lambda F,
      realization.allowedPrimeFirstClusterEvent index z0 ∧
        realization.allowedPrimeSecondClusterEvent index z0) :
    realization.allowedPrimeNoninteractionMultiplier z0 =
      ∏ index : Definition510AllowedPrimeIndex
          base s_le_N Lambda two_le_Lambda F,
        definition53EdgeNoninteractionIndicator
          ((realization.interactionContext z0 index
              (hsupport index).1 (hsupport index).2)
            |>.toDefinition53InteractionContext)
          (realization.allowedPrimePair index).firstEdge
          (realization.allowedPrimePair index).secondEdge := by
  rw [realization.allowedPrimeNoninteractionMultiplier_eq_product]
  apply Finset.prod_congr rfl
  intro index _
  exact realization.allowedPrimeNoninteractionFactor_eq_definition53
    index z0 (hsupport index).1 (hsupport index).2

/-- On the support of the exact equation-(5.10) multiplier, the residual
multiplier is the literal Definition-5.3 noninteraction product without an
additional support assumption. -/
theorem allowedPrimeNoninteractionMultiplier_eq_definition53_product_of_truncatedIndicator_eq_one
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (z0 : realization.Phase)
    (hone : realization.truncatedIndicator z0 = 1) :
    realization.allowedPrimeNoninteractionMultiplier z0 =
      ∏ index : Definition510AllowedPrimeIndex
          base s_le_N Lambda two_le_Lambda F,
        definition53EdgeNoninteractionIndicator
          ((realization.interactionContext z0 index
              (realization.allowedPrimeClusterEvents_of_truncatedIndicator_eq_one
                z0 hone index).1
              (realization.allowedPrimeClusterEvents_of_truncatedIndicator_eq_one
                z0 hone index).2)
            |>.toDefinition53InteractionContext)
          (realization.allowedPrimePair index).firstEdge
          (realization.allowedPrimePair index).secondEdge :=
  realization.allowedPrimeNoninteractionMultiplier_eq_definition53_product
    z0 (realization.allowedPrimeClusterEvents_of_truncatedIndicator_eq_one
      z0 hone)

/-- The retained molecule contains exactly one O-atom for each selected
forest edge, as certified by the explicit extraction boundary. -/
theorem retained_overlapAtomNumber_eq_selected_card
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau) :
    realization.retained.molecule.data.incidence.overlapAtomNumber =
      F.1.card := by
  rw [RawIncidence.overlapAtomNumber,
    ← realization.retained.molecule.data.incidence
      |>.deletedClusterGraph_edge_card_eq_overlapAtoms_card]
  calc
    Fintype.card realization.retained.molecule.data.incidence.OAtom =
        Fintype.card
          {overlap : Definition510PossibleOverlap base // overlap ∈ F.1} :=
      Fintype.card_congr realization.selectedOAtomEquiv
    _ = F.1.card := Fintype.card_coe _

/-- The O-atom sign of the retained molecule is the selected-forest sign.
This does not identify the retained molecule with the full creation target. -/
theorem retained_overlapAtomSign_eq_selected_sign
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau) :
    overlapAtomSign realization.retained.molecule.data =
      (-1 : ℝ) ^ F.1.card := by
  rw [overlapAtomSign,
    realization.retained_overlapAtomNumber_eq_selected_card]

/-! ## The artificial operator and exact equation (5.29) -/

/-- The artificial Penrose operator of equation (5.29), with the composition
order stored literally as

`(-1)^|M|_O S_M o 1_M^{Lambda,Gamma} o product_(o in AL'(F)) 1_(A_o^c)`.

All multiplication and transport operators act on `Phase`. -/
def artificialPenroseOperator
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau) :
    Definition57LinearOperator realization.Phase :=
  overlapAtomSign realization.retained.molecule.data •
    realization.transportOnPhase.comp
      ((definition57MultiplicationOperator realization.truncatedIndicator).comp
        (definition57MultiplicationOperator
          realization.allowedPrimeNoninteractionMultiplier))

/-- Operator-level equation (5.29), displayed to make the two right-to-left
multiplication steps and the final transport composition explicit. -/
theorem artificialPenroseOperator_eq_ordered_composition
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau) :
    realization.artificialPenroseOperator =
      overlapAtomSign realization.retained.molecule.data •
        realization.transportOnPhase.comp
          ((definition57MultiplicationOperator
              realization.truncatedIndicator).comp
            (definition57MultiplicationOperator
              realization.allowedPrimeNoninteractionMultiplier)) :=
  rfl

/-- Pointwise equation (5.29) on the common exact phase carrier.  The
innermost multiplier is evaluated first, then `1_M^{Lambda,Gamma}`, and then
`S_M`. -/
theorem artificialPenroseOperator_apply
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (f : Definition57Function realization.Phase)
    (z0 : realization.Phase) :
    realization.artificialPenroseOperator f z0 =
      overlapAtomSign realization.retained.molecule.data *
        realization.transportOnPhase
          (fun z ↦ realization.truncatedIndicator z *
            (realization.allowedPrimeNoninteractionMultiplier z * f z)) z0 := by
  rfl

/-- Equation (5.29) with the sign rewritten as the selected-forest parity.
The rewrite uses only the boundary's O-atom equivalence. -/
theorem definition510Equation529AtRetainedBoundary
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (f : Definition57Function realization.Phase)
    (z0 : realization.Phase) :
    realization.artificialPenroseOperator f z0 =
      (-1 : ℝ) ^ F.1.card *
        realization.transportOnPhase
          (fun z ↦ realization.truncatedIndicator z *
            (realization.allowedPrimeNoninteractionMultiplier z * f z)) z0 := by
  rw [realization.artificialPenroseOperator_apply,
    realization.retained_overlapAtomSign_eq_selected_sign]

/-- Fully expanded coordinate form of (5.29).  This theorem shows exactly
where the canonical one-based/zero-based configuration equivalence is used
to evaluate the Definition-3.22 transport. -/
theorem definition510Equation529AtRetainedBoundary_coordinate_expanded
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (f : Definition57Function realization.Phase)
    (z0 : realization.Phase) :
    realization.artificialPenroseOperator f z0 =
      (-1 : ℝ) ^ F.1.card *
        realization.associated.transportOperator
          (definition57PullbackFunction
            realization.retainedPhaseEquiv.symm
            (fun selected ↦
              let z := definition51MergeConfiguration
                realization.equation510Boundary.ambient.particleSet selected
                (definition51RestrictComplementConfiguration
                  realization.equation510Boundary.ambient.particleSet z0)
              realization.truncatedIndicator z *
                (realization.allowedPrimeNoninteractionMultiplier z * f z)))
          (realization.retainedPhaseEquiv
            (definition51RestrictConfiguration
              realization.equation510Boundary.ambient.particleSet z0)) := by
  rw [realization.definition510Equation529AtRetainedBoundary]
  rfl

/-! ## The pointwise estimate available before transport positivity -/

/-- The exact zero-one product estimate used after equation (5.31).  Its
right-hand side has one Definition-5.3 interaction indicator for every
member of `AL'(F)`. -/
theorem allowedPrimeNoninteractionMultiplier_sub_one_le_sum
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (z0 : realization.Phase) :
    |realization.allowedPrimeNoninteractionMultiplier z0 - 1| ≤
      ∑ index : Definition510AllowedPrimeIndex
        base s_le_N Lambda two_le_Lambda F,
        realization.allowedPrimeInteractionIndicator index z0 := by
  simpa [allowedPrimeNoninteractionMultiplier,
    allowedPrimeInteractionIndicator] using
    (penrose_indicatorProduct_sub_one_le_sum
      (A := (Finset.univ : Finset (Definition510AllowedPrimeIndex
        base s_le_N Lambda two_le_Lambda F)))
      (event := fun index ↦ realization.allowedPrimeInteraction index z0))

/-- Multiplying the preceding estimate by the absolute truncated indicator
isolates the complete pointwise input error before `S_M` is applied.  Passing
this estimate through the transport, as required for (5.12) and (5.13),
still needs the dynamical positivity/domination results not asserted here. -/
theorem truncatedTimesAllowedPrime_sub_truncated_le
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (z0 : realization.Phase) :
    |realization.truncatedIndicator z0 *
          realization.allowedPrimeNoninteractionMultiplier z0 -
        realization.truncatedIndicator z0| ≤
      |realization.truncatedIndicator z0| *
        ∑ index : Definition510AllowedPrimeIndex
          base s_le_N Lambda two_le_Lambda F,
          realization.allowedPrimeInteractionIndicator index z0 := by
  have h := realization.allowedPrimeNoninteractionMultiplier_sub_one_le_sum z0
  have hnonnegative : 0 ≤ |realization.truncatedIndicator z0| := abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_left h hnonnegative
  rw [← abs_mul] at hmul
  calc
    |realization.truncatedIndicator z0 *
          realization.allowedPrimeNoninteractionMultiplier z0 -
        realization.truncatedIndicator z0| =
        |realization.truncatedIndicator z0 *
          (realization.allowedPrimeNoninteractionMultiplier z0 - 1)| := by
      congr 1
      ring
    _ ≤ _ := hmul

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
