module

public import Boltzmann.HardSphere.Section5ActualAEInteractions
public import Boltzmann.HardSphere.Section5ActualAEGeometricHistory
public import Boltzmann.HardSphere.ExactPenroseEquation510PaperOrderFactorBoundary

/-!
# The literal three factors of (5.10) on actual AE subset dynamics

Every joined-pair index and O-atom index is the original one. Positive
interaction is the exact complement of the actual Definition-5.3 no-overlap
or truncated-overlap disjunction. The selected O times are genuine contacts
on both original edge carriers; the last factor is the original 1_prec.
The total representative uses zero off pair support, exactly as the earlier
paper-side definition. Choice independence is a separate theorem. Nonzero
full support directly consumes the proved actual closed geometric history;
no initial partition or legacy total realization is postulated.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (boundary : Definition57ExactEquation510CarrierBoundary N ell M)

/-- The original joined-pair presentation supplies its genuine disjoint
reconstructed C-molecules. This is constructed from the physical partition. -/
def joinedPairMolecules (pair : Definition57ExactJoinedClusterEdgePair M) :
    Definition53DisjointMoleculePair N ell where
  first := boundary.clusters.molecule (boundary.joinedPair pair).first.1
  second := boundary.clusters.molecule (boundary.joinedPair pair).second.1
  particleSets_disjoint := by
    have disjoint := (definition57PhysicalClusterSubsets M boundary).pairwise_disjoint
      (Fintype.equivFin _ (boundary.joinedPair pair).first.1)
      (Fintype.equivFin _ (boundary.joinedPair pair).second.1)
      ((Fintype.equivFin _).injective.ne (boundary.joinedPair pair).clusters_ne)
    simpa only [definition57PhysicalClusterSubsets, Equiv.symm_apply_apply] using disjoint

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)

/-- A genuine actual Definition-5.3 interaction of the exact two edges. -/
structure JoinedPairInteractionWitness (pair : Definition57ExactJoinedClusterEdgePair M) where
  context : EdgeContext hd positive Lambda Gamma tau (joinedPairMolecules M boundary pair) initial
  interaction : EdgeInteraction context (boundary.joinedPair pair).firstEdge
    (boundary.joinedPair pair).secondEdge

/-- The original multiplicity-free joined-pair interaction event. -/
def JoinedPairInteractionEvent (pair : Definition57ExactJoinedClusterEdgePair M) : Prop :=
  Nonempty (JoinedPairInteractionWitness M boundary hd positive Lambda Gamma tau initial pair)

/-- Actual individual O-atom contact times; the original order condition is
kept separate. No first-contact or order certificate is inserted. -/
structure PaperOverlapTimeRealization (indexing : Definition57ExactPaperOAtomIndexing M) where
  interaction : (atom : Definition57LayerOAtom M) →
    JoinedPairInteractionWitness M boundary hd positive Lambda Gamma tau initial (indexing.joinedPair atom)
  overlapTime : Definition57LayerOAtom M → ℝ≥0
  actualPrecollision : ∀ atom,
    EdgePrecollisionAt (interaction atom).context
      (boundary.joinedPair (indexing.joinedPair atom)).firstEdge
      (boundary.joinedPair (indexing.joinedPair atom)).secondEdge (overlapTime atom)

variable {M boundary hd positive Lambda Gamma tau initial}

/-- Every actual time realization supplies all original second factors. -/
theorem PaperOverlapTimeRealization.pairEvent
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (times : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing)
    (pair : Definition57ExactJoinedClusterEdgePair M) :
    JoinedPairInteractionEvent M boundary hd positive Lambda Gamma tau initial pair := by
  obtain ⟨atom, rfl⟩ := indexing.joinedPair_surjective pair
  exact ⟨times.interaction atom⟩

private def paperTimeRealizationOfEvents (indexing : Definition57ExactPaperOAtomIndexing M)
    (events : ∀ pair : Definition57ExactJoinedClusterEdgePair M,
      JoinedPairInteractionEvent M boundary hd positive Lambda Gamma tau initial pair) :
    PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing where
  interaction atom := Classical.choice (events (indexing.joinedPair atom))
  overlapTime atom := Classical.choose
    (Classical.choice (events (indexing.joinedPair atom))).interaction.naturalOverlap
  actualPrecollision atom := Classical.choose_spec
    (Classical.choice (events (indexing.joinedPair atom))).interaction.naturalOverlap

/-- Genuine time realizations exist exactly on the actual joined-pair
support, including the empty O-atom case. -/
theorem paperOverlapTimeRealization_nonempty_iff_pairEvents
    (indexing : Definition57ExactPaperOAtomIndexing M) :
    Nonempty (PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing) ↔
      ∀ pair, JoinedPairInteractionEvent M boundary hd positive Lambda Gamma tau initial pair := by
  constructor
  · rintro ⟨times⟩
    exact times.pairEvent
  · exact fun events => ⟨paperTimeRealizationOfEvents indexing events⟩

/-- Positive interaction forces the actual truncation guard to accept every
selected genuine O contact on the same composed union prefix. -/
theorem PaperOverlapTimeRealization.governingValue_eq_true
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (times : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing)
    (atom : Definition57LayerOAtom M) :
    rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma
      (composedUnionTrajectory hd positive Lambda Gamma
        (joinedPairMolecules M boundary (indexing.joinedPair atom)) initial)
      (times.overlapTime atom)
      ((joinedPairMolecules M boundary (indexing.joinedPair atom)).edgeParticlePair
        (boundary.joinedPair (indexing.joinedPair atom)).firstEdge
        (boundary.joinedPair (indexing.joinedPair atom)).secondEdge) = true := by
  cases value : rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma
      (composedUnionTrajectory hd positive Lambda Gamma
        (joinedPairMolecules M boundary (indexing.joinedPair atom)) initial)
      (times.overlapTime atom)
      ((joinedPairMolecules M boundary (indexing.joinedPair atom)).edgeParticlePair
        (boundary.joinedPair (indexing.joinedPair atom)).firstEdge
        (boundary.joinedPair (indexing.joinedPair atom)).secondEdge) with
  | false => exact ((times.interaction atom).interaction
      (Or.inr ⟨times.overlapTime atom, times.actualPrecollision atom, value⟩)).elim
  | true => rfl

variable (M boundary hd positive Lambda Gamma tau)

/-- The literal original three-factor product, on a genuine realization of
its O times: deleted clusters, joined edge pairs, and original 1_prec. -/
def paperWeightAtRealization {initial : Definition51FullConfiguration d N}
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (times : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing) : ℝ :=
  clusterSupportIndicator M boundary hd positive Lambda Gamma tau initial *
    (∏ pair : Definition57ExactJoinedClusterEdgePair M,
      definition57PropositionIndicator
        (JoinedPairInteractionEvent M boundary hd positive Lambda Gamma tau initial pair)) *
    definition57PropositionIndicator (Definition57OverlapOrderEvent M times.overlapTime)

/-- The actual raw representative of all three original paper factors,
zero off joined-pair support. AE choice independence is proved separately. -/
def paperWeight (initial : Definition51FullConfiguration d N)
    (indexing : Definition57ExactPaperOAtomIndexing M) : ℝ :=
  if existsTimes : Nonempty
      (PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing) then
    paperWeightAtRealization M boundary hd positive Lambda Gamma tau (Classical.choice existsTimes)
  else 0

/-- Nonzero FULL three-factor support supplies the actual first factor;
no paper partition or construction of an event from an arbitrary T input. -/
theorem paperWeight_ne_zero_clusterSupport (initial : Definition51FullConfiguration d N)
    (indexing : Definition57ExactPaperOAtomIndexing M)
    (supported : paperWeight M boundary hd positive Lambda Gamma tau initial indexing ≠ 0) :
    clusterSupportIndicator M boundary hd positive Lambda Gamma tau initial ≠ 0 := by
  unfold paperWeight at supported
  split at supported
  next existsTimes =>
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp supported).1).1
  next => exact (supported rfl).elim

/-- ONE original physical-input AE set works for every original O indexing
and every supported full paper weight. Its selected geometric flow equals
the SAME actual subset product throughout the CLOSED one-layer window. -/
theorem ae_physicalCreatedPaperWeight_geometric_history
    {s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (tauPositive : PositiveLayerWidth)
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N) :
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ indexing : Definition57ExactPaperOAtomIndexing M,
        paperWeight M boundary.toExactBoundary hd positive parameters.Lambda parameters.Gamma
          tauPositive.1 initial indexing ≠ 0 →
        ∀ query ≤ tauPositive.1,
          Definition317ActualGeometricDynamics.geometricTrajectory boundary.clusters.globalDeletion
            Identity.equivFin hd positive tauPositive (chart initial) query =
          physicalClusterProductTrajectory M boundary.toExactBoundary hd positive
            parameters.Lambda parameters.Gamma initial query := by
  filter_upwards [ae_physicalCreatedClusterSupport_geometric_history hd positive tauPositive target]
    with initial closed
  intro indexing supported
  exact closed (paperWeight_ne_zero_clusterSupport _ _ hd positive _ _ _ initial indexing supported)

end
end Boltzmann.HardSphere.Section5ActualAE
