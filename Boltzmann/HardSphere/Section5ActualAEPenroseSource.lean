module

public import Boltzmann.HardSphere.Section5ActualAEPaperTimeChoice
public import Boltzmann.HardSphere.ExactPenroseEquation527CanonicalBoundary
public import Boltzmann.HardSphere.Section5PhysicalEquation525PaperSource

/-!
# Actual source with the original Penrose AL(F) multiplier

The exact canonical component restrictions construct both molecules and
both represented edges for each ORIGINAL possible-overlap index. Their
actual Definition-5.3 interaction event is used in every original AL(F)
factor, with the original neutral value off the two component events.
The pure proved Penrose product split is reused on these concrete events.
The original forest sign and full paper weight are retained in the source
weight. Its nonzero support consumes the actual closed geometric history.
No arbitrary replacement multiplier, external context builder or initial
partition producer is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)

/-- The component containing an original source edge, with the existing
canonical full singleton-component realization. -/
abbrev componentMolecule (edge : base.1.data.incidence.Edge) :=
  definition510Equation527ComponentMoleculeOfEdge
    (definition55CanonicalIndexedComponentFamily base) edge

/-- The genuine image of the ORIGINAL source edge under the canonical full
component restriction, not a freely selected edge on its particle line. -/
def componentEdge (edge : base.1.data.incidence.Edge) :
    (componentMolecule base edge).data.incidence.Edge :=
  (definition55Canonical_componentRestriction base
    (definition510Equation527ComponentIndexOfEdge
      (definition55CanonicalIndexedComponentFamily base) edge)).edgeEquiv
    ⟨edge, by
      rw [base.1.data.mem_edgesInMoleculeComponents_iff]
      unfold MoleculeData.EdgeInMoleculeComponents
      simp [definition510Equation527ComponentIndexOfEdge]⟩

/-- Physical source labels are preserved by the constructed exact edge map. -/
theorem componentEdge_particleLabel (edge : base.1.data.incidence.Edge) :
    (componentMolecule base edge).particleLabel
        ((componentMolecule base edge).data.incidence.lineOfEdge (componentEdge base edge)) =
      base.1.particleLabel (base.1.data.incidence.lineOfEdge edge) := by
  unfold componentEdge
  rw [(definition55Canonical_componentRestriction base
    (definition510Equation527ComponentIndexOfEdge
      (definition55CanonicalIndexedComponentFamily base) edge)).lineOfEdge_map]
  exact definition55Canonical_componentLineLabel base _ _

/-- The actual canonical pair for one original possible-overlap index. -/
def possibleOverlapMolecules (overlap : Definition510PossibleOverlap base) :
    Definition53DisjointMoleculePair N ell where
  first := componentMolecule base overlap.firstEdge
  second := componentMolecule base overlap.secondEdge
  particleSets_disjoint := definition55Canonical_overlapParticleSets_disjoint base overlap

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : ℝ≥0)

/-- The genuine possible-overlap event: both actual component reductions
and the exact original edge interaction. It is false off component support. -/
def PossibleOverlapInteraction (overlap : Definition510PossibleOverlap base)
    (initial : Definition51FullConfiguration d N) : Prop :=
  ∃ context : EdgeContext hd positive Lambda Gamma tau (possibleOverlapMolecules base overlap) initial,
    EdgeInteraction context (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge)

/-- Actual Definition-5.3 noninteraction, with the original neutral
extension off simultaneous component support. -/
def possibleOverlapNoninteractionFactor (overlap : Definition510PossibleOverlap base)
    (initial : Definition51FullConfiguration d N) : ℝ :=
  1 - definition57PropositionIndicator
    (PossibleOverlapInteraction base hd positive Lambda Gamma tau overlap initial)

/-- Off either actual component event the noninteraction factor is neutral. -/
theorem possibleOverlapNoninteractionFactor_eq_one_of_not_events
    (overlap : Definition510PossibleOverlap base) (initial : Definition51FullConfiguration d N)
    (unsupported : ¬ (actualMoleculeEvent hd positive Lambda Gamma tau
        (componentMolecule base overlap.firstEdge) initial ∧
      actualMoleculeEvent hd positive Lambda Gamma tau
        (componentMolecule base overlap.secondEdge) initial)) :
    possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau overlap initial = 1 := by
  have absent : ¬ PossibleOverlapInteraction base hd positive Lambda Gamma tau overlap initial := by
    rintro ⟨context, _⟩
    exact unsupported ⟨⟨context.firstReduction⟩, ⟨context.secondReduction⟩⟩
  simp [possibleOverlapNoninteractionFactor, definition57PropositionIndicator, absent]

/-- On BOTH actual component events, the total factor is exactly the
original no-overlap OR truncated-overlap indicator for ANY actual witnesses.
No context builder or semantic certificate is assumed. -/
theorem possibleOverlapNoninteractionFactor_eq_definition53
    (overlap : Definition510PossibleOverlap base) (initial : Definition51FullConfiguration d N)
    (context : EdgeContext hd positive Lambda Gamma tau (possibleOverlapMolecules base overlap) initial) :
    possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau overlap initial =
      if EdgeNoninteraction context (componentEdge base overlap.firstEdge)
          (componentEdge base overlap.secondEdge) then 1 else 0 := by
  have event : PossibleOverlapInteraction base hd positive Lambda Gamma tau overlap initial ↔
      EdgeInteraction context (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge) := by
    constructor
    · rintro ⟨other, interaction⟩
      exact (edgeInteraction_context_iff other context _ _).mp interaction
    · exact fun interaction => ⟨context, interaction⟩
  unfold possibleOverlapNoninteractionFactor
  rw [propext event]
  unfold definition57PropositionIndicator EdgeInteraction
  split_ifs <;> norm_num at *

/-- The original rooted Penrose AL(F) product on its genuine possible
interactions, with the concrete actual component/edge events above. -/
def allowedNoninteractionMultiplier {s : ℕ} (s_le_N : s ≤ N) (two : 2 ≤ Lambda)
    (forest : Definition510SelectionForest base s_le_N Lambda)
    (initial : Definition51FullConfiguration d N) : ℝ :=
  ∏ overlap ∈ definition510PenroseAllowedSet base s_le_N Lambda two forest,
    possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau overlap initial

/-- The existing pure Penrose decomposition applies to these exact actual
events on the original AL(F), AL'(F) and discarded-internal index sets. -/
theorem allowedNoninteractionMultiplier_split {s : ℕ} (s_le_N : s ≤ N) (two : 2 ≤ Lambda)
    (forest : Definition510SelectionForest base s_le_N Lambda)
    (initial : Definition51FullConfiguration d N) :
    allowedNoninteractionMultiplier base hd positive Lambda Gamma tau s_le_N two forest initial =
      (∏ overlap ∈ definition510PenroseAllowedPrime base s_le_N Lambda two forest,
        possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau overlap initial) *
      (∏ overlap ∈ definition510DiscardedInternalOverlapSet base s_le_N Lambda forest,
        possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau overlap initial) := by
  exact definition510Equation527 base s_le_N Lambda two forest
    (fun overlap => definition57PropositionIndicator
      (PossibleOverlapInteraction base hd positive Lambda Gamma tau overlap initial))

/-- The actual original AL(F) multiplier lies in the original unit interval. -/
theorem allowedNoninteractionMultiplier_mem_Icc {s : ℕ} (s_le_N : s ≤ N) (two : 2 ≤ Lambda)
    (forest : Definition510SelectionForest base s_le_N Lambda)
    (initial : Definition51FullConfiguration d N) :
    allowedNoninteractionMultiplier base hd positive Lambda Gamma tau s_le_N two forest initial ∈
      Set.Icc (0 : ℝ) 1 := by
  have factor (overlap : Definition510PossibleOverlap base) :
      possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau overlap initial ∈
        Set.Icc (0 : ℝ) 1 := by
    unfold possibleOverlapNoninteractionFactor definition57PropositionIndicator
    split_ifs <;> norm_num
  exact ⟨Finset.prod_nonneg (fun overlap _ => (factor overlap).1),
    Finset.prod_le_one₀ (fun overlap _ => (factor overlap).1) (fun overlap _ => (factor overlap).2)⟩

variable {base Lambda Gamma tau}

/-- The actual physical source weight retains its original forest sign,
all three paper factors on its created target, and the exact AL(F) multiplier. -/
def physicalSourceWeight {s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (two : 2 ≤ parameters.Lambda) (tau : ℝ≥0)
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (initial : Definition51FullConfiguration d N) : ℝ :=
  let target := definition510Equation525PhysicalForget source
  let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
  (-1 : ℝ) ^ source.2.1.1.card *
    paperWeight M boundary.toExactBoundary hd positive parameters.Lambda parameters.Gamma tau initial
      (definition510PhysicalCreatedPaperOAtomIndexing two target) *
    allowedNoninteractionMultiplier (definition510Equation525PhysicalUnderlyingBase source.1)
      hd positive parameters.Lambda parameters.Gamma tau s_le_N two source.2.1 initial

/-- Nonzero complete actual source weight gives the SAME actual geometric
history through the closed layer. No AL(F) factor is discarded or replaced. -/
theorem ae_physicalSourceWeight_geometric_history
    {s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N) :
    let target := definition510Equation525PhysicalForget source
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      physicalSourceWeight hd positive two tau.1 source initial ≠ 0 →
        ∀ query ≤ tau.1,
          Definition317ActualGeometricDynamics.geometricTrajectory boundary.clusters.globalDeletion
            Identity.equivFin hd positive tau (chart initial) query =
          physicalClusterProductTrajectory M boundary.toExactBoundary hd positive
            parameters.Lambda parameters.Gamma initial query := by
  filter_upwards [ae_physicalCreatedPaperWeight_geometric_history hd positive tau
    (definition510Equation525PhysicalForget source)] with initial same
  intro supported
  exact same _ ((mul_ne_zero_iff.mp (mul_ne_zero_iff.mp supported).1).2)

end
end Boltzmann.HardSphere.Section5ActualAE
