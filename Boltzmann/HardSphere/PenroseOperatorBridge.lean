module

public import Boltzmann.HardSphere.PenroseMolecules
public import Boltzmann.Molecule.AssociatedTransport

/-!
# Exact operator bridges for Definition 5.7(2)

This file connects the algebraic operator interface in
`PenroseMolecules.lean` to the source-facing associated transport operators
from Definition 3.22.  It records the exact summability needed by every
signed real fiber sum, constructs the transport linear maps from those sums,
and proves that the resulting algebraic operators are pointwise equal to
`absoluteAssociatedTransportOperator` and `associatedTransportOperator`.

For equation (5.13), every molecule `M_{e,e'}` is represented by a certified
label-preserving `LabeledOCreation` whose selected source edges are exactly
`e` and `e'`.  Its associated operator is conjugated back to the source
configuration carrier by the line equivalence carried by the creation.  The
index is canonically oriented by the physical particle labels, as in Part 4
of Proposition 5.10; the preliminary ordered-distinct-edge interface is
proved to contain two orientations of each valid overlap and is not used by
the exact equation (5.13) specification below.

For equation (5.15), phase-variable renaming is no longer an arbitrary
function parameter: it is the pullback along the configuration equivalence
induced by the `MoleculeDataIso` in the order-preserving relabeling.  The
Penrose conjugacy itself remains a property to be established by the later
construction (5.29).  Equation (5.14) still necessarily uses the named
disconnected-union realization boundary because the molecule core has no
carrier-level disjoint-union constructor.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

/-! ## Exact one-layer associated transport -/

/-- The Definition-3.22 transport time is exactly `tau` for every molecule
in Definition 5.7's fixed single positive layer. -/
theorem definition57AssociatedTransportTime_eq_tau
    {ell : ℕ} (M : Definition57OneLayerMolecule ell) (tau : ℝ≥0) :
    associatedTransportTime M.molecule.data tau = tau := by
  simp [associatedTransportTime, associatedLayerCount,
    M.lowestLayer_eq, M.highestLayer_eq]

/-- Concrete data making the source-facing associated transport into a
linear operator on the normalized `|M|_p` configuration carrier.

The universal `rawSummable` field is deliberately explicit.  It is stronger
than summability for one selected input and is exactly what is required by
this legacy interface to obtain an honest linear endomorphism on all
real-valued functions.  In fact, testing it on the constant function `1`
forces every raw modified-flow fiber to be finite.  Paper-facing arguments
that use only injectivity on the support of the molecule indicator must state
that weaker support condition separately rather than infer it from this
field. -/
structure Definition57AssociatedTransportRealization
    (d ell : ℕ) (M : Definition57OneLayerMolecule ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth) where
  IsPrescribed : MoleculePrescriptionPredicate d M.molecule.data epsilon
  flow : CertifiedMoleculePrescribedDynamics d M.molecule.data epsilon
    IsPrescribed
  reducesToM : TopologicallyReducesToM d M.molecule.data
  rawSummable : ∀ f : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount → ℝ,
    ModifiedFlowFiberSummable flow.dynamics.realization
      (associatedTransportTime M.molecule.data tau.1) f

namespace Definition57AssociatedTransportRealization

variable {d ell : ℕ} {M : Definition57OneLayerMolecule ell}
  {epsilon : ℝ} {tau : PositiveLayerWidth}

/-- Every input multiplied by the exact molecule indicator has the
summability required by `absoluteAssociatedTransportOperator`. -/
theorem associatedSummable
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau)
    (f : Boltzmann.Configuration d M.molecule.data.incidence.lineCount → ℝ) :
    AssociatedTransportSummable realization.flow realization.reducesToM tau f :=
  realization.rawSummable
    (moleculeIndicatorOperator realization.flow realization.reducesToM f)

/-- The raw transport series is summable at the literal printed one-layer
time `tau`, after rewriting the Definition-3.22 duration. -/
theorem rawSummableAtTau
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau)
    (f : Boltzmann.Configuration d M.molecule.data.incidence.lineCount → ℝ) :
    ModifiedFlowFiberSummable realization.flow.dynamics.realization tau.1 f := by
  simpa [definition57AssociatedTransportTime_eq_tau M tau.1] using
    realization.rawSummable f

/-- Summability of the exact molecule-indicator input at the literal time
`tau` appearing in equation (5.11). -/
theorem associatedSummableAtTau
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau)
    (f : Boltzmann.Configuration d M.molecule.data.incidence.lineCount → ℝ) :
    ModifiedFlowFiberSummable realization.flow.dynamics.realization tau.1
      (moleculeIndicatorOperator realization.flow realization.reducesToM f) :=
  realization.rawSummableAtTau
    (moleculeIndicatorOperator realization.flow realization.reducesToM f)

/-- The exact modified-flow operator `S_M(tau)` on the one-layer molecule.
Its implementation uses the Definition-3.22 duration, proved above to equal
the printed one-layer time `tau`. -/
noncomputable def transportOperator
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau) :
    Definition57LinearOperator
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount) where
  toFun f := modifiedFlowOperator realization.flow.dynamics.realization
    (associatedTransportTime M.molecule.data tau.1) f
      (realization.rawSummable f)
  map_add' first second := by
    funext z
    change (∑' z0 : ModifiedFlowPreimage realization.flow.dynamics.realization
        (associatedTransportTime M.molecule.data tau.1) z,
      (first + second) z0.1) =
      (∑' z0 : ModifiedFlowPreimage realization.flow.dynamics.realization
        (associatedTransportTime M.molecule.data tau.1) z, first z0.1) +
      ∑' z0 : ModifiedFlowPreimage realization.flow.dynamics.realization
        (associatedTransportTime M.molecule.data tau.1) z, second z0.1
    simpa only [Pi.add_apply] using
      (realization.rawSummable first z).tsum_add
        (realization.rawSummable second z)
  map_smul' scalar f := by
    funext z
    change (∑' z0 : ModifiedFlowPreimage realization.flow.dynamics.realization
        (associatedTransportTime M.molecule.data tau.1) z,
      (scalar • f) z0.1) =
      scalar •
        ∑' z0 : ModifiedFlowPreimage realization.flow.dynamics.realization
          (associatedTransportTime M.molecule.data tau.1) z, f z0.1
    simpa only [Pi.smul_apply, smul_eq_mul] using
      (realization.rawSummable f z).tsum_const_smul scalar

/-- The exact Definition-3.8 molecule indicator used in (5.11), rather than
the distinct truncated indicator introduced in (5.10). -/
noncomputable def moleculeIndicator
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau) :
    Definition57Function
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :=
  moleculeReductionIndicator realization.flow realization.reducesToM

/-- The algebraic unsigned operator from Definition 5.7(2), now built from
the concrete source-facing transport and molecule indicator. -/
noncomputable def unsignedOperator
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau) :
    Definition57LinearOperator
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :=
  definition57UnsignedAssociatedOperator realization.transportOperator
    realization.moleculeIndicator

/-- The algebraic signed operator from (5.11), now built from the concrete
source-facing transport and molecule indicator. -/
noncomputable def signedOperator
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau) :
    Definition57LinearOperator
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :=
  definition57SignedAssociatedOperator M.molecule
    realization.transportOperator realization.moleculeIndicator

/-- The algebraic unsigned operator is pointwise the exact existing
`absoluteAssociatedTransportOperator`, with its explicit summability proof. -/
theorem unsignedOperator_eq_absoluteAssociatedTransportOperator
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau)
    (f : Boltzmann.Configuration d M.molecule.data.incidence.lineCount → ℝ)
    (z : Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :
    realization.unsignedOperator f z =
      absoluteAssociatedTransportOperator realization.flow
        realization.reducesToM tau f (realization.associatedSummable f) z := by
  rfl

/-- The algebraic signed operator is pointwise the exact existing
`associatedTransportOperator`, including the literal O-atom parity sign. -/
theorem signedOperator_eq_associatedTransportOperator
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau)
    (f : Boltzmann.Configuration d M.molecule.data.incidence.lineCount → ℝ)
    (z : Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :
    realization.signedOperator f z =
      associatedTransportOperator realization.flow realization.reducesToM
        tau f (realization.associatedSummable f) z := by
  rfl

/-- The unsigned half of (5.11) with the transport evaluated at the literal
one-layer duration `tau`, not merely at a propositionally equal expression. -/
theorem unsignedOperator_eq_modifiedFlowOperator_tau
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau)
    (f : Boltzmann.Configuration d M.molecule.data.incidence.lineCount → ℝ)
    (z : Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :
    realization.unsignedOperator f z =
      modifiedFlowOperator realization.flow.dynamics.realization tau.1
        (fun z0 =>
          moleculeReductionIndicator realization.flow realization.reducesToM z0 * f z0)
        (realization.rawSummableAtTau (fun z0 =>
          moleculeReductionIndicator realization.flow realization.reducesToM z0 * f z0)) z := by
  simp [unsignedOperator, definition57UnsignedAssociatedOperator,
    definition57MultiplicationOperator, transportOperator,
    moleculeIndicator,
    definition57AssociatedTransportTime_eq_tau M tau.1]

/-- The signed half of (5.11), with both the literal O-atom parity and the
literal one-layer duration exposed. -/
theorem signedOperator_eq_sign_mul_modifiedFlowOperator_tau
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau)
    (f : Boltzmann.Configuration d M.molecule.data.incidence.lineCount → ℝ)
    (z : Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :
    realization.signedOperator f z =
      overlapAtomSign M.molecule.data *
        modifiedFlowOperator realization.flow.dynamics.realization tau.1
          (fun z0 =>
            moleculeReductionIndicator realization.flow realization.reducesToM z0 * f z0)
          (realization.rawSummableAtTau (fun z0 =>
            moleculeReductionIndicator realization.flow realization.reducesToM z0 * f z0)) z := by
  rw [← realization.unsignedOperator_eq_modifiedFlowOperator_tau f z]
  rfl

end Definition57AssociatedTransportRealization

/-! ## Carrier conjugation and the exact edge-pair domain in (5.13) -/

/-- Pull a real-valued function back along an exact equivalence of phase
carriers.  The direction is chosen so that `coordinate : Target ≃ Source`
renames a source-coordinate function into target coordinates. -/
def definition57PullbackFunction {Source Target : Type*}
    (coordinate : Target ≃ Source) (f : Definition57Function Source) :
    Definition57Function Target :=
  fun targetZ => f (coordinate targetZ)

@[simp]
theorem definition57PullbackFunction_apply {Source Target : Type*}
    (coordinate : Target ≃ Source) (f : Definition57Function Source)
    (targetZ : Target) :
    definition57PullbackFunction coordinate f targetZ =
      f (coordinate targetZ) :=
  rfl

/-- Conjugate an operator on target-coordinate functions back to source
coordinates.  This is the exact operator-level operation used both for the
created molecule in (5.13) and for the relabeling in (5.15). -/
def definition57ConjugateLinearOperator {Source Target : Type*}
    (coordinate : Target ≃ Source)
    (operator : Definition57LinearOperator Target) :
    Definition57LinearOperator Source where
  toFun f := fun sourceZ =>
    operator (definition57PullbackFunction coordinate f)
      (coordinate.symm sourceZ)
  map_add' first second := by
    funext sourceZ
    have hpull :
        definition57PullbackFunction coordinate (first + second) =
          definition57PullbackFunction coordinate first +
            definition57PullbackFunction coordinate second := by
      rfl
    rw [hpull, map_add]
    rfl
  map_smul' scalar f := by
    funext sourceZ
    have hpull :
        definition57PullbackFunction coordinate (scalar • f) =
          scalar • definition57PullbackFunction coordinate f := by
      rfl
    rw [hpull, map_smul]
    rfl

@[simp]
theorem definition57ConjugateLinearOperator_apply
    {Source Target : Type*} (coordinate : Target ≃ Source)
    (operator : Definition57LinearOperator Target)
    (f : Definition57Function Source) (sourceZ : Source) :
    definition57ConjugateLinearOperator coordinate operator f sourceZ =
      operator (definition57PullbackFunction coordinate f)
        (coordinate.symm sourceZ) :=
  rfl

namespace Definition57CanonicalJoinableEdgePair

variable {M : LabeledMolecule}

/-- Forget the canonical orientation and regard the pair as one of the old
ordered distinct-edge indices. -/
def toOrderedDistinct (pair : Definition57CanonicalJoinableEdgePair M) :
    Definition57DistinctEdgePair M :=
  ⟨pair.1, pair.edges_ne⟩

/-- The reverse orientation is a second, distinct index of the old ordered
sum.  It denotes the same possible overlap as `toOrderedDistinct`. -/
def toReverseOrderedDistinct
    (pair : Definition57CanonicalJoinableEdgePair M) :
    Definition57DistinctEdgePair M :=
  ⟨(pair.1.2, pair.1.1), pair.edges_ne.symm⟩

theorem ordered_orientations_ne
    (pair : Definition57CanonicalJoinableEdgePair M) :
    pair.toOrderedDistinct ≠ pair.toReverseOrderedDistinct := by
  intro hpair
  have hvalues : pair.1 = (pair.1.2, pair.1.1) :=
    congrArg Subtype.val hpair
  exact pair.edges_ne (congrArg Prod.fst hvalues)

/-- Both old ordered indices have the same unordered edge pair.  Together
with `ordered_orientations_ne`, this is the formal multiplicity audit: using
the old index for (5.13) counts every valid possible overlap at least twice. -/
theorem unordered_pair_eq_reverse
    (pair : Definition57CanonicalJoinableEdgePair M) :
    Sym2.mk pair.toOrderedDistinct.1.1 pair.toOrderedDistinct.1.2 =
      Sym2.mk pair.toReverseOrderedDistinct.1.1
        pair.toReverseOrderedDistinct.1.2 := by
  exact Sym2.eq_swap

end Definition57CanonicalJoinableEdgePair

/-- Canonically orient the two source edges selected by any certified
O-creation.  The surgery certificate proves that their particle lines are
different, and injectivity of physical line labels therefore makes exactly
one of the two label orders strict. -/
noncomputable def definition57CanonicalJoinableEdgePairOfCreation
    {source target : LabeledMolecule}
    (creation : LabeledOCreation source target) :
    Definition57CanonicalJoinableEdgePair source := by
  let first := creation.creation.firstReplacement
  let second := creation.creation.secondReplacement
  have hlines : source.data.incidence.lineOfEdge first ≠
      source.data.incidence.lineOfEdge second :=
    creation.creation.replacement_lines_ne
  have hlabels :
      source.labels (source.data.incidence.lineOfEdge first) ≠
        source.labels (source.data.incidence.lineOfEdge second) :=
    source.labels.injective.ne hlines
  by_cases horder :
      source.labels (source.data.incidence.lineOfEdge first) <
        source.labels (source.data.incidence.lineOfEdge second)
  · exact ⟨(first, second), horder⟩
  · exact ⟨(second, first),
      Nat.lt_of_le_of_ne (Nat.le_of_not_gt horder) hlabels.symm⟩

/-- Forgetting the canonical orientation recovers exactly the unordered
pair selected by the creation certificate. -/
theorem definition57CanonicalJoinableEdgePairOfCreation_spec
    {source target : LabeledMolecule}
    (creation : LabeledOCreation source target) :
    Sym2.mk creation.creation.firstReplacement
        creation.creation.secondReplacement =
      Sym2.mk
        (definition57CanonicalJoinableEdgePairOfCreation creation).1.1
        (definition57CanonicalJoinableEdgePairOfCreation creation).1.2 := by
  classical
  by_cases horder :
      source.labels
          (source.data.incidence.lineOfEdge
            creation.creation.firstReplacement) <
        source.labels
          (source.data.incidence.lineOfEdge
            creation.creation.secondReplacement)
  · simp [definition57CanonicalJoinableEdgePairOfCreation, horder]
  · simp [definition57CanonicalJoinableEdgePairOfCreation, horder,
      Sym2.eq_swap]

/-- A concrete created molecule `M_{e,e'}` for the exact, multiplicity-free
index in (5.13), together with its Definition-3.22 associated transport.

The creation certificate may internally name its two branches in either
order.  `selectedPair_eq` therefore compares unordered edge pairs; it says
exactly that the single inserted O-atom joins the printed pair `e,e'` and
does not impose an artificial orientation on Definition 3.10. -/
structure Definition57CreatedAssociatedTransportRealization
    (d ell : ℕ) (M : Definition57OneLayerMolecule ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (pair : Definition57CanonicalJoinableEdgePair M.molecule) where
  target : Definition57OneLayerMolecule ell
  creation : LabeledOCreation M.molecule target.molecule
  selectedPair_eq :
    Sym2.mk creation.creation.firstReplacement
        creation.creation.secondReplacement =
      Sym2.mk pair.1.1 pair.1.2
  associated : Definition57AssociatedTransportRealization
    d ell target epsilon tau

/-- Package a concrete one-layer O-creation and its associated transport at
the unique canonical edge-pair index. -/
noncomputable def definition57CreatedAssociatedTransportRealizationOfCreation
    {d ell : ℕ} {M : Definition57OneLayerMolecule ell}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (target : Definition57OneLayerMolecule ell)
    (creation : LabeledOCreation M.molecule target.molecule)
    (associated : Definition57AssociatedTransportRealization
      d ell target epsilon tau) :
    Definition57CreatedAssociatedTransportRealization d ell M epsilon tau
      (definition57CanonicalJoinableEdgePairOfCreation creation) where
  target := target
  creation := creation
  selectedPair_eq :=
    definition57CanonicalJoinableEdgePairOfCreation_spec creation
  associated := associated

namespace Definition57CreatedAssociatedTransportRealization

variable {d ell : ℕ} {M : Definition57OneLayerMolecule ell}
  {epsilon : ℝ} {tau : PositiveLayerWidth}
  {pair : Definition57CanonicalJoinableEdgePair M.molecule}

/-- The unsigned associated operator of the created molecule, transported
back to the source molecule's normalized configuration coordinates. -/
noncomputable def unsignedOnSourceCoordinates
    (created : Definition57CreatedAssociatedTransportRealization
      d ell M epsilon tau pair) :
    Definition57LinearOperator
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :=
  definition57ConjugateLinearOperator
    (definition57CreationConfigurationEquiv created.creation)
    created.associated.unsignedOperator

/-- The signed associated operator of the created molecule, transported
back to source coordinates.  Equation (5.13) uses the unsigned version, but
recording both makes the parity convention auditable under conjugation. -/
noncomputable def signedOnSourceCoordinates
    (created : Definition57CreatedAssociatedTransportRealization
      d ell M epsilon tau pair) :
    Definition57LinearOperator
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :=
  definition57ConjugateLinearOperator
    (definition57CreationConfigurationEquiv created.creation)
    created.associated.signedOperator

/-- Carrier-exact expansion of the created unsigned summand into the
source-facing Definition-3.22 operator. -/
theorem unsignedOnSourceCoordinates_eq_absoluteAssociatedTransportOperator
    (created : Definition57CreatedAssociatedTransportRealization
      d ell M epsilon tau pair)
    (f : Definition57Function
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount))
    (z : Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :
    created.unsignedOnSourceCoordinates f z =
      absoluteAssociatedTransportOperator created.associated.flow
        created.associated.reducesToM tau
        (definition57PullbackFunction
          (definition57CreationConfigurationEquiv created.creation) f)
        (created.associated.associatedSummable
          (definition57PullbackFunction
            (definition57CreationConfigurationEquiv created.creation) f))
        ((definition57CreationConfigurationEquiv created.creation).symm z) := by
  rfl

/-- Carrier-exact expansion of the created signed operator, including the
target molecule's literal stored O-atom parity. -/
theorem signedOnSourceCoordinates_eq_associatedTransportOperator
    (created : Definition57CreatedAssociatedTransportRealization
      d ell M epsilon tau pair)
    (f : Definition57Function
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount))
    (z : Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :
    created.signedOnSourceCoordinates f z =
      associatedTransportOperator created.associated.flow
        created.associated.reducesToM tau
        (definition57PullbackFunction
          (definition57CreationConfigurationEquiv created.creation) f)
        (created.associated.associatedSummable
          (definition57PullbackFunction
            (definition57CreationConfigurationEquiv created.creation) f))
        ((definition57CreationConfigurationEquiv created.creation).symm z) := by
  rfl

/-- The orientation chosen internally by the O-creation certificate, viewed
as an index of the preliminary ordered-pair interface. -/
def orderedPair
    (created : Definition57CreatedAssociatedTransportRealization
      d ell M epsilon tau pair) :
    Definition57DistinctEdgePair M.molecule :=
  ⟨(created.creation.creation.firstReplacement,
      created.creation.creation.secondReplacement),
    created.creation.selected_edges_ne⟩

/-- Every concrete associated-transport creation instantiates the exact
carrier-conjugation record at its canonical, multiplicity-free pair. -/
noncomputable def toCreatedOverlapOperatorRealization
    (created : Definition57CreatedAssociatedTransportRealization
      d ell M epsilon tau pair) :
    Definition57CreatedOverlapOperatorRealization d ell M pair where
  target := created.target.molecule
  creation := created.creation
  selectedPair_eq := created.selectedPair_eq
  targetSingleLayer := created.target.isSingleLayerAt
  targetTransportAtTau := created.associated.transportOperator
  targetAssociatedMoleculeIndicator := created.associated.moleculeIndicator
  unsignedOnSourceCoordinates := created.unsignedOnSourceCoordinates
  coordinate_bridge := by
    intro f z
    rfl

end Definition57CreatedAssociatedTransportRealization

/-! ## Exact source-facing forms of (5.12)--(5.13) -/

/-- Equation (5.12) with its right-hand side instantiated by the concrete
unsigned Definition-3.22 associated transport of `M`.  Existence of an
operator satisfying this property is deliberately deferred to the Penrose
construction (5.29), as it is in the paper. -/
def Definition57Equation512ForAssociatedTransport
    {d ell : ℕ} {M : Definition57OneLayerMolecule ell}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (base : Definition57AssociatedTransportRealization d ell M epsilon tau)
    (penrose : Definition57LinearOperator
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount)) : Prop :=
  Definition57Equation512 penrose base.unsignedOperator

/-- Equation (5.13) on the exact possible-overlap set: one canonically
oriented edge pair on two different particle lines contributes exactly once.
Every right-hand summand is the unsigned Definition-3.22 operator of the
certified one-O-atom creation, conjugated to the source configuration carrier.

This is the concrete associated-transport instantiation of
`Definition57Equation513`.  The separate legacy carrier
`Definition57DistinctEdgePair` is retained only for the formal double-counting
audit recorded by `ordered_orientations_ne` and
`unordered_pair_eq_reverse` above. -/
def Definition57Equation513ForAssociatedTransport
    {d ell : ℕ} {M : Definition57OneLayerMolecule ell}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (base : Definition57AssociatedTransportRealization d ell M epsilon tau)
    (penrose : Definition57LinearOperator
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount))
    (created : (pair : Definition57CanonicalJoinableEdgePair M.molecule) →
      Definition57CreatedAssociatedTransportRealization
        d ell M epsilon tau pair) : Prop :=
  Definition57Equation513 d ell M penrose base.signedOperator
    (fun pair => (created pair).toCreatedOverlapOperatorRealization)

/-- Definition 5.7(2a) with every associated operator and every created
molecule instantiated concretely.  Only the existence and inequalities of
the artificial Penrose operator remain fields, matching the paper's deferral
of its construction to equation (5.29). -/
structure Definition57AssociatedPenroseBoundsSpecification
    (d ell : ℕ) (M : Definition57OneLayerMolecule ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth) where
  base : Definition57AssociatedTransportRealization d ell M epsilon tau
  penrose : Definition57LinearOperator
    (Boltzmann.Configuration d M.molecule.data.incidence.lineCount)
  created : (pair : Definition57CanonicalJoinableEdgePair M.molecule) →
    Definition57CreatedAssociatedTransportRealization
      d ell M epsilon tau pair
  equation512 : Definition57Equation512ForAssociatedTransport base penrose
  equation513 : Definition57Equation513ForAssociatedTransport
    base penrose created

/-! ## Carrier-exact phase-variable renaming in (5.15) -/

/-- Normalize configurations across any exact equivalence of particle-line
identity carriers.  `lineEquiv : TargetLine ≃ SourceLine` induces the
coordinate map from target configurations to source configurations. -/
def definition57LineConfigurationEquiv
    {d sourceCount targetCount : ℕ}
    (lineEquiv : Identity .line targetCount ≃
      Identity .line sourceCount) :
    Boltzmann.Configuration d targetCount ≃
      Boltzmann.Configuration d sourceCount :=
  (finiteLabelConfigurationEquiv
      (Identity.equivFin : Identity .line targetCount ≃ Fin targetCount)).symm.trans
    (finiteLabelConfigurationEquiv
      (lineEquiv.trans
        (Identity.equivFin : Identity .line sourceCount ≃ Fin sourceCount)))

/-- The creation-coordinate equivalence already used in (5.13) is exactly
the generic line-carrier normalization above. -/
theorem definition57CreationConfigurationEquiv_eq_lineConfigurationEquiv
    {d : ℕ} {source target : LabeledMolecule}
    (creation : LabeledOCreation source target) :
    definition57CreationConfigurationEquiv (d := d) creation =
      definition57LineConfigurationEquiv creation.creation.lineEquiv :=
  rfl

/-- The exact normalized configuration equivalence induced by a complete
`MoleculeDataIso`.  Its direction is from the relabeled target molecule to
the source molecule, as required to form the renamed function `f'` in
equation (5.15). -/
def definition57MoleculeDataIsoConfigurationEquiv
    {d : ℕ} {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    Boltzmann.Configuration d target.incidence.lineCount ≃
      Boltzmann.Configuration d source.incidence.lineCount :=
  definition57LineConfigurationEquiv iso.incidenceIso.lineEquiv.symm

/-- Coordinate formula for the `MoleculeDataIso` configuration map.  A
source `Fin` index is evaluated at the target line obtained by the exact
line equivalence; no equality of line counts is used as a cast. -/
@[simp]
theorem definition57MoleculeDataIsoConfigurationEquiv_apply
    {d : ℕ} {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (z : Boltzmann.Configuration d target.incidence.lineCount)
    (index : Fin source.incidence.lineCount) :
    definition57MoleculeDataIsoConfigurationEquiv iso z index =
      z (iso.incidenceIso.lineEquiv
        (Identity.equivFin.symm index)).val := by
  rfl

/-- The function `f'` printed in (5.15): rename the variables of a function
on `M` by the exact line equivalence from the relabeled molecule `M'`. -/
def definition57RenameFunctionByMoleculeDataIso
    {d : ℕ} {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (f : Definition57Function
      (Boltzmann.Configuration d source.incidence.lineCount)) :
    Definition57Function
      (Boltzmann.Configuration d target.incidence.lineCount) :=
  definition57PullbackFunction
    (definition57MoleculeDataIsoConfigurationEquiv iso) f

@[simp]
theorem definition57RenameFunctionByMoleculeDataIso_apply
    {d : ℕ} {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (f : Definition57Function
      (Boltzmann.Configuration d source.incidence.lineCount))
    (targetZ : Boltzmann.Configuration d target.incidence.lineCount) :
    definition57RenameFunctionByMoleculeDataIso iso f targetZ =
      f (definition57MoleculeDataIsoConfigurationEquiv iso targetZ) :=
  rfl

/-- A Penrose operator family on each molecule's exact normalized phase
carrier.  This dependent family replaces the arbitrary common carrier used
by the preliminary boundary declaration in `PenroseMolecules.lean`. -/
abbrev Definition57CarrierExactPenroseFamily (d ell : ℕ) :=
  (M : Definition57OneLayerMolecule ell) →
    Definition57LinearOperator
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount)

/-- Carrier-exact equation (5.15).  Conjugating the operator for the
relabelled target molecule by the `MoleculeDataIso` coordinate equivalence
gives the source operator.  The order-preservation and fixed-root hypotheses
are exactly those stored by `Definition57OrderPreservingNonrootRelabeling`;
the phase rename itself is no longer an arbitrary boundary input. -/
def Definition57Equation515CarrierExact
    (d ell : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell) : Prop :=
  ∀ (source target : Definition57OneLayerMolecule ell)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule),
    definition57ConjugateLinearOperator
        (definition57MoleculeDataIsoConfigurationEquiv relabeling.dataIso)
        (penrose target) =
      penrose source

/-- Pointwise form of exact equation (5.15), with `f'` and the corresponding
source evaluation point both displayed. -/
theorem definition57Equation515CarrierExact_apply
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (source target : Definition57OneLayerMolecule ell)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (f : Definition57Function
      (Boltzmann.Configuration d source.molecule.data.incidence.lineCount))
    (targetZ : Boltzmann.Configuration d
      target.molecule.data.incidence.lineCount) :
    penrose target
        (definition57RenameFunctionByMoleculeDataIso relabeling.dataIso f)
        targetZ =
      penrose source f
        (definition57MoleculeDataIsoConfigurationEquiv
          relabeling.dataIso targetZ) := by
  have hop := equation515 source target relabeling
  have hpoint := congrArg
    (fun operator : Definition57LinearOperator
        (Boltzmann.Configuration d
          source.molecule.data.incidence.lineCount) =>
      operator f
        (definition57MoleculeDataIsoConfigurationEquiv
          relabeling.dataIso targetZ)) hop
  simpa [definition57RenameFunctionByMoleculeDataIso] using hpoint

/-- A global Definition-5.7(2a),(2c) specification with concrete associated
transports, concrete one-O-atom summands, and carrier-exact relabeling.
No inhabitant is claimed before the Penrose construction (5.29).  Equation
(5.14) remains separately conditional on the incidence-level disconnected-
union realization named by `Definition57DisconnectedUnionRealizationBoundary`.
-/
structure Definition57CarrierExactPenroseSpecification
    (d ell : ℕ) (epsilon : ℝ) (tau : PositiveLayerWidth) where
  penrose : Definition57CarrierExactPenroseFamily d ell
  base : (M : Definition57OneLayerMolecule ell) →
    Definition57AssociatedTransportRealization d ell M epsilon tau
  created : (M : Definition57OneLayerMolecule ell) →
    (pair : Definition57CanonicalJoinableEdgePair M.molecule) →
      Definition57CreatedAssociatedTransportRealization
        d ell M epsilon tau pair
  equation512 : ∀ M,
    Definition57Equation512ForAssociatedTransport (base M) (penrose M)
  equation513 : ∀ M,
    Definition57Equation513ForAssociatedTransport
      (base M) (penrose M) (created M)
  equation515 : Definition57Equation515CarrierExact d ell penrose

end

end Boltzmann.HardSphere
