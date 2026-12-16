module

public import Boltzmann.Molecule.Clusters
public import Boltzmann.Molecule.Governing

/-!
# Extension-invariance target for molecule-prescribed dynamics

`Governing.lean` implements Definition 3.17's Boolean gate relative to an
explicit unique-prefix-reduction oracle.  This file states a strong
extension-invariance target for connecting that oracle's relative view to
full-trajectory C-molecule reduction candidates.

The distinction between the two relative views is essential.  A reduction
which is an induced atom-submolecule of the prescribed ambient molecule is
represented by `submolecule completed`.  A valid reduction which is not a
submolecule is represented by `outsideAmbient`; Definition 3.17 then makes
the governing gate false.  Soundness must not assert that every admissible
history reduces inside the ambient molecule.

The event predicates currently use a global one-sided outgoing germ at the
terminal endpoint, whereas Definition 3.17 receives only a closed history.
The certificate therefore quantifies over every globally admissible extension
of that history.  It requires existence of such an extension, existence of a
matching C-reduction for every extension, and the same relative view for every
matching reduction candidate.  Thus terminal-germ extension independence and
Remark 3.9 relative-view uniqueness remain explicit proof obligations rather
than hidden assumptions.  This universal-extension target is deliberately
not labeled as a completed history-local semantics theorem: at a prospective
terminal collision, a future-germ-independent event formulation is still
needed to prove that the target is satisfiable.

No existence theorem is asserted.  Finite carrier reconstruction, the full
Definition 8.1(3) induced-submolecule realization, empty-line allocation, and
history-local uniqueness all remain ordinary proof obligations carried by the
certificate below.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-! ## Relative realization of a positive C-reduction -/

/-- Identification of every line of a positive C-reduction candidate with an
ambient particle line, including atom-free lines, together with agreement
with the physical `Fin` coordinate of every maximal trajectory piece. -/
structure Definition317PositiveCandidateLineRealization
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ}
    {tau terminal : ℝ≥0}
    (labels : NormalizedLineLabeling ambient.incidence)
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (candidate : PrescribedCMoleculeReductionCandidate
      epsilon gamma tau terminal) where
  lineEquiv : candidate.data.incidence.Line ≃ ambient.incidence.Line
  particleLabel_map :
    ∀ segment : candidate.data.incidence.MaximalOvSegment,
      (candidate.reduction.segmentPieceEquiv segment).1.particle =
        labels
          (lineEquiv
            (candidate.data.incidence.lineOfEdge
              (candidate.data.incidence.orientedCSkeletonEdge
                candidate.reduction.moleculeWellFormed.linePathWellFormed
                segment).firstEdge))

/-- A positive C-reduction candidate realizes the indicated induced
atom-submolecule of the prescribed ambient molecule in every respect observed
by Definition 3.17's gate.

`AtomSubmoleculeRealization` supplies the exact Definition 8.1(3)
atom-incidence and boundary conversion.  The separate line realization
completes all target lines, including atom-free lines, and the final field
forces agreement on every atom-incident target line.  `atomLayer_map`
preserves the atom's physical layer after translating the candidate's local
clock by `ellLo - 1`; without this field, the same incidence diagram with an
incorrect layer assignment would be misclassified as `M' subseteq M`.

Line-lifespan endpoints and initial-link data do not enter Definition 3.17's
atom-subset gate or Definition 3.8's C-reduction correspondence.  They are
therefore not used to distinguish the two relative views here. -/
structure Definition317PositiveCandidateSubmoleculeRealization
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ}
    {tau terminal : ℝ≥0}
    (labels : NormalizedLineLabeling ambient.incidence)
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (candidate : PrescribedCMoleculeReductionCandidate
      epsilon gamma tau terminal)
    (completed : AtomSubmolecule ambient) where
  lineRealization :
    Definition317PositiveCandidateLineRealization labels candidate
  submoleculeRealization :
    AtomSubmoleculeRealization ambient candidate.data completed
  ambientLowestLayerPositive : 1 ≤ ambient.layers.bounds.ellLo
  atomLayer_map :
    ∀ atom : RetainedSubmoleculeAtom ambient completed,
      (candidate.data.layers.atomLayer
          (submoleculeRealization.atomEquiv atom)).1 +
          (ambient.layers.bounds.ellLo - 1) =
        (ambient.layers.atomLayer atom.1).1
  atomIncidentLine_map :
    ∀ line : AtomIncidentTargetLine candidate.data,
      lineRealization.lineEquiv line.1 =
        submoleculeRealization.lineSource line

/-- A positive C-reduction candidate lies outside the prescribed ambient
molecule's Definition-3.17 relative view exactly when it has the correct
ambient physical-particle labeling but admits no gate-complete induced
atom-submolecule realization.

The negation ranges over every ambient atom subset.  It is not a failure to
choose one particular embedding. -/
structure Definition317PositiveCandidateOutsideAmbientRealization
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ}
    {tau terminal : ℝ≥0}
    (labels : NormalizedLineLabeling ambient.incidence)
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (candidate : PrescribedCMoleculeReductionCandidate
      epsilon gamma tau terminal) where
  lineRealization :
    Definition317PositiveCandidateLineRealization labels candidate
  no_submolecule : ∀ completed : AtomSubmolecule ambient,
    ¬ Nonempty
      (Definition317PositiveCandidateSubmoleculeRealization
        labels candidate completed)

/-! ## Full zero/positive relative view -/

/-- The exact relative view of one full-trajectory Footnote-6 C-reduction
candidate.

The zero-layer candidate realizes only the empty ambient atom-submolecule.
A positive candidate realizes either one concrete induced atom-submolecule or
the `outsideAmbient` branch, with the latter carrying the universal negation
of every such realization. -/
inductive Definition317CandidateRelativeViewRealization
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ}
    {tau terminal : ℝ≥0}
    (labels : NormalizedLineLabeling ambient.incidence)
    {gamma : RawTrajectory d ambient.incidence.lineCount} :
    FullTrajectoryPrescribedCMoleculeReductionCandidate
        epsilon gamma tau terminal →
      CMoleculePrefixReductionView ambient → Type where
  | zeroLayer
      (candidate : ZeroLayerPrescribedTopologicalReduction
        epsilon gamma tau terminal) :
      Definition317CandidateRelativeViewRealization labels
        (.zeroLayer candidate) (.submolecule ∅)
  | positiveSubmolecule
      (candidate : PrescribedCMoleculeReductionCandidate
        epsilon gamma tau terminal)
      (completed : AtomSubmolecule ambient)
      (realization : Definition317PositiveCandidateSubmoleculeRealization
        labels candidate completed) :
      Definition317CandidateRelativeViewRealization labels
        (.positiveLayers candidate) (.submolecule completed)
  | positiveOutside
      (candidate : PrescribedCMoleculeReductionCandidate
        epsilon gamma tau terminal)
      (realization : Definition317PositiveCandidateOutsideAmbientRealization
        labels candidate) :
      Definition317CandidateRelativeViewRealization labels
        (.positiveLayers candidate) .outsideAmbient

/-! ## Strong extension-invariance certificate -/

/-- A strong extension-invariance specification for one oracle-selected
relative reduction view of a closed admissible history.

`extension_exists` prevents the universal clauses from being vacuous.
`candidate_exists_for_extension` is the proposed history-local existence part of
Remark 3.9 for every admissible future germ.  `every_candidate_classifies`
states uniqueness only at the relative-view level, not uniqueness of complete
`MoleculeData` up to isomorphism, and demands independence of that future
germ.  Candidates are restricted to the oracle's explicit Footnote-6
layer index, preserving the source's closed-band ambiguity at multiples of
`tau` rather than imposing an unprinted tie-breaking rule. -/
structure Definition317HistoryReductionWitness
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ}
    {tau terminal : ℝ≥0}
    (labels : NormalizedLineLabeling ambient.incidence)
    (history : AdmissibleHistory d ambient.incidence.lineCount epsilon terminal)
    (layerIndex : PrescribedPrefixLayerIndex tau terminal)
    (view : CMoleculePrefixReductionView ambient) : Prop where
  extension_exists :
    ∃ gamma : RawTrajectory d ambient.incidence.lineCount,
      AdmissibleTrajectory epsilon gamma ∧
        restrictTrajectory gamma terminal = history.1
  candidate_exists_for_extension :
    ∀ (gamma : RawTrajectory d ambient.incidence.lineCount),
      AdmissibleTrajectory epsilon gamma →
      restrictTrajectory gamma terminal = history.1 →
      ∃ candidate : FullTrajectoryPrescribedCMoleculeReductionCandidate
          epsilon gamma tau terminal,
        candidate.layerIndex = layerIndex ∧
          Nonempty
            (Definition317CandidateRelativeViewRealization
              labels candidate view)
  every_candidate_classifies :
    ∀ (gamma : RawTrajectory d ambient.incidence.lineCount),
      AdmissibleTrajectory epsilon gamma →
      restrictTrajectory gamma terminal = history.1 →
      ∀ candidate : FullTrajectoryPrescribedCMoleculeReductionCandidate
          epsilon gamma tau terminal,
        candidate.layerIndex = layerIndex →
          Nonempty
            (Definition317CandidateRelativeViewRealization
              labels candidate view)

/-! ## Extension invariance of the selected oracle -/

/-- The strong extension-invariance target for a C-molecule prescription
context and one normalized physical labeling.

For every terminal time and admissible closed history, the oracle-selected
relative view and layer index must carry the extension-independent witness
above.  The existing oracle fields supply only uniqueness for its own
abstract relation; this predicate requires actual Footnote-6 candidates to
classify the same relative view for every global extension.  No theorem here
constructs such a witness or resolves the terminal outgoing-germ issue. -/
def Definition317ReductionOracleExtensionInvariant
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d ambient epsilon tau)
    (labels : NormalizedLineLabeling ambient.incidence) : Prop :=
  ∀ (terminal : ℝ≥0)
    (history : AdmissibleHistory d ambient.incidence.lineCount epsilon terminal),
    Definition317HistoryReductionWitness labels history
      (context.reductionOracle.layerIndex terminal history)
      (context.reductionOracle.view terminal history)

/-- Extension invariance retains the oracle's `outsideAmbient` branch and
supplies a matching actual candidate for it just as for an internal
submolecule view. -/
theorem Definition317ReductionOracleExtensionInvariant.candidateExists
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {context : CMoleculePrescriptionContext d ambient epsilon tau}
    {labels : NormalizedLineLabeling ambient.incidence}
    (sound : Definition317ReductionOracleExtensionInvariant context labels)
    (terminal : ℝ≥0)
    (history : AdmissibleHistory d ambient.incidence.lineCount epsilon terminal)
    (gamma : RawTrajectory d ambient.incidence.lineCount)
    (admissible : AdmissibleTrajectory epsilon gamma)
    (history_eq : restrictTrajectory gamma terminal = history.1) :
    ∃ candidate : FullTrajectoryPrescribedCMoleculeReductionCandidate
        epsilon gamma tau terminal,
      candidate.layerIndex =
          context.reductionOracle.layerIndex terminal history ∧
        Nonempty
          (Definition317CandidateRelativeViewRealization labels candidate
            (context.reductionOracle.view terminal history)) :=
  (sound terminal history).candidate_exists_for_extension
    gamma admissible history_eq

/-- The oracle's own zero-layer field remains compatible with the semantic
certificate: its selected relative view is the empty atom-submolecule. -/
theorem Definition317ReductionOracleExtensionInvariant.selectedView_eq_empty_of_zeroLayer
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {context : CMoleculePrescriptionContext d ambient epsilon tau}
    {labels : NormalizedLineLabeling ambient.incidence}
    (_sound : Definition317ReductionOracleExtensionInvariant context labels)
    (terminal : ℝ≥0)
    (history : AdmissibleHistory d ambient.incidence.lineCount epsilon terminal)
    (hzero :
      (context.reductionOracle.layerIndex terminal history).1 = 0) :
    context.reductionOracle.view terminal history = .submolecule ∅ :=
  context.reductionOracle.view_eq_empty_of_zeroLayer terminal history hzero

/-! ## Prescription predicates with the strong extension target -/

/-- Definition 3.17's C-molecule prescription predicate strengthened by the
explicit extension-invariance target above.  This is a useful sufficient
interface, not the source-facing predicate used by Definition 3.23. -/
def definition317ExtensionInvariantMoleculePrescriptionPredicate
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d data epsilon tau) :
    MoleculePrescriptionPredicate d data epsilon :=
  fun dynamics =>
    definition317MoleculePrescriptionPredicate context dynamics ∧
      Definition317ReductionOracleExtensionInvariant context dynamics.labels

/-- Extension invariance for the C-molecule selected after all O-atoms are
deleted, with physical labels transported along the certified line
equivalence. -/
def Definition317GeneralReductionOracleExtensionInvariant
    {d : ℕ} {source : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    (context : GeneralMoleculePrescriptionContext d source epsilon tau)
    (labels : NormalizedLineLabeling source.incidence) : Prop :=
  Definition317ReductionOracleExtensionInvariant context.targetContext
    (context.deleted.deletion.transportNormalizedLineLabeling labels)

/-- Definition 3.17's general-molecule prescription strengthened by both the
all-O-deletion governing property and extension invariance of the selected
C-molecule's reduction oracle. -/
def definition317ExtensionInvariantGeneralMoleculePrescriptionPredicate
    {d : ℕ} {source : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    (context : GeneralMoleculePrescriptionContext d source epsilon tau) :
    MoleculePrescriptionPredicate d source epsilon :=
  fun dynamics =>
    definition317GeneralMoleculePrescriptionPredicate context dynamics ∧
      Definition317GeneralReductionOracleExtensionInvariant context
        dynamics.labels

/-- The extension-invariant general predicate exposes its Boolean gate and
the additional strong target separately. -/
theorem definition317ExtensionInvariantGeneralMoleculePrescriptionPredicate_iff
    {d : ℕ} {source : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    (context : GeneralMoleculePrescriptionContext d source epsilon tau)
    (dynamics : MoleculePrescribedDynamicsData d source epsilon) :
    definition317ExtensionInvariantGeneralMoleculePrescriptionPredicate
        context dynamics ↔
      dynamics.governingProperty =
          generalMoleculePrescribedGoverningProperty context dynamics.labels ∧
        Definition317GeneralReductionOracleExtensionInvariant context
          dynamics.labels := by
  rfl

end

end Boltzmann.Molecule
