module

public import Boltzmann.HardSphere.Definition322EndDecoration
public import Boltzmann.HardSphere.Definition514MarkedPenroseSummandNaturality
public import Boltzmann.HardSphere.Section5Equation588InitialForestWeight

/-!
# Original marked inputs in the geometric C-source term

Equations (5.71), (5.86)--(5.87), arXiv:2408.07818v3, pp.54 and 57.
The preceding H configuration is read by its actual line labels. Every
complementary particle gets the original one-particle factor. Each step
then uses the genuine geometric (3.10) operator, the original nonroot
Lebesgue volume and epsilon exponent. Free retagging keeps these actual
inputs and boundary coordinates, not just an arbitrary density.

The ordered recursion below feeds the entire preceding integral into the
next step and starts with the actual literal forest product. It evaluates
both decorations of the same given regular representative sequence. It
neither changes the original class index nor proves that its retagged
representatives form the same class, or that any concrete value is nonzero.
The real integrals retain their usual Bochner totalization when not
integrable; no unproved integrability or outer reindexing is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5GeometricCSourceWeight
open Classical Boltzmann.Molecule MeasureTheory
open Definition322323GeometricDynamicsIntegral
open scoped NNReal BigOperators
noncomputable section

/-- Change only end decorations; all physical labels, layers and actual
link endpoints are retained by the existing retag construction. -/
def freeMolecule (M : LabeledMolecule) : LabeledMolecule where
  data := M.data.definition73FreeEndRetag
  wellFormed := M.wellFormed.definition73FreeEndRetag
  labels := ⟨M.labels.toEmbedding⟩

/-- The independently selected literal initial forest sees the same
unordered physical label pairs after retagging, including every actual
link identity. No forest is selected from the retagged candidate. -/
theorem initialLinkLabelPairs_freeMolecule (M : LabeledMolecule) :
    equation571InitialLinkLabelPairs (freeMolecule M) = equation571InitialLinkLabelPairs M := by
  have pairs (link : M.data.incidence.Link) :
      equation571InitialLinkLabelPair (freeMolecule M) link =
        equation571InitialLinkLabelPair M link := by
    change Sym2.map M.labels
        (M.data.links.definition73FreeEndRetag.linkLines
          M.wellFormed.definition73FreeEndRetag.lineEndWellFormed link) =
      Sym2.map M.labels (M.data.links.linkLines M.wellFormed.lineEndWellFormed link)
    exact congrArg (Sym2.map M.labels)
      (M.data.links.definition73FreeEndRetag_linkLines M.wellFormed.lineEndWellFormed
        M.wellFormed.definition73FreeEndRetag.lineEndWellFormed link)
  unfold equation571InitialLinkLabelPairs
  exact congrArg (fun reader : M.data.incidence.Link → Sym2 ℕ =>
    M.data.incidence.linkFinset.image reader) (funext pairs)

/-- The SAME original literal L realizes either endpoint decoration.
This includes its actual pair set, not only its vertex set or size. -/
theorem forestRealizes_freeMolecule_iff {H0 : Finset ℕ}
    (forest : Equation571InitialForestSummand H0) (M : LabeledMolecule) :
    forest.Realizes (freeMolecule M) ↔ forest.Realizes M := by
  unfold Equation571InitialForestSummand.Realizes
  rw [initialLinkLabelPairs_freeMolecule]

/-- Literal marked input of (5.86): fA on p(M) minus H, and the whole
preceding function on H, evaluated in the original canonical line chart. -/
def sourceInput (M : LabeledMolecule) (previous : Finset ℕ)
    (included : previous ⊆ M.labels.labelSet) {d : ℕ}
    (fA : PhasePoint d → ℝ) (prior : LabelConfiguration d previous → ℝ)
    (phases : Configuration d M.data.incidence.lineCount) : ℝ :=
  (∏ line : M.data.incidence.Line,
    if M.labels line ∈ previous then 1 else fA (phases line.val)) *
      prior (fun label => phases (((M.labels.linesLabeledByEquiv previous included).symm label).1.val))

/-- This is exactly the pre-existing marked (5.42)/(5.86) input, including
its joint H factor, with no new density identification premise. -/
theorem sourceInput_eq_originalMarked {caps : Definition57Parameters} {layer : ℕ}
    {Q : Finset ℕ} (marked : Definition514MarkedExactFAtRoot caps layer Q)
    (d : ℕ) (fA : PhasePoint d → ℝ)
    (prior : Definition514MarkedLabelConfiguration d marked → ℝ) :
    sourceInput marked.molecule.1 marked.previousLabels marked.previousLabels_subset fA prior =
      definition514MarkedEquation542Input d marked fA prior := rfl

/-- The source's own marked input is unchanged by freeing end decorations.
Both the complementary tensor and each literal H coordinate are retained. -/
theorem sourceInput_freeMolecule (M : LabeledMolecule) (previous : Finset ℕ)
    (included : previous ⊆ M.labels.labelSet) {d : ℕ}
    (fA : PhasePoint d → ℝ) (prior : LabelConfiguration d previous → ℝ) :
    sourceInput (freeMolecule M) previous included fA prior =
      sourceInput M previous included fA prior := rfl

/-- One original geometric unsigned source step. The external Q coordinates
are the actual root labels, and the integrated variables are exactly the
original nonroot lines, with their original product Lebesgue volume. -/
def sourceStep (M : LabeledMolecule) (isC : M.data.IsCMolecule)
    (previous Q : Finset ℕ) (included : previous ⊆ M.labels.labelSet)
    (roots : M.labels.rootLabelSet M.data.layers = Q)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : PhasePoint d → ℝ)
    (prior : LabelConfiguration d previous → ℝ) (root : LabelConfiguration d Q) : ℝ :=
  associatedIntegralEpsilonFactor d M.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d M.data,
      geometricUnsignedOperator (allODeletedCMoleculeSelf M.data M.wellFormed isC)
        (MoleculeDataIso.canonicalNormalizedLineLabeling M.data) hd positive tau
        (sourceInput M previous included fA prior)
        (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling M.data)
          (rootConfigurationFromLabels M roots root, nonroot))

/-- Free retagging preserves the actual marked source step: its own input,
external root parameters, nonroot integration carrier, volume and epsilon
factor are identified, in addition to the actual geometric operator. -/
theorem sourceStep_freeMolecule (M : LabeledMolecule) (isC : M.data.IsCMolecule)
    (previous Q : Finset ℕ) (included : previous ⊆ M.labels.labelSet)
    (roots : M.labels.rootLabelSet M.data.layers = Q)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : PhasePoint d → ℝ)
    (prior : LabelConfiguration d previous → ℝ) :
    sourceStep (freeMolecule M) isC previous Q included roots hd positive tau fA prior =
      sourceStep M isC previous Q included roots hd positive tau fA prior := by
  funext root
  unfold sourceStep
  congr 1
  apply integral_congr_ae
  filter_upwards [] with nonroot
  exact Definition322EndDecoration.unsignedOperator_freeEndRetag M.wellFormed isC
    (MoleculeDataIso.canonicalNormalizedLineLabeling M.data) hd positive tau _ _

/-- Literal initial value in (5.87), from (5.71): the full H0 density
tensor and the actual forest's unordered pair-distance factors, with one
explicit near/far boundary convention for each original forest edge. -/
def initialForestInput {d : ℕ} {H0 : Finset ℕ}
    (forest : Equation571InitialForestSummand H0) (epsilon : ℝ)
    (fA : ApproximateOneParticleDensity d)
    (boundary : forest.Edge → InitialLinkBoundaryConvention)
    (phases : LabelConfiguration d H0) : ℝ :=
  (∏ label : {label : ℕ // label ∈ H0}, |fA 0 (phases label)|) *
    ∏ edge : forest.Edge, initialLinkDistanceFactor (boundary edge) d epsilon
      (Section5Equation588.literalInitialForestDistance phases edge.1)

private def rootIndex {ell : ℕ} (n : ℕ) (bounded : n ≤ ell) : CumulantLayerIndex ell :=
  ⟨n, Finset.mem_Icc.mpr ⟨Nat.zero_le n, bounded⟩⟩

private def nextPiece {ell : ℕ} (n : ℕ) (bounded : n + 1 ≤ ell) : PositiveCumulantLayerIndex ell :=
  ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, bounded⟩⟩

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The ordered C-source summand of (5.87), through an arbitrary prefix.
False evaluates the original pieces; true evaluates their free retags with
the SAME literal root sets, original fA factors and original initial L.
This Boolean chooses an evaluation, not a new summation domain or quotient. -/
def iteratedSourceWeight
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (isC : ∀ piece, (sequence.pieces piece).1.data.IsCMolecule)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
    (boundary : forest.Edge → InitialLinkBoundaryConvention) (freed : Bool) :
    (n : ℕ) → (bounded : n ≤ ell.1) →
      LabelConfiguration d (sequence.roots (rootIndex n bounded)) → ℝ
  | 0, _ => initialForestInput forest epsilon fA boundary
  | n + 1, bounded =>
      let piece := nextPiece n bounded
      let M := (sequence.pieces piece).1
      let prior := iteratedSourceWeight sequence isC hd positive tau fA forest boundary freed n (by omega)
      let factor := fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
      if freed then
        sourceStep (freeMolecule M) (isC piece)
          (sequence.roots (equation587PreviousRootIndex piece))
          (sequence.roots (equation587CurrentRootIndex piece))
          (sequence.previousRoot_subset_labelSet piece) (sequence.piece_rootLabelSet_eq piece)
          hd positive tau factor prior
      else
        sourceStep M (isC piece)
          (sequence.roots (equation587PreviousRootIndex piece))
          (sequence.roots (equation587CurrentRootIndex piece))
          (sequence.previousRoot_subset_labelSet piece) (sequence.piece_rootLabelSet_eq piece)
          hd positive tau factor prior

/-- Equality of the complete original nested source evaluation and its
end-freed evaluation, at every prefix and terminal root. The initial forest,
all birth densities, every intermediate root function and every nonroot
integral are carried through the induction. No intermediate equality,
nonzero value, integrability or source-fiber multiplicity is assumed. -/
theorem iteratedSourceWeight_freeEndRetag
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (isC : ∀ piece, (sequence.pieces piece).1.data.IsCMolecule)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
    (boundary : forest.Edge → InitialLinkBoundaryConvention)
    (n : ℕ) (bounded : n ≤ ell.1) :
    iteratedSourceWeight sequence isC hd positive tau fA forest boundary true n bounded =
      iteratedSourceWeight sequence isC hd positive tau fA forest boundary false n bounded := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [iteratedSourceWeight, ite_true, Bool.false_eq_true, ite_false]
      rw [ih (by omega)]
      exact sourceStep_freeMolecule _ _ _ _ _ _ _ _ _ _ _

end
end Boltzmann.HardSphere.Section5GeometricCSourceWeight
