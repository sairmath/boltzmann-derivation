module

public import Boltzmann.HardSphere.Equation588CandidateInitialLinkGraphEquiv
public import Boltzmann.HardSphere.Equation588CandidateTerminalRootCap
public import Boltzmann.Molecule.InitialLinkSimpleEdgeCarrier
public import Boltzmann.Combinatorics.FiniteMultigraphForestEmbedding

/-!
# Literal initial-forest summands and the equation-(5.88) forward construction

Source: equation (5.71) and its no-isolated-vertex forest restriction,
printed page 54; the same forest L in equation (5.87), printed page 57;
and the initial-link support and gluing correspondence after equation (5.88),
printed page 58, of the locked arXiv:2408.07818v3 paper.

The source summand is a literal finite set of unordered endpoint pairs on
H0, with its printed forest and full-support requirements. Realizes means
equality of the complete natural-label endpoint-pair sets, not equality of
support and not a target-forest hypothesis. Actual link injectivity produces
an edge equivalence. Full support produces the H0-to-bottom-line embedding,
and exact endpoint transport proves the complete bottom forest while
retaining all extra bottom lines as isolated vertices.

The final constructor consumes the original exact source sequence, its
explicit inherited-label kernel, the outer terminal cap, an actual forest
summand, and its complete endpoint identification with the first piece.
Pregluing support, intermediate caps, all corrected representative clauses,
and the prescribed exact root-fiber member are then derived. It asserts no
arbitrary-H0 existence, singleton resolution, arbitrary-source realization,
source-quotient coherence, reverse coverage, finite enumeration, or
equation-(5.88) sum/integral identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

abbrev Equation571InitialVertex (H0 : Finset ℕ) :=
  {label : ℕ // label ∈ H0}

def equation571InitialPairGraph {H0 : Finset ℕ}
    (pairs : Finset (Sym2 (Equation571InitialVertex H0))) :
    FiniteUndirectedMultigraph (Equation571InitialVertex H0)
      {pair : Sym2 (Equation571InitialVertex H0) // pair ∈ pairs} where
  endpoints edge := edge.1

/-- The literal source summand restriction following equation (5.71): an
extensional set of unordered pairs on exactly H0, a forest, and no isolated
vertex. This does not assert existence for every H0. -/
structure Equation571InitialForestSummand (H0 : Finset ℕ) where
  pairs : Finset (Sym2 (Equation571InitialVertex H0))
  forest : (equation571InitialPairGraph pairs).IsForest
  fullSupport : ∀ vertex : Equation571InitialVertex H0,
    ∃ pair ∈ pairs, vertex ∈ pair

abbrev Equation571InitialForestSummand.Edge {H0 : Finset ℕ}
    (forest : Equation571InitialForestSummand H0) :=
  {pair : Sym2 (Equation571InitialVertex H0) // pair ∈ forest.pairs}

def Equation571InitialForestSummand.labelPairs {H0 : Finset ℕ}
    (forest : Equation571InitialForestSummand H0) : Finset (Sym2 ℕ) :=
  forest.pairs.image (Sym2.map Subtype.val)

def equation571InitialLinkLabelPair (M : LabeledMolecule)
    (link : M.data.incidence.Link) : Sym2 ℕ :=
  Sym2.map M.labels (M.data.links.linkLines M.wellFormed.lineEndWellFormed link)

def equation571InitialLinkLabelPairs (M : LabeledMolecule) : Finset (Sym2 ℕ) :=
  M.data.incidence.linkFinset.image (equation571InitialLinkLabelPair M)

theorem equation571InitialLinkLabelPair_injective (M : LabeledMolecule) :
    Function.Injective (equation571InitialLinkLabelPair M) := by
  intro first second equal
  apply M.wellFormed.initialLinkWellFormed.linkEnds_injective
  apply M.wellFormed.lineEndWellFormed.bottomEndPairEquivLinePair.injective
  exact (Sym2.map.injective M.labels.injective) equal

/-- This bridge identifies every complete endpoint pair, not just its label
support. It contains no molecule-forest or graph-transport assumption. -/
def Equation571InitialForestSummand.Realizes {H0 : Finset ℕ}
    (forest : Equation571InitialForestSummand H0) (M : LabeledMolecule) : Prop :=
  equation571InitialLinkLabelPairs M = forest.labelPairs

theorem Equation571InitialForestSummand.exists_link_of_realizes
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (M : LabeledMolecule) (identification : forest.Realizes M)
    (edge : forest.Edge) :
    ∃ link : M.data.incidence.Link,
      equation571InitialLinkLabelPair M link = Sym2.map Subtype.val edge.1 := by
  have belongs : Sym2.map Subtype.val edge.1 ∈ equation571InitialLinkLabelPairs M := by
    rw [identification]
    exact Finset.mem_image.mpr ⟨edge.1, edge.2, rfl⟩
  obtain ⟨link, _mem, naming⟩ := Finset.mem_image.mp belongs
  exact ⟨link, naming⟩

def Equation571InitialForestSummand.linkOfRealizes
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (M : LabeledMolecule) (identification : forest.Realizes M)
    (edge : forest.Edge) : M.data.incidence.Link :=
  Classical.choose (forest.exists_link_of_realizes M identification edge)

@[simp] theorem Equation571InitialForestSummand.linkOfRealizes_labelPair
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (M : LabeledMolecule) (identification : forest.Realizes M)
    (edge : forest.Edge) :
    equation571InitialLinkLabelPair M (forest.linkOfRealizes M identification edge) =
      Sym2.map Subtype.val edge.1 :=
  Classical.choose_spec (forest.exists_link_of_realizes M identification edge)

def Equation571InitialForestSummand.linkEquivOfRealizes
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (M : LabeledMolecule) (identification : forest.Realizes M) :
    forest.Edge ≃ M.data.incidence.Link :=
  Equiv.ofBijective (forest.linkOfRealizes M identification) ⟨by
    intro first second equal
    have labelEqual := congrArg (equation571InitialLinkLabelPair M) equal
    rw [forest.linkOfRealizes_labelPair, forest.linkOfRealizes_labelPair] at labelEqual
    exact Subtype.ext ((Sym2.map.injective Subtype.val_injective) labelEqual), by
    intro link
    have belongs : equation571InitialLinkLabelPair M link ∈ forest.labelPairs := by
      rw [← identification]
      exact Finset.mem_image.mpr ⟨link, M.data.incidence.mem_linkFinset link, rfl⟩
    obtain ⟨pair, hpair, naming⟩ := Finset.mem_image.mp belongs
    refine ⟨⟨pair, hpair⟩, ?_⟩
    apply equation571InitialLinkLabelPair_injective M
    exact (forest.linkOfRealizes_labelPair M identification ⟨pair, hpair⟩).trans naming⟩

@[simp] theorem Equation571InitialForestSummand.linkEquivOfRealizes_labelPair
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (M : LabeledMolecule) (identification : forest.Realizes M)
    (edge : forest.Edge) :
    equation571InitialLinkLabelPair M (forest.linkEquivOfRealizes M identification edge) =
      Sym2.map Subtype.val edge.1 :=
  forest.linkOfRealizes_labelPair M identification edge

theorem Equation571InitialForestSummand.initialLinkLabelSet_eq_of_realizes
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (M : LabeledMolecule) (identification : forest.Realizes M) :
    initialLinkLabelSet M = H0 := by
  ext label
  constructor
  · intro belongs
    obtain ⟨line, ⟨link, incident⟩, rfl⟩ := (mem_initialLinkLabelSet M label).mp belongs
    obtain ⟨edge, rfl⟩ := (forest.linkEquivOfRealizes M identification).surjective link
    have labelIncident : M.labels line ∈
        equation571InitialLinkLabelPair M (forest.linkEquivOfRealizes M identification edge) :=
      Sym2.mem_map.mpr ⟨line, incident, rfl⟩
    rw [forest.linkEquivOfRealizes_labelPair] at labelIncident
    obtain ⟨vertex, _mem, equal⟩ := Sym2.mem_map.mp labelIncident
    rw [← equal]
    exact vertex.2
  · intro belongs
    obtain ⟨pair, hpair, incident⟩ := forest.fullSupport ⟨label, belongs⟩
    let edge : forest.Edge := ⟨pair, hpair⟩
    have labelIncident : label ∈
        equation571InitialLinkLabelPair M (forest.linkEquivOfRealizes M identification edge) := by
      rw [forest.linkEquivOfRealizes_labelPair]
      exact Sym2.mem_map.mpr ⟨⟨label, belongs⟩, incident, rfl⟩
    obtain ⟨line, lineIncident, equal⟩ := Sym2.mem_map.mp labelIncident
    exact (mem_initialLinkLabelSet M label).mpr
      ⟨line, ⟨forest.linkEquivOfRealizes M identification edge, lineIncident⟩, equal⟩

def equation571BottomInitialLinkEquivOfLowestOne
    (M : LabeledMolecule) (hLo : M.data.layers.bounds.ellLo = 1) :
    M.data.incidence.Link ≃ M.data.BottomInitialLinkEdge M.wellFormed where
  toFun link := ⟨link, M.data.isBottomInitialLinkEdge_of_ellLo_eq_one M.wellFormed hLo link⟩
  invFun edge := edge.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

theorem equation571BottomInitialLinkEndpoints_map_value
    (M : LabeledMolecule) (edge : M.data.BottomInitialLinkEdge M.wellFormed) :
    Sym2.map Subtype.val (M.data.bottomInitialLinkEndpoints M.wellFormed edge) =
      M.data.links.linkLines M.wellFormed.lineEndWellFormed edge.1 := by
  obtain ⟨first, second, joins, naming⟩ :=
    M.data.bottomInitialLinkEndpoints_spec M.wellFormed edge
  rw [naming, Sym2.map_mk]
  exact joins.symm

def Equation571InitialForestSummand.vertexEmbeddingOfRealizes
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (M : LabeledMolecule) (identification : forest.Realizes M)
    (hLo : M.data.layers.bounds.ellLo = 1) :
    Equation571InitialVertex H0 ↪ M.data.BottomLayerLine where
  toFun vertex := by
    have hH0 : H0 ⊆ M.labels.labelSet := by
      rw [← forest.initialLinkLabelSet_eq_of_realizes M identification]
      exact initialLinkLabelSet_subset_labelSet M
    let line := (M.labels.linesLabeledByEquiv H0 hH0).symm vertex
    have linked : M.data.LineHasInitialLink M.wellFormed line.1 := by
      apply (mem_linesWithInitialLink M line.1).mp
      have supportEqual : M.labels.linesLabeledBy H0 = linesWithInitialLink M := by
        rw [← forest.initialLinkLabelSet_eq_of_realizes M identification,
          linesLabeledBy_initialLinkLabelSet]
      simpa only [supportEqual] using line.2
    refine ⟨line.1, ?_⟩
    obtain ⟨link, incident⟩ := linked
    exact M.data.line_mem_bottomLayer_of_initialLinkIncident_of_ellLo_eq_one
      M.wellFormed hLo link line.1 incident
  inj' := by
    intro first second equal
    have hH0 : H0 ⊆ M.labels.labelSet := by
      rw [← forest.initialLinkLabelSet_eq_of_realizes M identification]
      exact initialLinkLabelSet_subset_labelSet M
    apply (M.labels.linesLabeledByEquiv H0 hH0).symm.injective
    exact Subtype.ext (congrArg (fun line : M.data.BottomLayerLine => line.1) equal)

@[simp] theorem Equation571InitialForestSummand.vertexEmbeddingOfRealizes_label
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (M : LabeledMolecule) (identification : forest.Realizes M)
    (hLo : M.data.layers.bounds.ellLo = 1)
    (vertex : Equation571InitialVertex H0) :
    M.labels (forest.vertexEmbeddingOfRealizes M identification hLo vertex).1 = vertex.1 :=
  M.labels.linesLabeledByEquiv_symm_label H0 _ vertex

theorem Equation571InitialForestSummand.linkLines_map_of_realizes
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (M : LabeledMolecule) (identification : forest.Realizes M)
    (hLo : M.data.layers.bounds.ellLo = 1) (edge : forest.Edge) :
    M.data.links.linkLines M.wellFormed.lineEndWellFormed
        (forest.linkEquivOfRealizes M identification edge) =
      Sym2.map (fun vertex => (forest.vertexEmbeddingOfRealizes M identification hLo vertex).1)
        edge.1 := by
  apply Sym2.map.injective M.labels.injective
  change equation571InitialLinkLabelPair M (forest.linkEquivOfRealizes M identification edge) = _
  rw [forest.linkEquivOfRealizes_labelPair, Sym2.map_map]
  congr 1
  funext vertex
  exact (forest.vertexEmbeddingOfRealizes_label M identification hLo vertex).symm

/-- Literal source-forest pairs become the complete bottom initial-link
graph. All other bottom particle lines remain isolated; none are discarded. -/
theorem Equation571InitialForestSummand.bottomInitialLinkGraphIsForest_of_realizes
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (M : LabeledMolecule) (identification : forest.Realizes M)
    (hLo : M.data.layers.bounds.ellLo = 1) :
    M.data.BottomInitialLinkGraphIsForest M.wellFormed := by
  let vertexEmbedding := forest.vertexEmbeddingOfRealizes M identification hLo
  let edgeEquiv := (forest.linkEquivOfRealizes M identification).trans
    (equation571BottomInitialLinkEquivOfLowestOne M hLo)
  apply FiniteUndirectedMultigraph.isForest_of_vertexEmbedding_edgeEquiv
    (equation571InitialPairGraph forest.pairs)
    (M.data.bottomInitialLinkMultigraph M.wellFormed)
    vertexEmbedding edgeEquiv _ forest.forest
  intro edge
  apply Sym2.map.injective Subtype.val_injective
  change Sym2.map Subtype.val
      (M.data.bottomInitialLinkEndpoints M.wellFormed (edgeEquiv edge)) = _
  rw [equation571BottomInitialLinkEndpoints_map_value, Sym2.map_map]
  exact forest.linkLines_map_of_realizes M identification hLo edge

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

theorem equation588FirstPiece_bottomForest_of_literalInitialForest
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (forest : Equation571InitialForestSummand
      (data.roots (equation588ZeroRootIndex ell)))
    (identification : forest.Realizes data.firstPiece) :
    data.firstPiece.data.BottomInitialLinkGraphIsForest data.firstPiece.wellFormed :=
  forest.bottomInitialLinkGraphIsForest_of_realizes data.firstPiece identification
    (equation588Piece_singleLayerAt data.toEquation587ExactRegularRepresentativeSequence
      (equation588FirstPositiveLayer ell)).1

theorem equation588Candidate_bottomForest_of_literalInitialForest
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (forest : Equation571InitialForestSummand
      (data.roots (equation588ZeroRootIndex ell)))
    (identification : forest.Realizes data.firstPiece) :
    (equation588CandidateMoleculeData data.toEquation587ExactRegularRepresentativeSequence).BottomInitialLinkGraphIsForest
        (equation588CandidateMoleculeData_wellFormed
          data.toEquation587ExactRegularRepresentativeSequence) :=
  (equation588BottomInitialLinkGraphIsForest_iff
    data.toEquation587ExactRegularRepresentativeSequence).mp
      (equation588FirstPiece_bottomForest_of_literalInitialForest data forest identification)

/-- The exact support field is derived from the literal forest's full
support and complete endpoint-pair identification; it is not supplied again. -/
def equation588PregluingDataOfLiteralInitialForest
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (forest : Equation571InitialForestSummand
      (sequence.roots (equation588ZeroRootIndex ell)))
    (identification : forest.Realizes
      (sequence.pieces (equation588FirstPositiveLayer ell)).1) :
    Equation588ExactRegularPregluingData parameters ell H where
  toEquation587ExactRegularRepresentativeSequence := sequence
  firstInitialLinkLabelSet_eq :=
    forest.initialLinkLabelSet_eq_of_realizes
      (sequence.pieces (equation588FirstPositiveLayer ell)).1 identification

@[simp] theorem equation588PregluingDataOfLiteralInitialForest_toSequence
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (forest : Equation571InitialForestSummand
      (sequence.roots (equation588ZeroRootIndex ell)))
    (identification : forest.Realizes
      (sequence.pieces (equation588FirstPositiveLayer ell)).1) :
    (equation588PregluingDataOfLiteralInitialForest
      sequence forest identification).toEquation587ExactRegularRepresentativeSequence = sequence := rfl

/-- All corrected Definition-3.20 clauses follow for the candidate from
the original coherent sequence, its literal initial-forest summand, full
endpoint-pair identification, inherited-label kernel, and terminal cap.
No independent support, intermediate-cap, or bottom-forest premise remains. -/
theorem equation588Candidate_exactIsFRepresentative_of_literalInitialForest
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588InheritedLabelKernelExact sequence)
    (hterminal : H.card ≤ parameters.A ell.1)
    (forest : Equation571InitialForestSummand
      (sequence.roots (equation588ZeroRootIndex ell)))
    (identification : forest.Realizes
      (sequence.pieces (equation588FirstPositiveLayer ell)).1) :
    MoleculeData.ExactIsFRepresentative (parameters.fParameters ell)
      (equation588CandidateLabeledMolecule sequence hkernel) := by
  let data := equation588PregluingDataOfLiteralInitialForest
    sequence forest identification
  apply (equation588Candidate_exactIsFRepresentative_iff_terminalCap_and_firstForest
    data hkernel).mpr
  exact ⟨hterminal, equation588FirstPiece_bottomForest_of_literalInitialForest
    data forest identification⟩

/-- The literal source-domain witness constructs the actual candidate
class in the prescribed root fiber. This is a forward constructor only:
no arbitrary-sequence realization, quotient coherence, reverse coverage,
finite enumeration, or equation-(5.88) sum identity is asserted. -/
def equation588CandidateSourceExactFRootFiberOfLiteralInitialForest
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588InheritedLabelKernelExact sequence)
    (hterminal : H.card ≤ parameters.A ell.1)
    (forest : Equation571InitialForestSummand
      (sequence.roots (equation588ZeroRootIndex ell)))
    (identification : forest.Realizes
      (sequence.pieces (equation588FirstPositiveLayer ell)).1) :
    Proposition325SourceExactFRootFiber parameters ell H :=
  ⟨Quotient.mk _
    ⟨equation588CandidateLabeledMolecule sequence hkernel,
      equation588Candidate_exactIsFRepresentative_of_literalInitialForest
        sequence hkernel hterminal forest identification⟩,
    equation588CandidateLabeledMolecule_rootLabelSet_eq sequence hkernel⟩

@[simp] theorem equation588CandidateSourceExactFRootFiberOfLiteralInitialForest_class
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588InheritedLabelKernelExact sequence)
    (hterminal : H.card ≤ parameters.A ell.1)
    (forest : Equation571InitialForestSummand
      (sequence.roots (equation588ZeroRootIndex ell)))
    (identification : forest.Realizes
      (sequence.pieces (equation588FirstPositiveLayer ell)).1) :
    (equation588CandidateSourceExactFRootFiberOfLiteralInitialForest
        sequence hkernel hterminal forest identification).1 =
      (Quotient.mk _
        ⟨equation588CandidateLabeledMolecule sequence hkernel,
          equation588Candidate_exactIsFRepresentative_of_literalInitialForest
            sequence hkernel hterminal forest identification⟩ :
        ExactDefinition320F (parameters.fParameters ell)) := rfl

end

end Boltzmann.HardSphere
