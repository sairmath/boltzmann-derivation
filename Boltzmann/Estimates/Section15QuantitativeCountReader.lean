module

public import Boltzmann.Estimates.Section15QuantitativeCountSymmetry
public import Boltzmann.Estimates.Section6InitialGainPackedRecovery
public import Boltzmann.Molecule.Section15ExactTruncationRawBounds

/-!
# Section 15 count, step S1: the complete physical code without top clause B

Locked source: arXiv:2408.07818v3, Definition 3.20(4) (printed page 32),
Proposition 7.2 and Part 2 of its proof (printed page 63), and the counting
paragraph of the proof of Proposition 6.3 (printed page 178). Definition
3.20(4) imposes (1a)–(1d) only for `ℓ' ≤ ℓ − 1`; the top layer `M_ℓ` "is
connected (apart from possible empty ends which are root particle lines) and
has only C-atoms", with `|M_ℓ|_p ≤ 3Λ_ℓ` and `ρ(M_ℓ) ≤ 2Γ`.

`TruncationCountClauses` lists exactly the Definition 3.20(4) clauses used
by the page-178 count. Clause (1d), the only clause changed by the
initial-gain correction, is not among them. The plain corrected truncation
predicate supplies them through `InitialGainMolecule.ofMolecule`.

The existing initial-gain physical reader needs clause B in every layer,
including the top. That fails when `κ = 0` and the top is nonempty. Here
clause B is replaced by the property it was used for: every induced empty
line of a layer crosses that layer. Lower layers prove it from clause B; the
top proves it from the top clause, since its induced empty lines are roots.
The existing complete code, recovery interface and gain packing are then
reused unchanged.

Nonclaims: no count is proved here, nothing about Proposition 6.3 or
equation (3.20) is asserted, and FRONT's positive-layer carrier is not used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeCount

open Classical Boltzmann.Molecule Boltzmann.Molecule.Section10 Boltzmann.HardSphere
open Section6InitialGainFiniteCode Section6InitialGainCodeRecovery
open Section6InitialGainPackedRecovery

noncomputable section

/-- The Definition 3.20(4) clauses read by the page-178 count, on the actual
decorated source. Clause (1d) is not needed and is not listed. -/
structure TruncationCountClauses (parameters : MoleculeData.Definition320Parameters)
    (source : InitialGainMolecule) : Prop where
  lowest : source.molecule.data.layers.bounds.ellLo = 1
  highest : source.molecule.data.layers.bounds.ellHi = parameters.ell
  lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan
  lowerA : ∀ layer : AtomLayer source.molecule.data.layers.bounds, layer.1 < parameters.ell →
    MoleculeData.ExactDefinition320ClauseAAt parameters source.molecule.data
      source.molecule.wellFormed layer
  lowerB : ∀ layer : AtomLayer source.molecule.data.layers.bounds, layer.1 < parameters.ell →
    source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer
  lowerForests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
    layer.1 < parameters.ell →
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer
  initialForest : source.molecule.data.BottomInitialLinkGraphIsForest source.molecule.wellFormed
  top : MoleculeData.Definition320TruncationTopClause parameters source.molecule.data
    source.molecule.wellFormed

/-- The plain corrected truncation predicate, read with an empty gain set. -/
theorem truncationCountClauses_ofMolecule
    {parameters : MoleculeData.Definition320Parameters} {M : LabeledMolecule}
    (member : MoleculeData.ExactIsFTruncationErrorRepresentative parameters M) :
    TruncationCountClauses parameters (InitialGainMolecule.ofMolecule M) :=
  ⟨member.1, member.2.1, member.2.2.1, member.2.2.2.1, member.2.2.2.2.1,
    member.2.2.2.2.2.1, member.2.2.2.2.2.2.1, member.2.2.2.2.2.2.2.2⟩

namespace TruncationCountClauses

variable {parameters : MoleculeData.Definition320Parameters} {source : InitialGainMolecule}
variable (clauses : TruncationCountClauses parameters source)
include clauses

/-- A layer which is not below `ℓ` is the top layer. -/
theorem eq_top_of_not_lt (layer : AtomLayer source.molecule.data.layers.bounds)
    (notBelow : ¬ layer.1 < parameters.ell) : layer = source.molecule.data.layers.bounds.top := by
  apply Subtype.ext
  have upper := AtomLayer.le_upper layer
  have highest := clauses.highest
  change layer.1 = source.molecule.data.layers.bounds.ellHi
  omega

/-- The top layer is not below `ℓ`. -/
theorem not_top_lt : ¬ (source.molecule.data.layers.bounds.top).1 < parameters.ell := by
  have highest := clauses.highest
  change ¬ source.molecule.data.layers.bounds.ellHi < parameters.ell
  omega

/-- Page 32: every induced empty line of every layer crosses that layer.
Lower layers use clause B; at the top the induced empty lines are roots. -/
theorem inducedEmpty_crosses (layer : AtomLayer source.molecule.data.layers.bounds)
    (line : source.molecule.data.incidence.Line)
    (empty : source.molecule.data.IsInducedEmptyLineAt layer line) :
    line ∈ source.molecule.data.layers.linesCrossingAt layer := by
  by_cases below : layer.1 < parameters.ell
  · exact source.molecule.data.crossesAt_of_isInducedEmptyLineAt source.molecule.wellFormed
      layer (clauses.lowerB layer below) line empty
  · have top := clauses.eq_top_of_not_lt layer below
    subst layer
    exact (source.molecule.data.layers.mem_linesCrossingAt _ _).mpr
      ((source.molecule.data.layers.lineCrossesAt_top_iff_isRootLine line).mpr
        (clauses.top.1.2 line empty))

/-- Every layer has at most the truncation line bound of occurring lines. -/
theorem layer_lines_le (layer : AtomLayer source.molecule.data.layers.bounds) :
    (source.molecule.data.layers.linesOccurringAt layer).card ≤
      parameters.section15TruncationLayerLineBound layer.1 := by
  by_cases equal : layer.1 = parameters.ell
  · have layerEq : layer = source.molecule.data.layers.bounds.top :=
      Subtype.ext (equal.trans clauses.highest.symm)
    rw [MoleculeData.Definition320Parameters.section15TruncationLayerLineBound, ite_eq_left equal,
      layerEq]
    exact clauses.top.2.2.1
  · have earlier : layer.1 < parameters.ell := lt_of_le_of_ne
      ((AtomLayer.le_upper layer).trans_eq clauses.highest) equal
    rw [MoleculeData.Definition320Parameters.section15TruncationLayerLineBound, ite_eq_right equal]
    exact MoleculeData.card_linesOccurringAt_le_particleCap_mul_clusterCap_sq parameters
      source.molecule.data source.molecule.wellFormed layer (clauses.lowerA layer earlier)
      (clauses.lowerB layer earlier)

/-- Every layer has at most the truncation atom bound of atoms. -/
theorem layer_atoms_le (layer : AtomLayer source.molecule.data.layers.bounds) :
    (source.molecule.data.layers.atomsAt layer).card ≤
      parameters.section15TruncationLayerAtomBound layer.1 := by
  by_cases equal : layer.1 = parameters.ell
  · have layerEq : layer = source.molecule.data.layers.bounds.top :=
      Subtype.ext (equal.trans clauses.highest.symm)
    rw [MoleculeData.Definition320Parameters.section15TruncationLayerAtomBound, ite_eq_left equal,
      layerEq]
    have raw := source.molecule.data.section15ExactLayer_atom_count_le_lines_add_rank
      source.molecule.wellFormed source.molecule.data.layers.bounds.top
    have lines := clauses.top.2.2.1
    have rank := clauses.top.2.2.2.1
    omega
  · have earlier : layer.1 < parameters.ell := lt_of_le_of_ne
      ((AtomLayer.le_upper layer).trans_eq clauses.highest) equal
    rw [MoleculeData.Definition320Parameters.section15TruncationLayerAtomBound, ite_eq_right equal,
      source.molecule.data.card_atomsAt_eq_card_layerCAtom_add_card_layerOAtom]
    exact Nat.add_le_add
      (source.molecule.card_layerCAtom_le_particleCap_mul_clusterCap_sq_mul_succ_recollisionCap
        parameters layer (clauses.lowerA layer earlier) (clauses.lowerB layer earlier))
      (source.molecule.data.card_layerOAtom_le_particleCap_mul_clusterCap parameters
        source.molecule.wellFormed layer (clauses.lowerA layer earlier)
        (clauses.lowerB layer earlier) (clauses.lowerForests layer earlier))

/-- The complete raw line count is at most the truncation line bound. -/
theorem lineCount_le :
    source.molecule.data.incidence.lineCount ≤ parameters.section15TruncationLineBound := by
  calc
    source.molecule.data.incidence.lineCount ≤
        ∑ layer : AtomLayer source.molecule.data.layers.bounds,
          (source.molecule.data.layers.linesOccurringAt layer).card :=
      source.molecule.data.layers.lineCount_le_sum_card_linesOccurringAt_of_allParticleLines
        clauses.lifespans
    _ ≤ ∑ layer : AtomLayer source.molecule.data.layers.bounds,
        parameters.section15TruncationLayerLineBound layer.1 :=
      Finset.sum_le_sum fun layer _ => clauses.layer_lines_le layer
    _ = parameters.section15TruncationLineBound := by
      rw [LayerBounds.sum_atomLayer_eq_sum_Icc, clauses.lowest, clauses.highest]
      rfl

/-- The complete raw atom count is at most the truncation atom bound. -/
theorem atomCount_le :
    source.molecule.data.incidence.atomCount ≤ parameters.section15TruncationAtomBound := by
  calc
    source.molecule.data.incidence.atomCount =
        ∑ layer : AtomLayer source.molecule.data.layers.bounds,
          (source.molecule.data.layers.atomsAt layer).card :=
      source.molecule.data.atomCount_eq_sum_card_atomsAt
    _ ≤ ∑ layer : AtomLayer source.molecule.data.layers.bounds,
        parameters.section15TruncationLayerAtomBound layer.1 :=
      Finset.sum_le_sum fun layer _ => clauses.layer_atoms_le layer
    _ = parameters.section15TruncationAtomBound := by
      rw [LayerBounds.sum_atomLayer_eq_sum_Icc, clauses.lowest, clauses.highest]
      rfl

end TruncationCountClauses

/-- The hypotheses actually used by the complete physical code reader.
Compared with `Section6InitialGainPhysicalCode.Input`, clause B in every layer
is replaced by the empty-line crossing property it was used for. -/
structure TruncationInput {L : ℕ} (ell : PositiveCumulantLayerIndex L)
    (decorated : InitialGainMolecule) (P : ℕ) : Prop where
  geometry : Proposition72LayeredCodeGeometry ell decorated.molecule
  emptyCross : ∀ (layer : AtomLayer decorated.molecule.data.layers.bounds)
    (line : decorated.molecule.data.incidence.Line),
    decorated.molecule.data.IsInducedEmptyLineAt layer line →
      line ∈ decorated.molecule.data.layers.linesCrossingAt layer
  occurring : ∀ layer : AtomLayer decorated.molecule.data.layers.bounds,
    (decorated.molecule.data.layers.linesOccurringAt layer).card ≤ P
  initialForest : decorated.molecule.data.BottomInitialLinkGraphIsForest
    decorated.molecule.wellFormed

/-- The truncation clauses supply the reader at any line cap bounding the
complete line count. -/
theorem TruncationCountClauses.input {L : ℕ} {ell : PositiveCumulantLayerIndex L}
    {parameters : MoleculeData.Definition320Parameters} {source : InitialGainMolecule}
    (clauses : TruncationCountClauses parameters source) (layerIndex : parameters.ell = ell.1)
    (P : ℕ) (lineBound : source.molecule.data.incidence.lineCount ≤ P) :
    TruncationInput ell source P where
  geometry := ⟨clauses.lowest, clauses.highest.trans layerIndex, clauses.lifespans⟩
  emptyCross := clauses.inducedEmpty_crosses
  occurring layer := by
    have count := Finset.card_le_univ (source.molecule.data.layers.linesOccurringAt layer)
    rw [Identity.card] at count
    exact count.trans lineBound
  initialForest := clauses.initialForest

namespace TruncationInput

variable {L : ℕ} {ell : PositiveCumulantLayerIndex L}
variable {decorated : InitialGainMolecule} {P : ℕ}
variable (source : TruncationInput ell decorated P)

/-- The original atom count in the same physical layer. -/
def atomProfile (k : PositiveCumulantLayerIndex ell.1) : ℕ :=
  (decorated.molecule.data.layers.atomsAt (source.geometry.physicalLayer k)).card

/-- The original nonnegative rank coordinate in the same physical layer. -/
def extraProfile (k : PositiveCumulantLayerIndex ell.1) : ℕ :=
  (decorated.molecule.layerRecollisionNumber (source.geometry.physicalLayer k)).toNat

/-- The original crossing count in the same physical layer. -/
def rootProfile (k : PositiveCumulantLayerIndex ell.1) : ℕ :=
  decorated.molecule.layerCrossingNumber (source.geometry.physicalLayer k)

include source in
/-- Every actual empty edge of a cut is charged to a crossing line. -/
theorem emptyCount_le (layer : AtomLayer decorated.molecule.data.layers.bounds) :
    Fintype.card (Proposition72EmptyEdge (decorated.molecule.layerCut layer)) ≤
      decorated.molecule.layerCrossingNumber layer := by
  let embedding : decorated.molecule.data.LayerEmptyEdge layer ↪
      decorated.molecule.data.ExactLayerCrossingLine layer :=
    ⟨fun line => ⟨line.1, source.emptyCross layer line.1 line.2⟩,
      fun first second same => Subtype.ext
        (congrArg (fun line : decorated.molecule.data.ExactLayerCrossingLine layer => line.1)
          same)⟩
  calc
    _ = Fintype.card (decorated.molecule.data.LayerEmptyEdge layer) :=
      (Fintype.card_congr (proposition72ActualCutEmptyEdgeEquiv decorated.molecule layer)).symm
    _ ≤ Fintype.card (decorated.molecule.data.ExactLayerCrossingLine layer) :=
      Fintype.card_le_of_injective _ embedding.injective
    _ = decorated.molecule.layerCrossingNumber layer := Fintype.card_coe _

/-- Every actual cut enters the existing bounded incidence-code carrier. -/
def finiteLayerFamily : Proposition72LayerCodeFamily (PositiveCumulantLayerIndex ell.1)
    source.atomProfile source.extraProfile source.rootProfile P :=
  fun k => proposition72BoundedLayerCodeOfPresentation
    (proposition72ActualCutPresentation decorated.molecule (source.geometry.physicalLayer k))
    _ _ _ P (proposition72ActualCutIncidenceCode_atoms decorated.molecule _)
    (proposition72ActualCutIncidenceCode_extra decorated.molecule _)
    (source.emptyCount_le (source.geometry.physicalLayer k))
    (by
      change Fintype.card (decorated.molecule.data.ExactLayerLine
        (source.geometry.physicalLayer k)) ≤ P
      simpa only [Fintype.card_coe] using source.occurring (source.geometry.physicalLayer k))

/-- The stored incidence code is the original actual cut code. -/
theorem finiteLayerFamily_readback (k : PositiveCumulantLayerIndex ell.1) :
    (source.finiteLayerFamily k).realized.1 =
      proposition72ActualCutIncidenceCode decorated.molecule (source.geometry.physicalLayer k) :=
  proposition72BoundedLayerCodeOfPresentation_readback _ _ _ _ _ _ _ _ _

/-- The original cut presentation in its selected complete canonical carrier. -/
def finitePresentation (k : PositiveCumulantLayerIndex ell.1) :
    Proposition72PresentationOfCode (source.finiteLayerFamily k).realized :=
  ⟨proposition72ActualCutPresentation decorated.molecule (source.geometry.physicalLayer k),
    (source.finiteLayerFamily_readback k).symm⟩

theorem presentation_roots_card (k : PositiveCumulantLayerIndex ell.1) :
    (source.finitePresentation k).roots.card = source.rootProfile k := by
  rw [Proposition72PresentationOfCode.roots_card]
  exact decorated.molecule.data.layerCutLayerData_rootLineNumber
    decorated.molecule.wellFormed (source.geometry.physicalLayer k) _

theorem presentation_first_links_card_le :
    (source.finitePresentation (proposition72FirstLayer ell)).links.card ≤
      decorated.molecule.initialLinkParticleNumber := by
  rw [Proposition72PresentationOfCode.links_card]
  change decorated.molecule.data.layerCutInitialLinkCount
    (source.geometry.physicalLayer (proposition72FirstLayer ell)) ≤ _
  rw [decorated.molecule.data.layerCutInitialLinkCount_of_one _ rfl]
  exact proposition72OriginalLinkCount_le_initialSupport decorated.molecule
    source.geometry.lowest source.initialForest

theorem presentation_terminal_rootSet {H : Finset ℕ}
    (rootSet : decorated.molecule.labels.rootLabelSet decorated.molecule.data.layers = H) :
    (source.finitePresentation (proposition72LastLayer ell)).1.molecule.labels.rootLabelSet
      (source.finitePresentation (proposition72LastLayer ell)).1.molecule.data.layers = H := by
  change (decorated.molecule.layerCut
      (source.geometry.physicalLayer (proposition72LastLayer ell))).labels.rootLabelSet
    (decorated.molecule.layerCut
      (source.geometry.physicalLayer (proposition72LastLayer ell))).data.layers = H
  rw [source.geometry.physicalLayer_terminal, decorated.molecule.layerCut_rootLabelSet,
    decorated.molecule.data.layers.linesCrossingAt_top_eq_rootLines]
  exact rootSet

/-- The unchanged full physical code with all actual roots, matching pairs,
initial edge pairs and terminal labels. -/
def fullCode {H : Finset ℕ}
    (rootSet : decorated.molecule.labels.rootLabelSet decorated.molecule.data.layers = H) :
    Proposition72FullCodeChoices
      (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
      source.atomProfile source.extraProfile source.rootProfile P
      (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
      (proposition72FirstLayer ell) (proposition72LastLayer ell)
      decorated.molecule.initialLinkParticleNumber H := by
  refine ⟨source.finiteLayerFamily, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨(source.finitePresentation k).roots,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, source.presentation_roots_card k⟩⟩
  · intro boundary
    exact ⟨proposition72MatchingGraph
      (proposition72ActualAdjacentLayerMatching decorated.molecule.data
        (source.geometry.physicalLayer (proposition72InterfaceLower ell boundary))
        (source.geometry.physicalLayer (proposition72InterfaceUpper ell boundary))
        (proposition72Interface_adjacent ell boundary))
      (source.finitePresentation (proposition72InterfaceLower ell boundary)).lines
      (source.finitePresentation (proposition72InterfaceUpper ell boundary)).lines,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, proposition72MatchingGraph_card _ _ _⟩⟩
  · exact ⟨(source.finitePresentation (proposition72FirstLayer ell)).links,
      source.presentation_first_links_card_le⟩
  · let presentation := source.finitePresentation (proposition72LastLayer ell)
    exact ⟨presentation.rootLabelGraph, Finset.mem_powersetCard.mpr
      ⟨presentation.rootLabelGraph_subset H (source.presentation_terminal_rootSet rootSet),
      presentation.rootLabelGraph_card.trans (presentation.roots_card.symm.trans
        (source.presentation_roots_card (proposition72LastLayer ell)))⟩⟩

/-- The fixed actual profiles retain every original atom exactly once. -/
theorem atomProfile_sum :
    (∑ k, source.atomProfile k) = decorated.molecule.data.incidence.atomCount := by
  calc
    _ = ∑ layer, (decorated.molecule.data.layers.atomsAt layer).card :=
      Fintype.sum_equiv source.geometry.physicalLayerEquiv _ _ (fun _ => rfl)
    _ = _ := decorated.molecule.data.atomCount_eq_sum_card_atomsAt.symm

end TruncationInput

/-- Repack an old complete code with new initial data; all other
coordinates are literally the old ones. -/
private def packOldInput {Index Interface : Type*} {m R s : Index → ℕ}
    {P oldS0 newS0 : ℕ} {lower upper : Interface → Index}
    {first last : Index} {H : Finset ℕ}
    (old : Proposition72FullCodeChoices Index Interface m R s P
      lower upper first last oldS0 H)
    (initial : InitialData (old.1 first).realized newS0) :
    FullCodeInput Index Interface m R s P lower upper first last newS0 H :=
  ⟨old.1, old.2.1, old.2.2.1, initial, old.2.2.2.2⟩

private theorem physicalRealization_of_links
    {scales : RealScaleSequence} {ell : PositiveCumulantLayerIndex scales.layers}
    {m R s : PositiveCumulantLayerIndex ell.1 → ℕ} {P : ℕ} {H : Finset ℕ}
    {oldS0 newS0 : ℕ}
    {old : Proposition72FullCodeChoices (PositiveCumulantLayerIndex ell.1)
      (Proposition72CodeInterface ell) m R s P
      (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
      (proposition72FirstLayer ell) (proposition72LastLayer ell) oldS0 H}
    {decorated : InitialGainMolecule}
    {geometry : Proposition72LayeredCodeGeometry ell decorated.molecule}
    (realization : TruncationFullCodeRealization old geometry)
    (initial : InitialData (old.1 (proposition72FirstLayer ell)).realized newS0)
    (sameLinks : initial.links = old.2.2.2.1.1) :
    TruncationFullCodeRealization
      (erasedCode (Section6InitialGainFiniteCode.fullCode (packOldInput old initial)))
      geometry where
  rootSet := realization.rootSet
  incidence := realization.incidence
  roots := realization.roots
  initialLinks := realization.initialLinks.trans
    (sameLinks.symm.trans (initialCode_links initial).symm)
  matchingGraphs := realization.matchingGraphs
  terminalLabels := realization.terminalLabels

namespace TruncationInput

variable {scales : RealScaleSequence} {ell : PositiveCumulantLayerIndex scales.layers}
variable {decorated : InitialGainMolecule} {P : ℕ}
variable (source : TruncationInput ell decorated P)
variable {H : Finset ℕ}
variable (rootSet : decorated.molecule.labels.rootLabelSet decorated.molecule.data.layers = H)

private theorem actualIncidence (k : PositiveCumulantLayerIndex ell.1) :
    proposition72ActualCutIncidenceCode decorated.molecule (source.geometry.physicalLayer k) =
      ((source.fullCode rootSet).1 k).realized.1 :=
  (source.finiteLayerFamily_readback k).symm

private theorem actualLines (k : PositiveCumulantLayerIndex ell.1) :
    (RealScaleTruncationFClauses.codeFiber source.geometry
      (fun j => ((source.fullCode rootSet).1 j).realized)
      (actualIncidence source rootSet) k).lines =
      (source.finitePresentation k).lines := rfl

private theorem actualMatching (boundary : Proposition72CodeInterface ell) :
    RealScaleTruncationFClauses.codeMatchingGraph source.geometry
      (fun j => ((source.fullCode rootSet).1 j).realized)
      (actualIncidence source rootSet)
      (proposition72InterfaceLower ell boundary) (proposition72InterfaceUpper ell boundary)
      (proposition72Interface_adjacent ell boundary) =
      ((source.fullCode rootSet).2.2.1 boundary).1 := by
  unfold RealScaleTruncationFClauses.codeMatchingGraph
  rw [actualLines source rootSet, actualLines source rootSet]
  rfl

/-- The actual reader supplies the existing original-molecule recovery
interface, without any top clause B. -/
theorem fullCode_realization :
    TruncationFullCodeRealization (scales := scales)
      (m := source.atomProfile) (R := source.extraProfile) (s := source.rootProfile)
      (P := P) (s0 := decorated.molecule.initialLinkParticleNumber) (H := H)
      (source.fullCode rootSet) source.geometry where
  rootSet := rootSet
  incidence := actualIncidence source rootSet
  roots _ := rfl
  initialLinks := rfl
  matchingGraphs := actualMatching source rootSet
  terminalLabels := rfl

private theorem actualFirstForest :
    (source.finitePresentation (proposition72FirstLayer ell)).1.molecule.data.BottomInitialLinkGraphIsForest
      (source.finitePresentation (proposition72FirstLayer ell)).1.molecule.wellFormed := by
  change (decorated.molecule.layerCut
    (source.geometry.physicalLayer (proposition72FirstLayer ell))).data.BottomInitialLinkGraphIsForest
      (decorated.molecule.layerCut
        (source.geometry.physicalLayer (proposition72FirstLayer ell))).wellFormed
  rw [source.geometry.physicalLayer_first]
  exact (decorated.molecule.data.layerCutBottomInitialLinkGraphIsForest_iff
    decorated.molecule.wellFormed).mp source.initialForest

/-- Both actual initial decorations, with the corrected `H₀` budget. -/
def actualInitialData :
    InitialData ((source.fullCode rootSet).1 (proposition72FirstLayer ell)).realized
      decorated.initialSupportParticleNumber where
  links := (source.fullCode rootSet).2.2.2.1.1
  gain := gainCoordinates decorated source.geometry (source.fullCode_realization rootSet)
  noDiag := by
    change ∀ pair ∈ (source.finitePresentation (proposition72FirstLayer ell)).links,
      ¬ pair.IsDiag
    exact presentationLinks_not_isDiag
      (source.finitePresentation (proposition72FirstLayer ell)) rfl
      (actualFirstForest source)
  size := by
    rw [gainCoordinates_card, decorated.initialSupportParticleNumber_eq]
    exact Nat.add_le_add_right (source.fullCode rootSet).2.2.2.1.2 _

/-- The actual physical reader with both initial sets in the existing
finite code input. -/
def actualCodeInput : FullCodeInput
    (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
    source.atomProfile source.extraProfile source.rootProfile P
    (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
    (proposition72FirstLayer ell) (proposition72LastLayer ell)
    decorated.initialSupportParticleNumber H :=
  packOldInput (source.fullCode rootSet) (actualInitialData source rootSet)

/-- The packed complete code of the actual source. -/
def actualPackedCode : Proposition72FullCodeChoices
    (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
    source.atomProfile source.extraProfile source.rootProfile P
    (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
    (proposition72FirstLayer ell) (proposition72LastLayer ell)
    decorated.initialSupportParticleNumber H :=
  Section6InitialGainFiniteCode.fullCode (actualCodeInput source rootSet)

private theorem actualPhysicalRealization :
    TruncationFullCodeRealization (erasedCode (actualPackedCode source rootSet))
      source.geometry :=
  physicalRealization_of_links (source.fullCode_realization rootSet)
    (actualInitialData source rootSet) rfl

/-- Both packed readbacks are produced from the actual source. -/
theorem actualPackedRealization :
    PackedRealization (actualPackedCode source rootSet) source.geometry where
  physical := actualPhysicalRealization source rootSet
  gains := by
    change _ = decodeGain (initialCode (actualInitialData source rootSet)).1
    exact (initialCode_gain (actualInitialData source rootSet)).symm

end TruncationInput

end
end Boltzmann.Estimates.Section15QuantitativeCount
