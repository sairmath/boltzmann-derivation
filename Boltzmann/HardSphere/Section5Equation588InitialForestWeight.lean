module

public import Boltzmann.HardSphere.Equation588CandidateMoleculeData
public import Boltzmann.HardSphere.Equation588InitialForestSummandBridge
public import Boltzmann.Molecule.InitialLinkFactor

/-!
# The genuine initial-link factor under the merge in (5.88)

Source: literal initial forest in (5.87), printed page 57, (5.91), page 58,
and the initial-link factor (3.9), pages 25--26, arXiv:2408.07818v3.
The actual candidate link carrier is reindexed to the first piece and then
to the independently selected literal forest. Distances are proved from
the actual unordered endpoint maps. The SAME per-link boundary convention
is transported; arbitrary admissible boundary witnesses are not equated.
This proves a genuine input factor, not flow composition or weighted (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5Equation588
open Boltzmann.Molecule
open scoped BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)

/-- Restrict a native configuration to the first piece through its actual
raw-line inclusion and arbitrary normalized charts. -/
def firstPieceConfiguration {d : ℕ}
    (firstLabels : NormalizedLineLabeling
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence)
    (nativeLabels : NormalizedLineLabeling (equation588CandidateRawIncidence sequence))
    (z : Boltzmann.Configuration d (equation588CandidateRawIncidence sequence).lineCount) :
    Boltzmann.Configuration d
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.lineCount :=
  fun label => z (nativeLabels (equation588FirstPieceLineToCandidateRaw sequence
    (firstLabels.symm label)))

@[simp] theorem firstPieceConfiguration_apply {d : ℕ}
    (firstLabels : NormalizedLineLabeling
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence)
    (nativeLabels : NormalizedLineLabeling (equation588CandidateRawIncidence sequence))
    (z : Boltzmann.Configuration d (equation588CandidateRawIncidence sequence).lineCount)
    (line : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Line) :
    firstPieceConfiguration sequence firstLabels nativeLabels z (firstLabels line) =
      z (nativeLabels (equation588FirstPieceLineToCandidateRaw sequence line)) := by
  simp only [firstPieceConfiguration, Equiv.symm_apply_apply]

/-- Genuine unordered initial-link distances survive the native merge. -/
theorem candidateInitialLinkDistance_eq {d : ℕ}
    (firstLabels : NormalizedLineLabeling
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence)
    (nativeLabels : NormalizedLineLabeling (equation588CandidateRawIncidence sequence))
    (z : Boltzmann.Configuration d (equation588CandidateRawIncidence sequence).lineCount)
    (link : (equation588CandidateRawIncidence sequence).Link) :
    initialLinkDistance (equation588CandidateMoleculeData_wellFormed sequence)
        nativeLabels z link =
      initialLinkDistance (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed
        firstLabels (firstPieceConfiguration sequence firstLabels nativeLabels z)
        (equation588CandidateRawLinkEquivFirstPieceLink sequence link) := by
  let first := (sequence.pieces (equation588FirstPositiveLayer ell)).1
  let firstLink := equation588CandidateRawLinkEquivFirstPieceLink sequence link
  obtain ⟨⟨left, right⟩, endpoints⟩ := Sym2.mk_surjective (first.data.links.linkEnds firstLink)
  have sourceEnds : first.data.links.linkEnds firstLink = Sym2.mk left right := endpoints.symm
  have candidateEnds : (equation588CandidateMoleculeData sequence).links.linkEnds link =
      Sym2.mk (equation588FirstPieceBottomEndToCandidateRaw sequence left)
        (equation588FirstPieceBottomEndToCandidateRaw sequence right) := by
    change Sym2.map _ (first.data.links.linkEnds firstLink) = _
    rw [sourceEnds]
    rfl
  rw [initialLinkDistance_eq_of_linkEnds_eq_mk
      (equation588CandidateMoleculeData_wellFormed sequence) nativeLabels z link
      _ _ candidateEnds,
    initialLinkDistance_eq_of_linkEnds_eq_mk first.wellFormed firstLabels
      (firstPieceConfiguration sequence firstLabels nativeLabels z) firstLink
      left right sourceEnds]
  change dist
    (Boltzmann.position (z (nativeLabels ((equation588CandidateRawIncidence sequence).lineOfEdge
      (equation588FirstPieceBottomEndToCandidateRaw sequence left).1))))
    (Boltzmann.position (z (nativeLabels ((equation588CandidateRawIncidence sequence).lineOfEdge
      (equation588FirstPieceBottomEndToCandidateRaw sequence right).1)))) =
    dist
      (Boltzmann.position (firstPieceConfiguration sequence firstLabels nativeLabels z
        (firstLabels (first.data.incidence.lineOfEdge left.1))))
      (Boltzmann.position (firstPieceConfiguration sequence firstLabels nativeLabels z
        (firstLabels (first.data.incidence.lineOfEdge right.1))))
  simp only [equation588FirstPieceBottomEndToCandidateRaw_lineOfEdge,
    firstPieceConfiguration_apply]
  rfl

/-- The complete native initial-link product is the literal first-piece
product, including epsilon, far factor and the selected boundary values. -/
theorem candidateInitialLinkFactor_eq {d : ℕ}
    (firstLabels : NormalizedLineLabeling
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence)
    (nativeLabels : NormalizedLineLabeling (equation588CandidateRawIncidence sequence))
    (boundary : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link →
      InitialLinkBoundaryConvention)
    (epsilon : ℝ)
    (z : Boltzmann.Configuration d (equation588CandidateRawIncidence sequence).lineCount) :
    initialLinkFactor (equation588CandidateMoleculeData_wellFormed sequence) nativeLabels
        (fun link => boundary (equation588CandidateRawLinkEquivFirstPieceLink sequence link))
        epsilon z =
      initialLinkFactor (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed
        firstLabels boundary epsilon (firstPieceConfiguration sequence firstLabels nativeLabels z) := by
  unfold initialLinkFactor
  apply Finset.prod_equiv (equation588CandidateRawLinkEquivFirstPieceLink sequence)
  · intro link
    exact iff_of_true ((equation588CandidateMoleculeData sequence).incidence.mem_linkFinset link)
      ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.mem_linkFinset
        (equation588CandidateRawLinkEquivFirstPieceLink sequence link))
  · intro link _
    unfold initialLinkSingleFactor
    rw [candidateInitialLinkDistance_eq]

/-- Physical separation on a literal unordered pair in the forest L. -/
def literalInitialForestDistance {d : ℕ} {H0 : Finset ℕ}
    (z : Equation571InitialVertex H0 → Boltzmann.PhasePoint d)
    (pair : Sym2 (Equation571InitialVertex H0)) : ℝ :=
  Sym2.lift ⟨fun left right => dist (Boltzmann.position (z left))
    (Boltzmann.position (z right)), fun _ _ => dist_comm _ _⟩ pair

/-- Actual forest realization identifies physical separations, not just
the cardinality of the initial-link carrier. -/
theorem initialLinkDistance_eq_literalInitialForestDistance
    {d : ℕ} {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (M : LabeledMolecule) (realizes : forest.Realizes M)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling M.data.incidence)
    (z : Boltzmann.Configuration d M.data.incidence.lineCount)
    (edge : forest.Edge) :
    initialLinkDistance M.wellFormed labels z (forest.linkEquivOfRealizes M realizes edge) =
      literalInitialForestDistance
        (fun vertex => z (labels (forest.vertexEmbeddingOfRealizes M realizes lowest vertex).1))
        edge.1 := by
  unfold initialLinkDistance
  rw [forest.linkLines_map_of_realizes M realizes lowest]
  obtain ⟨⟨left, right⟩, pair⟩ := Sym2.mk_surjective edge.1
  rw [← pair]
  rfl

/-- Exact product over the independently selected actual pairs of L, with
the SAME source boundary branch transported along the realized link map. -/
theorem initialLinkFactor_eq_literalInitialForestProduct
    {d : ℕ} {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (M : LabeledMolecule) (realizes : forest.Realizes M)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling M.data.incidence)
    (boundary : M.data.incidence.Link → InitialLinkBoundaryConvention)
    (epsilon : ℝ) (z : Boltzmann.Configuration d M.data.incidence.lineCount) :
    initialLinkFactor M.wellFormed labels boundary epsilon z =
      ∏ edge : forest.Edge,
        initialLinkDistanceFactor (boundary (forest.linkEquivOfRealizes M realizes edge))
          d epsilon (literalInitialForestDistance
            (fun vertex => z (labels
              (forest.vertexEmbeddingOfRealizes M realizes lowest vertex).1)) edge.1) := by
  classical
  have allLinks : M.data.incidence.linkFinset = Finset.univ := by
    ext link
    simp only [RawIncidence.mem_linkFinset, Finset.mem_univ]
  rw [initialLinkFactor, allLinks, ← (forest.linkEquivOfRealizes M realizes).prod_comp]
  apply Finset.prod_congr rfl
  intro edge _
  unfold initialLinkSingleFactor
  rw [initialLinkDistance_eq_literalInitialForestDistance forest M realizes lowest]

/-- The actual merged factor equals the original literal-L product at
the global configuration pulled back through the genuine first-piece map. -/
theorem candidateInitialLinkFactor_eq_literalInitialForestProduct {d : ℕ}
    (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
    (realizes : forest.Realizes (sequence.pieces (equation588FirstPositiveLayer ell)).1)
    (firstLabels : NormalizedLineLabeling
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence)
    (nativeLabels : NormalizedLineLabeling (equation588CandidateRawIncidence sequence))
    (boundary : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link →
      InitialLinkBoundaryConvention)
    (epsilon : ℝ)
    (z : Boltzmann.Configuration d (equation588CandidateRawIncidence sequence).lineCount) :
    initialLinkFactor (equation588CandidateMoleculeData_wellFormed sequence) nativeLabels
        (fun link => boundary (equation588CandidateRawLinkEquivFirstPieceLink sequence link))
        epsilon z =
      ∏ edge : forest.Edge,
        initialLinkDistanceFactor (boundary (forest.linkEquivOfRealizes
          (sequence.pieces (equation588FirstPositiveLayer ell)).1 realizes edge)) d epsilon
            (literalInitialForestDistance (fun vertex => z (nativeLabels
              (equation588FirstPieceLineToCandidateRaw sequence
                (forest.vertexEmbeddingOfRealizes
                  (sequence.pieces (equation588FirstPositiveLayer ell)).1 realizes
                  (equation588Piece_singleLayerAt sequence
                    (equation588FirstPositiveLayer ell)).1 vertex).1))) edge.1) := by
  rw [candidateInitialLinkFactor_eq sequence firstLabels nativeLabels boundary epsilon z,
    initialLinkFactor_eq_literalInitialForestProduct forest
      (sequence.pieces (equation588FirstPositiveLayer ell)).1 realizes
      (equation588Piece_singleLayerAt sequence (equation588FirstPositiveLayer ell)).1]
  simp only [firstPieceConfiguration_apply]

end
end Boltzmann.HardSphere.Section5Equation588
