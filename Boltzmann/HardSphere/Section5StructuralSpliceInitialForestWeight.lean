module

public import Boltzmann.HardSphere.Section5Equation588InitialForestWeight

/-!
# The literal initial-forest weight of the actual structural splice

Locked source: (3.9), (5.87)--(5.91), and the error modification following
(5.95), printed pages 25--26 and 57--59 of arXiv:2408.07818v3.

The actual structural splice's link carrier and both unordered endpoint
maps identify its initial-link factor with the original literal forest
product. The proof retains the same boundary convention, epsilon, physical
distances and near/far factors. It applies to the actual exceptional source
sequence without regularity or root descent for its terminal piece.

Only the generic literal-forest factor theorem is reused from the regular
weight module. The native splice maps below are the existing structural
engine's maps; no given target isomorphism or weight identity is assumed.
This is an input-factor identity, not flow composition or a sum estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SpliceWeight
open Boltzmann.Molecule
open Boltzmann.HardSphere.Section5Equation588
open scoped BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Section15StructuralSequence parameters ell H)

/-- Restrict a native configuration to the first piece through its actual
raw-line inclusion and arbitrary normalized charts. -/
private def firstPieceConfiguration {d : ℕ}
    (firstLabels : NormalizedLineLabeling
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence)
    (nativeLabels : NormalizedLineLabeling (equation588CandidateRawIncidence sequence))
    (z : Boltzmann.Configuration d (equation588CandidateRawIncidence sequence).lineCount) :
    Boltzmann.Configuration d
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.lineCount :=
  fun label => z (nativeLabels (equation588FirstPieceLineToCandidateRaw sequence
    (firstLabels.symm label)))

@[simp] private theorem firstPieceConfiguration_apply {d : ℕ}
    (firstLabels : NormalizedLineLabeling
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence)
    (nativeLabels : NormalizedLineLabeling (equation588CandidateRawIncidence sequence))
    (z : Boltzmann.Configuration d (equation588CandidateRawIncidence sequence).lineCount)
    (line : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Line) :
    firstPieceConfiguration sequence firstLabels nativeLabels z (firstLabels line) =
      z (nativeLabels (equation588FirstPieceLineToCandidateRaw sequence line)) := by
  simp only [firstPieceConfiguration, Equiv.symm_apply_apply]

/-- Genuine unordered initial-link distances survive the native merge. -/
private theorem candidateInitialLinkDistance_eq {d : ℕ}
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
private theorem candidateInitialLinkFactor_eq {d : ℕ}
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

/-- The actual merged factor equals the original literal-L product at
the global configuration pulled back through the genuine first-piece map. -/
theorem structuralSplice_initialLinkFactor_eq_literalForestProduct {d : ℕ}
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
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SpliceWeight

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SpliceWeight
open Boltzmann.Molecule
noncomputable section
variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The existing structural link-factor reader, before choosing any literal
forest carrier. Corrected initial forests use their nonisolated link support. -/
theorem structuralSplice_initialLinkFactor_eq_firstPieceFactor
    (sequence : Section15StructuralSequence parameters ell H) {d : ℕ}
    (firstLabels : NormalizedLineLabeling
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence)
    (nativeLabels : NormalizedLineLabeling (equation588CandidateRawIncidence sequence))
    (boundary : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link →
      InitialLinkBoundaryConvention)
    (epsilon : ℝ)
    (z : Boltzmann.Configuration d (equation588CandidateRawIncidence sequence).lineCount) :
    initialLinkFactor (equation588CandidateMoleculeData_wellFormed sequence) nativeLabels
        (fun link => boundary (equation588CandidateRawLinkEquivFirstPieceLink sequence link)) epsilon z =
      initialLinkFactor (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed firstLabels
        boundary epsilon (fun label => z (nativeLabels
          (equation588FirstPieceLineToCandidateRaw sequence (firstLabels.symm label)))) :=
  candidateInitialLinkFactor_eq sequence firstLabels nativeLabels boundary epsilon z
end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SpliceWeight
