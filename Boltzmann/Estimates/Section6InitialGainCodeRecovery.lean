module

public import Boltzmann.Estimates.Proposition72TruncationCodeRealization
public import Boltzmann.Molecule.InitialGainDecoration

/-!
# Exact initial-gain coordinates on the existing complete molecule code

The original complete code retains its linked initial support parameter.
An additional exact-cardinality subset of its first line carrier records
the actual gain ends. The existing original-molecule decoder transports
these coordinates, so equality also recovers the gain decoration.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6InitialGainCodeRecovery

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Molecule.Section10
noncomputable section

variable {scales : RealScaleSequence}
variable {ell : PositiveCumulantLayerIndex scales.layers}
variable {m R s : PositiveCumulantLayerIndex ell.1 → ℕ} {P s0 : ℕ} {H : Finset ℕ}
variable {code : Proposition72FullCodeChoices (PositiveCumulantLayerIndex ell.1)
  (Proposition72CodeInterface ell) m R s P
  (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
  (proposition72FirstLayer ell) (proposition72LastLayer ell) s0 H}

section Coordinates
variable (decorated : InitialGainMolecule)
variable (geometry : Proposition72LayeredCodeGeometry ell decorated.molecule)
variable (realization : TruncationFullCodeRealization code geometry)

private def gainOccurrence (selected : {edge // edge ∈ decorated.gain.ends}) :
    decorated.molecule.data.ExactLayerLine
      (geometry.physicalLayer (proposition72FirstLayer ell)) := by
  refine ⟨decorated.molecule.data.incidence.lineOfEdge selected.1.1, ?_⟩
  apply (decorated.molecule.data.layers.mem_linesOccurringAt _ _).mpr
  have start : decorated.molecule.data.layers.startLayer
      (decorated.molecule.data.incidence.lineOfEdge selected.1.1) =
      geometry.physicalLayer (proposition72FirstLayer ell) := by
    apply Subtype.ext
    exact decorated.gain.startsAtOne selected.1 selected.2
  refine ⟨le_of_eq (congrArg Subtype.val start), ?_⟩
  rw [← start]
  exact geometry.lifespans _

private def gainCoordinate (selected : {edge // edge ∈ decorated.gain.ends}) :
    (code.1 (proposition72FirstLayer ell)).realized.Line :=
  ((RealScaleTruncationFClauses.codeFiber geometry)
    (fun k => (code.1 k).realized) realization.incidence
    (proposition72FirstLayer ell)).lines
      (decorated.molecule.data.layerCutLineEquivIdentity
        (geometry.physicalLayer (proposition72FirstLayer ell))
        (gainOccurrence decorated geometry selected))

private theorem gainCoordinate_decode (selected : {edge // edge ∈ decorated.gain.ends}) :
    ((RealScaleTruncationFClauses.codeOccurrenceDecode geometry)
      (fun k => (code.1 k).realized) realization.incidence
      ⟨proposition72FirstLayer ell, gainCoordinate decorated geometry realization selected⟩).2.1 =
      decorated.molecule.data.incidence.lineOfEdge selected.1.1 := by
  change ((decorated.molecule.data.layerCutLineEquivIdentity
      (geometry.physicalLayer (proposition72FirstLayer ell))).symm
    (((RealScaleTruncationFClauses.codeFiber geometry)
      (fun k => (code.1 k).realized) realization.incidence
      (proposition72FirstLayer ell)).lines.symm
        (((RealScaleTruncationFClauses.codeFiber geometry)
          (fun k => (code.1 k).realized) realization.incidence
          (proposition72FirstLayer ell)).lines
          (decorated.molecule.data.layerCutLineEquivIdentity
            (geometry.physicalLayer (proposition72FirstLayer ell))
            (gainOccurrence decorated geometry selected))))).1 = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

private theorem gainCoordinate_injective :
    Function.Injective (gainCoordinate decorated geometry realization) := by
  intro first second same
  apply Subtype.ext
  apply decorated.molecule.wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm.injective
  change decorated.molecule.data.incidence.lineOfEdge first.1.1 =
    decorated.molecule.data.incidence.lineOfEdge second.1.1
  have decoded := congrArg (fun coordinate =>
    ((RealScaleTruncationFClauses.codeOccurrenceDecode geometry)
      (fun k => (code.1 k).realized) realization.incidence
      ⟨proposition72FirstLayer ell, coordinate⟩).2.1) same
  exact (gainCoordinate_decode decorated geometry realization first).symm.trans
    (decoded.trans (gainCoordinate_decode decorated geometry realization second))

/-- The selected physical gain ends in the canonical first-layer code. -/
def gainCoordinates : Finset (code.1 (proposition72FirstLayer ell)).realized.Line :=
  Finset.univ.map ⟨gainCoordinate decorated geometry realization,
    gainCoordinate_injective decorated geometry realization⟩

/-- Every selected gain has one distinct canonical position, including
the empty gain set. -/
theorem gainCoordinates_card :
    (gainCoordinates decorated geometry realization).card = decorated.gain.ends.card := by
  rw [gainCoordinates, Finset.card_map, Finset.card_univ, Fintype.card_coe]

end Coordinates

section Recovery
variable {source target : InitialGainMolecule}
variable {sourceGeometry : Proposition72LayeredCodeGeometry ell source.molecule}
variable {targetGeometry : Proposition72LayeredCodeGeometry ell target.molecule}
variable (left : TruncationFullCodeRealization code sourceGeometry)
variable (right : TruncationFullCodeRealization code targetGeometry)

private theorem matchingGraphs_eq
    (previous current : PositiveCumulantLayerIndex ell.1)
    (adjacent : previous.1 + 1 = current.1) :
    (RealScaleTruncationFClauses.codeMatchingGraph sourceGeometry)
      (fun k => (code.1 k).realized) left.incidence previous current adjacent =
    (RealScaleTruncationFClauses.codeMatchingGraph targetGeometry)
      (fun k => (code.1 k).realized) right.incidence previous current adjacent := by
  obtain ⟨boundary, rfl, rfl⟩ := proposition72Interface_covers ell previous current adjacent
  exact (left.matchingGraphs boundary).trans (right.matchingGraphs boundary).symm

private theorem originalLabeledIso_decode
    (coordinate : Σ k, (code.1 k).realized.Line) :
    (left.originalLabeledIso right).dataIso.incidenceIso.lineEquiv
      (((RealScaleTruncationFClauses.codeOccurrenceDecode sourceGeometry)
        (fun k => (code.1 k).realized) left.incidence coordinate).2.1) =
      ((RealScaleTruncationFClauses.codeOccurrenceDecode targetGeometry)
        (fun k => (code.1 k).realized) right.incidence coordinate).2.1 := by
  change (RealScaleTruncationFClauses.codeLineEquiv sourceGeometry)
    (fun k => (code.1 k).realized) left.incidence targetGeometry right.incidence
      (matchingGraphs_eq left right) _ = _
  exact (RealScaleTruncationFClauses.codeLineEquiv_decode sourceGeometry)
    (fun k => (code.1 k).realized) left.incidence targetGeometry right.incidence
      (matchingGraphs_eq left right) coordinate

private theorem bottomEnd_eq_of_gainCoordinate_eq
    (first : {edge // edge ∈ source.gain.ends})
    (second : {edge // edge ∈ target.gain.ends})
    (same : gainCoordinate source sourceGeometry left first =
      gainCoordinate target targetGeometry right second) :
    (left.originalLabeledIso right).dataIso.incidenceIso.bottomEndEquiv first.1 =
      second.1 := by
  apply target.molecule.wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm.injective
  change target.molecule.data.incidence.lineOfEdge
    ((left.originalLabeledIso right).dataIso.incidenceIso.bottomEndEquiv first.1).1 =
      target.molecule.data.incidence.lineOfEdge second.1.1
  rw [RawIncidenceIso.coe_bottomEndEquiv,
    (left.originalLabeledIso right).dataIso.incidenceIso.lineOfEdge_map]
  have mapped := originalLabeledIso_decode left right
    ⟨proposition72FirstLayer ell, gainCoordinate source sourceGeometry left first⟩
  rw [gainCoordinate_decode] at mapped
  rw [same, gainCoordinate_decode] at mapped
  exact mapped

/-- Equal complete readbacks and equal actual gain positions recover the
same original labeled isomorphism with exact gain-end transport. -/
def initialGainIso
    (sameGains : gainCoordinates source sourceGeometry left =
      gainCoordinates target targetGeometry right) : InitialGainMoleculeIso source target where
  moleculeIso := left.originalLabeledIso right
  gain_map := by
    ext edge
    constructor
    · intro member
      obtain ⟨original, originalMember, rfl⟩ := Finset.mem_map.mp member
      have coordinateMember : gainCoordinate source sourceGeometry left
          ⟨original, originalMember⟩ ∈ gainCoordinates target targetGeometry right := by
        rw [← sameGains]
        exact Finset.mem_map.mpr ⟨⟨original, originalMember⟩, Finset.mem_univ _, rfl⟩
      obtain ⟨selected, _, coordinateEqual⟩ := Finset.mem_map.mp coordinateMember
      have endEqual := bottomEnd_eq_of_gainCoordinate_eq left right
        ⟨original, originalMember⟩ selected coordinateEqual.symm
      exact endEqual.symm ▸ selected.2
    · intro member
      have coordinateMember : gainCoordinate target targetGeometry right
          ⟨edge, member⟩ ∈ gainCoordinates source sourceGeometry left := by
        rw [sameGains]
        exact Finset.mem_map.mpr ⟨⟨edge, member⟩, Finset.mem_univ _, rfl⟩
      obtain ⟨selected, _, coordinateEqual⟩ := Finset.mem_map.mp coordinateMember
      exact Finset.mem_map.mpr ⟨selected.1, selected.2,
        bottomEnd_eq_of_gainCoordinate_eq left right selected ⟨edge, member⟩ coordinateEqual⟩

end Recovery
end
end Boltzmann.Estimates.Section6InitialGainCodeRecovery
