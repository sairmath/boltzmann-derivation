module

public import Boltzmann.HardSphere.AlexanderPrescribedEdgeCoverage
public import Boltzmann.HardSphere.AlexanderPrescribedEdgePieceInjective

/-!
# Genuine equivalence with the exact incoming physical piece carrier

The incoming carrier consists of EXISTING global maximal physical pieces
whose actual time set meets `[0,T]`, not only its closure. It keeps the
incoming terminal phase and the time-zero singleton, but excludes a
closure-only outgoing germ at a terminal collision. This distinction from
the original closed-horizon reduction carrier is explicit in the type.

The named-edge map is injective by physical collision and port uniqueness;
literal time-slot coverage proves surjectivity by shared-time maximality.
Neither direction follows from a cardinality comparison. No source-rule
identification or closed-terminal TopologicalReduction is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped NNReal

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Set

/-- Global maximal physical pieces retaining an actual incoming observation
in `[0,T]`; closure-only terminal outgoing germs are not members. -/
abbrev AlexanderIncomingMaximalPiece {d N : ℕ} (γ : RawTrajectory d N) (T : ℝ≥0) :=
  {piece : MaximalTrajectoryLinearPiece γ T // (piece.1.times ∩ Icc 0 T).Nonempty}

namespace AlexanderPrescribedPrefix

variable {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
  {d : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d data.incidence.lineCount ε}
  {Z : Boltzmann.Configuration d data.incidence.lineCount}
  (certificate : ModifiedDynamicsCertificate ε Pro Z)
  {T : ℝ≥0} {word : List (AlexanderBackwardPair data.incidence.lineCount)}
  {completed : AtomSubmolecule data}
  (actual : ActualBackwardCollisionWord ε certificate.trajectory T word)
  (parsed : AlexanderPrescribedWordParse data labels word completed) (source : data.WellFormed)

local notation "M" => incidence data completed
local notation "clock" => eventTime actual parsed source.parentAcyclic
local notation "pieces" => edgePiece certificate actual parsed source

/-- The SAME named-edge physical map is bijective onto the explicit
incoming carrier, with genuine existence and injectivity proved beforehand. -/
def incomingEdgePieceEquiv : (M).Edge ≃ AlexanderIncomingMaximalPiece certificate.trajectory T :=
  Equiv.ofBijective
    (fun edge => ⟨pieces edge, edgePiece_meets_window certificate actual parsed source edge⟩)
    ⟨fun _ _ equal => edgePiece_injective certificate actual parsed source (congrArg Subtype.val equal),
      fun piece => by
        obtain ⟨edge, equal⟩ := exists_edgePiece_eq_of_meets_window
          certificate actual parsed source piece.1 piece.2
        exact ⟨edge, Subtype.ext equal⟩⟩

/-- The equivalence does not replace or re-enumerate the previously
constructed physical map; it only records the proved incoming carrier law. -/
theorem incomingEdgePieceEquiv_val (edge : (M).Edge) :
    (incomingEdgePieceEquiv certificate actual parsed source edge).1 = pieces edge := rfl

/-- The genuine incoming equivalence preserves the actual labeled particle,
every atom-side approach, and the empty-edge initial anchor. -/
theorem incomingEdgePieceEquiv_realizes (edge : (M).Edge) :
    AlexanderEdgeFlight M labels clock edge
      (incomingEdgePieceEquiv certificate actual parsed source edge).1 :=
  edgePiece_realizes certificate actual parsed source edge

end AlexanderPrescribedPrefix
end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.AlexanderPrescribedPrefix

/-- The actual concrete prescribed dynamics supplies the incoming physical
edge equivalence at every observation, without an assumed word, parse,
finite collision carrier, interval coverage or realization certificate. -/
theorem ModifiedDynamicsCertificate.parsedPrescribed_exists_incomingEdgeEquiv
    {d : ℕ} {ε : ℝ} {data : MoleculeData}
    {labels : NormalizedLineLabeling data.incidence}
    {Z : Boltzmann.Configuration d data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (alexanderPrescribedHistoryGoverningProperty data labels) Z)
    (source : data.WellFormed) (T : ℝ≥0) :
    ∃ (word : List (AlexanderBackwardPair data.incidence.lineCount)) (completed : AtomSubmolecule data)
        (actual : ActualBackwardCollisionWord ε certificate.trajectory T word)
        (parsed : AlexanderPrescribedWordParse data labels word completed)
        (equiv : (incidence data completed).Edge ≃ AlexanderIncomingMaximalPiece certificate.trajectory T),
      ∀ edge, AlexanderEdgeFlight (incidence data completed) labels
        (eventTime actual parsed source.parentAcyclic) edge (equiv edge).1 := by
  obtain ⟨word, completed, actual, parsed⟩ := certificate.parsedPrescribed_exists_actualPrefix T
  exact ⟨word, completed, actual, parsed, incomingEdgePieceEquiv certificate actual parsed source,
    incomingEdgePieceEquiv_realizes certificate actual parsed source⟩

end Boltzmann.HardSphere
