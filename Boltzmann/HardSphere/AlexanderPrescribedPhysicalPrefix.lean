module

public import Boltzmann.HardSphere.AlexanderPrescribedHistoryPrefix
public import Boltzmann.HardSphere.AlexanderPrescribedPrefixMaximalFlights

/-!
# Constructed physical flight walks at every prescribed-history observation

For the concrete oracle-free history rule, the actual physical certificate
supplies its finite incoming word and complete source parse at any time.
Every original particle then has either its actual vacant initial flight
or an exhaustive literal target walk with the actual unique global maximal
flight on each consecutive gap, initial interval and final interval.

No word, completed atom subset, target path, physical event schedule or
maximal-flight correspondence is assumed by this capstone. The original
certificate retains dimension at least two, positive diameter, genuine
collision iff governing law and pointwise free motion. The source molecule
well-formedness remains explicit. This does NOT yet identify each original
edge/ov-segment with these pieces or exhaust the closure-only terminal
germs, and it does not equate the concrete rule with the printed layered
reduction oracle.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.AlexanderPrescribedPrefix Set
open scoped NNReal

/-- Every observation of the actual concrete prescribed dynamics has
fully constructed all-particle walks and their unique maximal physical
gap flights, including incoming endpoints and zero-duration initial cases. -/
theorem ModifiedDynamicsCertificate.parsedPrescribed_exists_maximalFlightWalks
    {d : ℕ} {ε : ℝ} {data : MoleculeData}
    {labels : NormalizedLineLabeling data.incidence}
    {Z : Boltzmann.Configuration d data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (alexanderPrescribedHistoryGoverningProperty data labels) Z)
    (source : data.WellFormed) (T : ℝ≥0) :
    ∃ (word : List (AlexanderBackwardPair data.incidence.lineCount)) (completed : AtomSubmolecule data)
        (actual : ActualBackwardCollisionWord ε certificate.trajectory T word)
        (parsed : AlexanderPrescribedWordParse data labels word completed),
      let time := eventTime actual parsed source.parentAcyclic
      ∀ line : data.incidence.Line,
        ((∀ t < T, ¬ ParticleCollisionAt ε certificate.trajectory (labels line) t) ∧
          ∃! piece : MaximalTrajectoryLinearPiece certificate.trajectory T,
            piece.1.particle = labels line ∧ Icc 0 T ⊆ piece.1.times ∧
              piece.1.ApproachesTimeFromSide .bottom T) ∨
        ∃ (lower upper : (incidence data completed).Edge) (start : (incidence data completed).Atom)
            (walk : (incidence data completed).LineTraversal lower start upper),
          walk.edges.Nodup ∧ walk.atoms.Nodup ∧
          walk.edges.toFinset = (incidence data completed).edgesOfLine line ∧
          (∀ atom, atom ∈ walk.atoms ↔ (incidence data completed).AtomOnLine atom line) ∧
          walk.atoms.Pairwise (fun first second => time first < time second) ∧
          (∀ (before after : List (incidence data completed).Atom)
              (first second : (incidence data completed).Atom),
            walk.atoms = before ++ first :: second :: after →
            ∃! piece : MaximalTrajectoryLinearPiece certificate.trajectory T,
              piece.1.particle = labels line ∧ Ioc (time first) (time second) ⊆ piece.1.times ∧
              piece.1.ApproachesTimeFromSide .top (time first) ∧
              piece.1.ApproachesTimeFromSide .bottom (time second)) ∧
          (∀ (first : (incidence data completed).Atom)
              (after : List (incidence data completed).Atom), walk.atoms = first :: after →
            ∃! piece : MaximalTrajectoryLinearPiece certificate.trajectory T,
              piece.1.particle = labels line ∧ Icc 0 (time first) ⊆ piece.1.times ∧
                piece.1.ApproachesTimeFromSide .bottom (time first)) ∧
          (∀ (before : List (incidence data completed).Atom)
              (last : (incidence data completed).Atom), walk.atoms = before ++ [last] →
            ∃! piece : MaximalTrajectoryLinearPiece certificate.trajectory T,
              piece.1.particle = labels line ∧ Ioc (time last) T ⊆ piece.1.times ∧
              piece.1.ApproachesTimeFromSide .top (time last) ∧
              piece.1.ApproachesTimeFromSide .bottom T) := by
  obtain ⟨word, completed, actual, parsed⟩ := certificate.parsedPrescribed_exists_actualPrefix T
  refine ⟨word, completed, actual, parsed, ?_⟩
  dsimp only
  intro line
  by_cases vacant : ∀ atom, data.incidence.AtomOnLine atom line → atom ∉ completed
  · let vacantLine : VacantLine data completed := ⟨line, vacant⟩
    exact Or.inl ⟨fun _ before => vacant_no_particleCollision actual parsed source vacantLine before,
      existsUnique_vacant_maximalFlight certificate actual parsed source vacantLine⟩
  · push Not at vacant
    obtain ⟨atom, incident, retained⟩ := vacant
    obtain ⟨lower, upper, start, walk, edgesNodup, atomsNodup, edges, fiber, ordered, _events⟩ :=
      exists_eventTraversal actual parsed source line ⟨atom, retained, incident⟩
    refine Or.inr ⟨lower, upper, start, walk, edgesNodup, atomsNodup, edges, fiber, ordered,
      ?_, ?_, ?_⟩
    · intro before after first second split
      exact existsUnique_consecutive_maximalFlight certificate actual parsed source line walk fiber
        before after first second split
    · intro first after split
      exact existsUnique_first_maximalFlight certificate actual parsed source line walk fiber first after split
    · intro before last split
      exact existsUnique_last_maximalFlight certificate actual parsed source line walk fiber before last split

end Boltzmann.HardSphere
