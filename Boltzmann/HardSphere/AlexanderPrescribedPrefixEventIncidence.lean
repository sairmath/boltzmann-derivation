module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixEvents
public import Boltzmann.HardSphere.AlexanderPrescribedPrefixMolecule

/-!
# Exact particle participation at the constructed incoming events

The real two-line atom fiber and the actual unordered collision pair agree
in BOTH directions. No unrecorded third particle can meet an atom. Every
actual collision of a given particle before the observation corresponds to
one unique actual prefix atom on its original line, at the same real time.

This is event incidence, not yet temporal-side incidence of maximal free
flight pieces. Dimension, diameter, the actual trajectory and the strict
incoming endpoint convention are unchanged throughout.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical
open scoped NNReal

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

open Boltzmann.HardSphere

variable {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
  {d : ℕ} {ε : ℝ} {γ : RawTrajectory d data.incidence.lineCount} {T : ℝ≥0}
  {word : List (AlexanderBackwardPair data.incidence.lineCount)}
  {completed : AtomSubmolecule data}

/-- Actual target line incidence is equivalent to participation of that
same labeled physical particle in the assigned collision. Both orderings
of the physical pair and the corresponding swapped normal are retained. -/
theorem atomOnLine_iff_event_participation (actual : ActualBackwardCollisionWord ε γ T word)
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    (source : data.WellFormed) (atom : (incidence data completed).Atom)
    (line : data.incidence.Line) :
    (incidence data completed).AtomOnLine atom line ↔
      ParticleParticipatesInCollisionAt ε γ
        (eventTime actual parsed source.parentAcyclic atom) (labels line) := by
  let M := incidence data completed
  obtain ⟨pair, normal, first, second, endpoints, onFirst, onSecond, collision⟩ :=
    eventTime_physical_pair actual parsed source.parentAcyclic atom
  have distinct : first ≠ second := by
    intro same
    subst second
    rcases Sym2.eq_iff.mp endpoints with direct | swapped
    · exact pair.2.ne (direct.1.trans direct.2.symm)
    · exact pair.2.ne (swapped.1.trans swapped.2.symm)
  have subset : {first, second} ⊆ M.linesAtAtom atom := by
    intro candidate member
    have choices : candidate = first ∨ candidate = second := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using member
    rcases choices with same | same
    · exact (M.mem_linesAtAtom atom candidate).mpr (same.symm ▸ onFirst)
    · exact (M.mem_linesAtAtom atom candidate).mpr (same.symm ▸ onSecond)
  have targetWF := ambientLayerMoleculeWellFormed parsed source
  have exactLines : ({first, second} : Finset M.Line) = M.linesAtAtom atom :=
    Finset.eq_of_subset_of_card_le subset (by
      rw [M.card_linesAtAtom targetWF.linePathWellFormed
        targetWF.atomsHaveTwoTopPorts targetWF.atomsHaveTwoBottomPorts atom,
        Finset.card_pair distinct])
  have onLine : M.AtomOnLine atom line ↔ line = first ∨ line = second := by
    rw [← M.mem_linesAtAtom atom line, ← exactLines]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have labeledPair :
      (labels line = pair.1.1 ∨ labels line = pair.1.2) ↔ line = first ∨ line = second := by
    rcases Sym2.eq_iff.mp endpoints with direct | swapped
    · rw [direct.1, direct.2]
      simp only [labels.injective.eq_iff]
    · rw [swapped.1, swapped.2]
      simp only [labels.injective.eq_iff]
      exact or_comm
  constructor
  · intro incident
    rcases labeledPair.mpr (onLine.mp incident) with same | same
    · rw [same]
      exact ⟨pair.1.2, normal, collision⟩
    · rw [same]
      exact ⟨pair.1.1, -normal, collision.swap⟩
  · rintro ⟨other, orientedNormal, physical⟩
    apply onLine.mpr
    apply labeledPair.mp
    rcases physical.eq_or_swap collision with direct | swapped
    · exact Or.inl direct.1
    · exact Or.inr swapped.1

/-- Every actual collision of a named particle in the strict incoming
window occurs at precisely one literal atom on that same target line. -/
theorem exists_unique_atom_at_particle_collision
    (actual : ActualBackwardCollisionWord ε γ T word)
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    (source : data.WellFormed) (line : data.incidence.Line) {t : ℝ≥0}
    (before : t < T) (physical : ParticleParticipatesInCollisionAt ε γ t (labels line)) :
    ∃! atom : (incidence data completed).Atom,
      (incidence data completed).AtomOnLine atom line ∧
        eventTime actual parsed source.parentAcyclic atom = t := by
  have collision : CollisionAt ε γ t := by
    obtain ⟨other, normal, law⟩ := physical
    exact ⟨labels line, other, normal, law⟩
  obtain ⟨atom, mapped⟩ :=
    (eventEquiv actual parsed source.parentAcyclic).surjective ⟨t, collision, before⟩
  have time : eventTime actual parsed source.parentAcyclic atom = t := congrArg Subtype.val mapped
  refine ⟨atom, ⟨?_, time⟩, ?_⟩
  · apply (atomOnLine_iff_event_participation actual parsed source atom line).mpr
    rw [time]
    exact physical
  · intro other same
    exact eventTime_injective actual parsed source.parentAcyclic (same.2.trans time.symm)

end Boltzmann.Molecule.AlexanderPrescribedPrefix
