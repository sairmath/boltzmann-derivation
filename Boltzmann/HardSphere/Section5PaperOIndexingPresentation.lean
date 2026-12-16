module

public import Boltzmann.HardSphere.ExactPenroseEquation510PaperOrderFactorBoundary
public import Boltzmann.HardSphere.ExactPenroseEquation510JoinedPairTransport
public import Boltzmann.HardSphere.Definition57DisjointUnionTerminalReconstruction
public import Boltzmann.HardSphere.AssociatedReductionIsoAssembly

/-!
# Original paper O indexing and order under presentation isomorphism

The existing raw O-atom and joined-pair maps commute with EVERY genuine
paper indexing; no independent indexing naturality is assumed. The original
order predicate compares the same transported O clocks on the same shared
maximal segments. Existing incidence and parent-order transport are reused.
Actual contact-time realization is supplied by the separate actual dynamics
consumer, not by the purely structural time function in this module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The original O-atom/pair indexing commutes with the existing exact
carrier maps, independent of the proofs selected to construct either indexing. -/
theorem paperOAtomIndexing_joinedPair_presentation
    {ell : ℕ} {source target : Definition57OneLayerMolecule ell}
    (iso : MoleculeDataIso source.molecule.data target.molecule.data)
    (first : Definition57ExactPaperOAtomIndexing source)
    (second : Definition57ExactPaperOAtomIndexing target)
    (atom : Definition57LayerOAtom source) :
    second.joinedPair (definition57ExactLayerOAtomEquiv iso.incidenceIso atom) =
      definition57ExactJoinedClusterEdgePairEquiv iso.incidenceIso (first.joinedPair atom) := by
  apply Subtype.ext
  exact definition57ExactOAtomClusterEdgePair_map_iso iso.incidenceIso atom

private theorem share_map
    {ell : ℕ} {source target : Definition57OneLayerMolecule ell}
    (iso : MoleculeDataIso source.molecule.data target.molecule.data)
    (first second : Definition57LayerOAtom source)
    (shared : Definition57OAtomsShareMaximalOvSegment source first second) :
    Definition57OAtomsShareMaximalOvSegment target
      (definition57ExactLayerOAtomEquiv iso.incidenceIso first)
      (definition57ExactLayerOAtomEquiv iso.incidenceIso second) := by
  obtain ⟨segment, ⟨firstSide, firstIncident⟩, ⟨secondSide, secondIncident⟩⟩ := shared
  exact ⟨iso.incidenceIso.cSkeletonEdgeEquiv segment,
    ⟨firstSide, iso.incidenceIso.incidentAtOnSide_map firstIncident⟩,
    ⟨secondSide, iso.incidenceIso.incidentAtOnSide_map secondIncident⟩⟩

/-- The literal paper order predicate is preserved and reflected when
each original O atom keeps its actual time under the complete data map. -/
theorem overlapOrderEvent_presentation_iff
    {ell : ℕ} {source target : Definition57OneLayerMolecule ell}
    (iso : MoleculeDataIso source.molecule.data target.molecule.data)
    (firstTimes : Definition57LayerOAtom source → ℝ≥0)
    (secondTimes : Definition57LayerOAtom target → ℝ≥0)
    (timeMap : ∀ atom, secondTimes (definition57ExactLayerOAtomEquiv iso.incidenceIso atom) = firstTimes atom) :
    Definition57OverlapOrderEvent source firstTimes ↔ Definition57OverlapOrderEvent target secondTimes := by
  let atoms := definition57ExactLayerOAtomEquiv (source := source) (target := target) iso.incidenceIso
  have inverse (atom : Definition57LayerOAtom source) :
      definition57ExactLayerOAtomEquiv (source := target) (target := source) iso.symm.incidenceIso
        (atoms atom) = atom := by
    apply Subtype.ext
    apply Subtype.ext
    exact iso.incidenceIso.atomEquiv.symm_apply_apply atom.1.1
  constructor
  · intro ordered first second before shared
    obtain ⟨a, rfl⟩ := atoms.surjective first
    obtain ⟨b, rfl⟩ := atoms.surjective second
    have pulled := share_map iso.symm (atoms a) (atoms b) shared
    rw [inverse a, inverse b] at pulled
    rw [timeMap a, timeMap b]
    exact ordered a b ((Definition57TerminalReconstruction.precedes_dataIso_iff iso a.1.1 b.1.1).mp before) pulled
  · intro ordered first second before shared
    rw [← timeMap first, ← timeMap second]
    exact ordered (atoms first) (atoms second)
      ((Definition57TerminalReconstruction.precedes_dataIso_iff iso first.1.1 second.1.1).mpr before)
      (share_map iso first second shared)

end
end Boltzmann.HardSphere.Section5ActualAE
