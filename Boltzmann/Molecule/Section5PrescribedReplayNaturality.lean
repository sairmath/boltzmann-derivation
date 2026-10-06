module

public import Boltzmann.HardSphere.Section5PrescribedHistoryReplay
public import Boltzmann.Molecule.GoverningGateNaturality

/-!
# Actual finite prescribed replay under a molecule-data isomorphism

Source: Definition 3.17 and the presentation-independence needed for
(5.14)--(5.15), arXiv:2408.07818v3, pp.30,41--42.
The same finite history word is reindexed by the actual physical-pair
equivalence, and every completed atom is reindexed by the actual atom map.
Both successful replay and failed replay are invariant. No selected oracle
coherence, reduction-view equality, or flow conjugacy is assumed.
This does not identify the replay with the paper's relative topological
reduction or establish the full prescribed dynamics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
noncomputable section

namespace Section5PrescribedAtomReplay

/-- Every actual next-atom insertion transports along the same full
data map and compatible physical charts. -/
theorem isoMap
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    {sourceLabels : NormalizedLineLabeling source.incidence}
    {targetLabels : NormalizedLineLabeling target.incidence}
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    {completed final : AtomSubmolecule source}
    {word : List (DistinctParticlePair source.incidence.lineCount)}
    (replay : Section5PrescribedAtomReplay source sourceLabels completed word final) :
    Section5PrescribedAtomReplay target targetLabels
      (completed.map iso.incidenceIso.atomEquiv.toEmbedding)
      (word.map (distinctLabelPairCongr iso.lineFinEquiv))
      (final.map iso.incidenceIso.atomEquiv.toEmbedding) := by
  classical
  induction replay with
  | nil => exact .nil _
  | cons pair atom ready intersects rest ih =>
      simp only [List.map_cons]
      apply Section5PrescribedAtomReplay.cons
        (distinctLabelPairCongr iso.lineFinEquiv pair) (iso.incidenceIso.atomEquiv atom)
        ((iso.isEnabledNextCollisionAtom_map_iff _ atom).mpr ready)
      · obtain ⟨first, second, pairEq, firstOn, secondOn⟩ := intersects
        refine ⟨iso.incidenceIso.lineEquiv first, iso.incidenceIso.lineEquiv second, ?_,
          iso.incidenceIso.atomOnLine firstOn, iso.incidenceIso.atomOnLine secondOn⟩
        change Sym2.map iso.lineFinEquiv pair.1 = _
        rw [pairEq, Sym2.map_mk, compatible first, compatible second]
      · simpa only [Finset.map_insert, Equiv.toEmbedding_apply] using ih

private theorem lineRoundtrip {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (index : Fin source.incidence.lineCount) :
    iso.symm.lineFinEquiv (iso.lineFinEquiv index) = index := by
  simp [MoleculeDataIso.lineFinEquiv, MoleculeDataIso.symm, RawIncidenceIso.symm]

private theorem inverseCompatible {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    {sourceLabels : NormalizedLineLabeling source.incidence}
    {targetLabels : NormalizedLineLabeling target.incidence}
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels) :
    iso.symm.NormalizedLineLabelingCompatible targetLabels sourceLabels := by
  intro line
  have forward := compatible (iso.incidenceIso.lineEquiv.symm line)
  rw [Equiv.apply_symm_apply] at forward
  change sourceLabels (iso.incidenceIso.lineEquiv.symm line) =
    iso.symm.lineFinEquiv (targetLabels line)
  rw [forward, lineRoundtrip]

private theorem wordRoundtrip {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (word : List (DistinctParticlePair source.incidence.lineCount)) :
    (word.map (distinctLabelPairCongr iso.lineFinEquiv)).map
      (distinctLabelPairCongr iso.symm.lineFinEquiv) = word := by
  have pairRoundtrip (pair : DistinctParticlePair source.incidence.lineCount) :
      distinctLabelPairCongr iso.symm.lineFinEquiv
        (distinctLabelPairCongr iso.lineFinEquiv pair) = pair := by
    apply Subtype.ext
    change Sym2.map iso.symm.lineFinEquiv (Sym2.map iso.lineFinEquiv pair.1) = pair.1
    rw [Sym2.map_map]
    have funEq : iso.symm.lineFinEquiv ∘ iso.lineFinEquiv = id := by
      funext index
      exact lineRoundtrip iso index
    rw [funEq, Sym2.map_id]
    rfl
  induction word with
  | nil => rfl
  | cons pair tail ih => simp only [List.map_cons, pairRoundtrip, ih]

private theorem atomsRoundtrip {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (completed : AtomSubmolecule source) :
    (completed.map iso.incidenceIso.atomEquiv.toEmbedding).map
      iso.symm.incidenceIso.atomEquiv.toEmbedding = completed := by
  classical
  ext atom
  simp [MoleculeDataIso.symm, RawIncidenceIso.symm]

/-- Two-sided actual replay correspondence, including the exact final
completed subset rather than only existence of an unspecified witness. -/
theorem isoMap_iff
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    {sourceLabels : NormalizedLineLabeling source.incidence}
    {targetLabels : NormalizedLineLabeling target.incidence}
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    (completed final : AtomSubmolecule source)
    (word : List (DistinctParticlePair source.incidence.lineCount)) :
    Section5PrescribedAtomReplay target targetLabels
        (completed.map iso.incidenceIso.atomEquiv.toEmbedding)
        (word.map (distinctLabelPairCongr iso.lineFinEquiv))
        (final.map iso.incidenceIso.atomEquiv.toEmbedding) ↔
      Section5PrescribedAtomReplay source sourceLabels completed word final := by
  constructor
  · intro replay
    have back := replay.isoMap iso.symm (inverseCompatible iso compatible)
    simpa only [atomsRoundtrip, wordRoundtrip] using back
  · exact fun replay => replay.isoMap iso compatible

/-- A word succeeds on one presentation exactly when it succeeds on the
other. Negation gives failed-word invariance without an oracle premise. -/
theorem exists_final_isoMap_iff
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    {sourceLabels : NormalizedLineLabeling source.incidence}
    {targetLabels : NormalizedLineLabeling target.incidence}
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    (completed : AtomSubmolecule source)
    (word : List (DistinctParticlePair source.incidence.lineCount)) :
    (∃ final, Section5PrescribedAtomReplay target targetLabels
        (completed.map iso.incidenceIso.atomEquiv.toEmbedding)
        (word.map (distinctLabelPairCongr iso.lineFinEquiv)) final) ↔
      ∃ final, Section5PrescribedAtomReplay source sourceLabels completed word final := by
  constructor
  · rintro ⟨final, replay⟩
    refine ⟨final.map iso.symm.incidenceIso.atomEquiv.toEmbedding, ?_⟩
    have back := replay.isoMap iso.symm (inverseCompatible iso compatible)
    simpa only [atomsRoundtrip, wordRoundtrip] using back
  · rintro ⟨final, replay⟩
    exact ⟨_, replay.isoMap iso compatible⟩

end Section5PrescribedAtomReplay
end
end Boltzmann.Molecule

