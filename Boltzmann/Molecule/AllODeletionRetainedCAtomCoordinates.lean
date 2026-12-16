module

public import Boltzmann.Molecule.AllODeletionLocalClockCoordinates
public import Boltzmann.Molecule.ODeletionAtomLineTransport
public import Boltzmann.Molecule.TrajectoryPieceTransport

/-!
# Retained original C-atom and physical-pair coordinates

Locked source: arXiv:2408.07818v3, the complete final all-O-deletion clause
of Definition 3.17, Definition 3.22 and Remark 3.24. The SUPPLIED deletion
determines both the exact retained original C-atoms and the physical label
transport. No alternative terminal molecule or atom matching is chosen.

The actual inverse-clock target strict atom filter is the precise image of
the original C-atom strict filter under the EXISTING composed equivalence.
This holds for every real origin and every original real state. The literal
unordered-pair incidence predicate also commutes with the supplied deletion
and the SAME original-particle count cast, without an alignment premise.

These are coordinate and incidence laws, not a raw mixed-molecule readiness
or gate comparison. Definition 3.17 delegates the mixed prescription to its
terminal C-target; deleted O-descendants are not silently treated as already
completed in the source. No regularity, whole-domain, fullness, positive-band,
history, oracle or future-trajectory premise is required here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {source target : MoleculeData}

/-- Every actual target strict completed atom is exactly a retained ORIGINAL
C-atom whose original clock minus the supplied real origin is before query.
The complete target carrier is covered by the existing genuine equivalence. -/
theorem definition73LocalClockCompletedCAtoms_map
    {d : ℕ} (deletion : AllODeletion source target) (origin : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (query : ℝ≥0) :
    (Finset.univ.filter
        (fun atom : source.incidence.CAtom => state.2 atom.1 - origin < (query : ℝ))).map
        (deletion.cAtomEquiv.trans deletion.target_isCMolecule.cAtomEquivAtom).toEmbedding =
      Finset.univ.filter (fun atom : target.incidence.Atom =>
        ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm
          (deletion.definition73RealAssociatedStateTransport state)).2 atom < (query : ℝ)) := by
  classical
  let atomEquiv : source.incidence.CAtom ≃ target.incidence.Atom :=
    deletion.cAtomEquiv.trans deletion.target_isCMolecule.cAtomEquivAtom
  change (Finset.univ.filter
      (fun atom : source.incidence.CAtom => state.2 atom.1 - origin < (query : ℝ))).map
      atomEquiv.toEmbedding = _
  ext targetAtom
  obtain ⟨atom, rfl⟩ := atomEquiv.surjective targetAtom
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have reader := deletion.definition73RealAssociatedStateTransport_clockOrigin_symm_atomTime
    origin state (atomEquiv atom)
  have originalReader : deletion.cAtomEquiv.symm
      ⟨atomEquiv atom, deletion.target_isCMolecule (atomEquiv atom)⟩ = atom := by
    apply deletion.cAtomEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rfl
  rw [originalReader] at reader
  rw [reader]

/-- The intrinsic physical pair meets the transported C-atom exactly when
the ORIGINAL physical pair meets the ORIGINAL retained C-atom. The count
cast, labels and atom map are all those of the supplied deletion. -/
theorem normalizedParticlePairIntersectsAt_cAtomEquiv_iff
    (deletion : AllODeletion source target)
    (labels : NormalizedLineLabeling source.incidence)
    (pair : DistinctParticlePair source.incidence.lineCount)
    (atom : source.incidence.CAtom) :
    NormalizedParticlePairIntersectsAtAtom target
        (deletion.transportNormalizedLineLabeling labels)
        (distinctLabelPairCongr (finCongr deletion.lineCount_eq) pair)
        (deletion.cAtomEquiv atom).1 ↔
      NormalizedParticlePairIntersectsAtAtom source labels pair atom.1 := by
  have labelReader (line : source.incidence.Line) :
      deletion.transportNormalizedLineLabeling labels (deletion.lineEquiv line) =
        finCongr deletion.lineCount_eq (labels line) := by
    change finCongr deletion.lineCount_eq
      (labels (deletion.lineEquiv.symm (deletion.lineEquiv line))) = _
    rw [Equiv.symm_apply_apply]
  constructor
  · rintro ⟨first, second, pairReader, firstOn, secondOn⟩
    obtain ⟨first, rfl⟩ := deletion.lineEquiv.surjective first
    obtain ⟨second, rfl⟩ := deletion.lineEquiv.surjective second
    refine ⟨first, second, ?_,
      (deletion.cAtomOnLine_map_iff atom first).mp firstOn,
      (deletion.cAtomOnLine_map_iff atom second).mp secondOn⟩
    apply (sym2CongrEquiv (finCongr deletion.lineCount_eq)).injective
    change Sym2.map (finCongr deletion.lineCount_eq) pair.1 =
      Sym2.map (finCongr deletion.lineCount_eq) (Sym2.mk (labels first) (labels second))
    simpa only [distinctLabelPairCongr_coe, Sym2.map_mk,
      labelReader first, labelReader second] using pairReader
  · rintro ⟨first, second, pairReader, firstOn, secondOn⟩
    refine ⟨deletion.lineEquiv first, deletion.lineEquiv second, ?_,
      (deletion.cAtomOnLine_map_iff atom first).mpr firstOn,
      (deletion.cAtomOnLine_map_iff atom second).mpr secondOn⟩
    change Sym2.map (finCongr deletion.lineCount_eq) pair.1 = _
    rw [pairReader, Sym2.map_mk, labelReader first, labelReader second]

end

end Boltzmann.Molecule.AllODeletion
