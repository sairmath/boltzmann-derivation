module

public import Boltzmann.Molecule.AllParticleLineLifespanCoverage
public import Boltzmann.Molecule.DisjointUnionAtomFreeSummand
public import Boltzmann.Molecule.ExactDefinition320

/-!
# Atom-free line boundary for all-line lifespan coverage

The reversed-lifespan atom-free line used by the Definition-3.20 obstruction
investigation occurs in no physical layer on a strict interval.  This module
records explicitly that it violates the all-particle-line boundary isolated
from Proposition 10.4(5).  Consequently the coproduct construction cannot be
used unchanged after that paper-facing boundary is imposed.

No empty end is forbidden here: an atom-free line with a nonempty lifespan is
still allowed.  The failure is exactly endpoint order and layer coverage.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace MoleculeData

open RawIncidence

/-- On a strict interval, the existing reversed-lifespan atom-free molecule
does not satisfy all-particle-line lifespan coverage. -/
theorem emptyLineData_not_allParticleLinesHaveNonemptyLifespan
    (bounds : LayerBounds) (hlt : bounds.ellLo < bounds.ellHi) :
    ¬ (emptyLineData bounds).layers.AllParticleLinesHaveNonemptyLifespan := by
  change ¬ (emptyLineLayers bounds).AllParticleLinesHaveNonemptyLifespan
  intro hcoverage
  let line : emptyLineIncidence.Line :=
    Identity.equivFin.symm ⟨0, Nat.zero_lt_succ 0⟩
  obtain ⟨layer, hoccurs⟩ :=
    ((emptyLineLayers bounds
      ).exists_lineOccursAt_iff_finishLayer_contains_startLayer line).mpr
        (hcoverage line)
  exact emptyLineLayers_not_lineOccursAt bounds hlt line layer hoccurs

/-- Adjoining the reversed-lifespan atom-free summand destroys all-line
coverage on every strict source interval, regardless of whether the source
itself satisfies the boundary. -/
theorem withAtomFreeLine_not_allParticleLinesHaveNonemptyLifespan
    (data : MoleculeData)
    (hlt : data.layers.bounds.ellLo < data.layers.bounds.ellHi) :
    ¬ data.withAtomFreeLine.layers.AllParticleLinesHaveNonemptyLifespan := by
  intro hcoverage
  let summandLine : (emptyLineData data.layers.bounds).incidence.Line :=
    Identity.equivFin.symm ⟨0, Nat.zero_lt_succ 0⟩
  let addedLine : data.withAtomFreeLine.incidence.Line :=
    inrLine data.incidence (emptyLineData data.layers.bounds).incidence
      summandLine
  obtain ⟨layer, hoccurs⟩ :=
    (LayerData.exists_lineOccursAt_iff_finishLayer_contains_startLayer
      data.withAtomFreeLine.layers addedLine).mpr
        (hcoverage addedLine)
  exact not_lineOccursAt_inrLine data hlt summandLine layer hoccurs

/-- On a strict interval, the atom-free coproduct cannot satisfy the
paper-facing exact regular-`F` predicate, for any target labeling. -/
theorem not_exactIsFRepresentative_withAtomFreeLine
    (parameters : Definition320Parameters) (M : LabeledMolecule)
    (hunion : M.data.withAtomFreeLine.WellFormed)
    (labels : LineLabeling M.data.withAtomFreeLine.incidence ℕ)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi) :
    ¬ ExactIsFRepresentative parameters
      { data := M.data.withAtomFreeLine
        wellFormed := hunion
        labels := labels } := by
  intro hrepresentative
  exact (withAtomFreeLine_not_allParticleLinesHaveNonemptyLifespan M.data hlt)
    hrepresentative.allParticleLinesHaveNonemptyLifespan

/-- The same all-line boundary excludes the strict atom-free coproduct from
the paper-facing exact regular-error class. -/
theorem not_exactIsFErrorRepresentative_withAtomFreeLine
    (parameters : Definition320Parameters) (M : LabeledMolecule)
    (hunion : M.data.withAtomFreeLine.WellFormed)
    (labels : LineLabeling M.data.withAtomFreeLine.incidence ℕ)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi) :
    ¬ ExactIsFErrorRepresentative parameters
      { data := M.data.withAtomFreeLine
        wellFormed := hunion
        labels := labels } := by
  intro hrepresentative
  exact (withAtomFreeLine_not_allParticleLinesHaveNonemptyLifespan M.data hlt)
    hrepresentative.allParticleLinesHaveNonemptyLifespan

/-- The same all-line boundary excludes the strict atom-free coproduct from
the paper-facing exact truncation-error class. -/
theorem not_exactIsFTruncationErrorRepresentative_withAtomFreeLine
    (parameters : Definition320Parameters) (M : LabeledMolecule)
    (hunion : M.data.withAtomFreeLine.WellFormed)
    (labels : LineLabeling M.data.withAtomFreeLine.incidence ℕ)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi) :
    ¬ ExactIsFTruncationErrorRepresentative parameters
      { data := M.data.withAtomFreeLine
        wellFormed := hunion
        labels := labels } := by
  intro hrepresentative
  exact (withAtomFreeLine_not_allParticleLinesHaveNonemptyLifespan M.data hlt)
    hrepresentative.allParticleLinesHaveNonemptyLifespan

end MoleculeData

end Boltzmann.Molecule
