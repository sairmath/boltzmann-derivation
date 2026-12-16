module

public import Boltzmann.Molecule.LocalPortIncidenceEquiv

/-!
# Complete original line equivalence derived from local port incidence

The actual serial-component quotient uses the complete original edge
carrier, including every empty edge. Local seriality proved from the
primitive maps induces a quotient equivalence. The original line-path
certificates identify those quotients with the original line carriers,
yielding the exact owner law without assuming a global line kernel.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LocalPortIncidenceEquiv

noncomputable section

private theorem generated_map {source target : RawIncidence}
    (edgeMap : source.Edge → target.Edge)
    (step : ∀ first second,
      (∃ atom, source.SerialAt atom first second) →
        ∃ atom, target.SerialAt atom (edgeMap first) (edgeMap second))
    {first second : source.Edge}
    (related : Relation.EqvGen (fun e f => ∃ atom, source.SerialAt atom e f) first second) :
    Relation.EqvGen (fun e f => ∃ atom, target.SerialAt atom e f) (edgeMap first) (edgeMap second) := by
  induction related with
  | rel first second serial => exact Relation.EqvGen.rel _ _ (step first second serial)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ first second => exact Relation.EqvGen.trans _ _ _ first second

variable {source target : RawIncidence} (maps : LocalPortIncidenceEquiv source target)

/-- Local serial junctions determine the entire generated relation in both
directions, including reflexive classes of original empty edges. -/
theorem generatedSerial_iff (first second : source.Edge) :
    Relation.EqvGen (fun e f => ∃ atom, target.SerialAt atom e f)
        (maps.edgeEquiv first) (maps.edgeEquiv second) ↔
      Relation.EqvGen (fun e f => ∃ atom, source.SerialAt atom e f) first second := by
  constructor
  · intro related
    have pulled := generated_map maps.edgeEquiv.symm
      (fun e f serial => (maps.exists_serialAt_iff (maps.edgeEquiv.symm e)
        (maps.edgeEquiv.symm f)).mp (by simpa only [Equiv.apply_symm_apply] using serial)) related
    simpa only [Equiv.symm_apply_apply] using pulled
  · exact generated_map maps.edgeEquiv
      (fun first second => (maps.exists_serialAt_iff first second).mpr)

/-- The full serial-component equivalence is induced by the exact original
edge equivalence, not selected by comparing component cardinalities. -/
def serialComponentEquiv : source.ToyCutLine ≃ target.ToyCutLine :=
  Quotient.congr maps.edgeEquiv (fun first second => (maps.generatedSerial_iff first second).symm)

/-- Every mapped component contains precisely the mapped original edge. -/
theorem serialComponentEquiv_owner (edge : source.Edge) :
    maps.serialComponentEquiv (source.toyCutLineOwner edge) =
      target.toyCutLineOwner (maps.edgeEquiv edge) := rfl

/-- Complete original particle-line reconstruction from the local data
and the actual source/target line-path certificates. -/
def lineEquiv (sourcePath : source.LinePathWellFormed) (targetPath : target.LinePathWellFormed) :
    source.Line ≃ target.Line :=
  (source.originalLineSerialComponentEquiv sourcePath).symm.trans
    (maps.serialComponentEquiv.trans (target.originalLineSerialComponentEquiv targetPath))

/-- The recovered line map commutes with the original owner of every
original edge, including every original empty edge. -/
theorem lineEquiv_lineOfEdge (sourcePath : source.LinePathWellFormed)
    (targetPath : target.LinePathWellFormed) (edge : source.Edge) :
    maps.lineEquiv sourcePath targetPath (source.lineOfEdge edge) =
      target.lineOfEdge (maps.edgeEquiv edge) := by
  have read : (source.originalLineSerialComponentEquiv sourcePath).symm
      (source.lineOfEdge edge) = source.toyCutLineOwner edge := by
    simpa only [RawIncidence.originalLineSerialComponentEquiv_owner] using
      (source.originalLineSerialComponentEquiv sourcePath).symm_apply_apply
        (source.toyCutLineOwner edge)
  change target.originalLineSerialComponentEquiv targetPath
    (maps.serialComponentEquiv
      ((source.originalLineSerialComponentEquiv sourcePath).symm (source.lineOfEdge edge))) = _
  rw [read, serialComponentEquiv_owner, RawIncidence.originalLineSerialComponentEquiv_owner]

end
end Boltzmann.Molecule.LocalPortIncidenceEquiv
