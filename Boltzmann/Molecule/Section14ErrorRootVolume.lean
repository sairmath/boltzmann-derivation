module

public import Boltzmann.Molecule.Section14TErrorGeometry
public import Boltzmann.Molecule.Section14RootBoundaryFiniteCoordinates
public import Boltzmann.Molecule.Section14RootBoundaryGeometry
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration

/-!
# The same fixed root and complementary top volume after error deletion

For the actual exact error generation, the retained line equivalence maps
the unique error root to the source T root. Restrict that very equivalence
to the complementary top lines of the two paper root-boundary molecules.
Its phase chart preserves native volume with coefficient one. Both top
charts keep the supplied root phase, for every value of that phase.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ErrorRootVolume
open Classical MeasureTheory RetainedFixedTopDisintegration
noncomputable section

private theorem fixed_top_iff (M : LabeledMolecule)
    (root : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line, HardSphere.definition57ExactComponentOfLine M (M.section14RootLine root) =
      HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (line : M.data.incidence.Line) :
    ((M.section14RootBoundary root connected hasAtom).wellFormed.lineEndWellFormed.topEndOf line).val ∈
        (M.section14RootBoundary root connected hasAtom).data.incidence.fixedEndEdges ↔
      line = M.section14RootLine root := by
  rw [RawIncidence.mem_fixedEndEdges, M.section14RootBoundary_fixed_iff,
    (M.section14RootBoundary_end_readers root connected hasAtom line).2]
  constructor
  · intro equal
    have owners := congrArg M.data.incidence.lineOfEdge equal
    simpa only [M.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf] using owners
  · rintro rfl
    rfl

variable {p : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
  (g : ExactDefinition320TErrorGeneration p M) (hasAtom : Nonempty g.source.data.incidence.Atom)

private abbrev errorBoundary := M.section14RootBoundary g.section14_unique_root g.section14_connected g.section14_data.1
private abbrev sourceBoundary := g.source.section14RootBoundary g.source_isExactT.2.2.2.1
  (section14_exact_T_connected g.source_isExactT) hasAtom

local notation "E" => errorBoundary g
local notation "S" => sourceBoundary g hasAtom

private theorem root_map :
    g.created.creation.lineEquiv (M.section14RootLine g.section14_unique_root) =
      g.source.section14RootLine g.source_isExactT.2.2.2.1 := by
  apply (Classical.choose_spec g.source_isExactT.2.2.2.1.1).2
  apply (g.created.creation.isRootLine_iff _).mp
  exact (Classical.choose_spec g.section14_unique_root.1).1

/-- The actual error-to-source line map restricted to the unpinned tops. -/
def complementLines : ComplementTopLine (E).wellFormed.linePathWellFormed ≃
    ComplementTopLine (S).wellFormed.linePathWellFormed :=
  g.created.creation.lineEquiv.subtypeEquiv (fun line => by
    rw [fixed_top_iff, fixed_top_iff, ← root_map g]
    exact not_congr g.created.creation.lineEquiv.injective.eq_iff.symm)

/-- Native phases on exactly those original complementary line identities. -/
def complementPhases (d : ℕ) : ComplementTopPhase d (E).wellFormed.linePathWellFormed ≃ᵐ
    ComplementTopPhase d (S).wellFormed.linePathWellFormed :=
  MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine (S).wellFormed.linePathWellFormed => PhasePoint d)
    (complementLines g hasAtom)

/-- No factor accompanies the actual complementary phase reindexing. -/
theorem complementPhases_measurePreserving (d : ℕ) :
    MeasurePreserving (complementPhases g hasAtom d)
      (volume : Measure (ComplementTopPhase d (E).wellFormed.linePathWellFormed))
      (volume : Measure (ComplementTopPhase d (S).wellFormed.linePathWellFormed)) :=
  volume_measurePreserving_piCongrLeft
    (fun _ : ComplementTopLine (S).wellFormed.linePathWellFormed => PhasePoint d) (complementLines g hasAtom)

private theorem split_transport {A B : RawIncidence} {d : ℕ}
    (ap : A.LinePathWellFormed) (bp : B.LinePathWellFormed) (lines : A.Line ≃ B.Line)
    (complements : ComplementTopLine ap ≃ ComplementTopLine bp)
    (complementRead : ∀ line, (complements line).val = lines line.val)
    (fixed : ∀ line, (ap.lineEnds.topEndOf line).val ∈ A.fixedEndEdges ↔
      (bp.lineEnds.topEndOf (lines line)).val ∈ B.fixedEndEdges)
    (z : PhasePoint d) (other : ComplementTopPhase d ap) :
    (fun line => ((topSplit ap).symm (fun _ => z, other)) (lines.symm line)) =
      (topSplit bp).symm (fun _ => z,
        MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine bp => PhasePoint d) complements other) := by
  let top := (topSplit ap).symm (fun _ => z, other)
  have split : topSplit ap top = (fun _ => z, other) := (topSplit ap).apply_symm_apply _
  rw [topSplit_apply] at split
  apply (topSplit bp).injective
  rw [MeasurableEquiv.apply_symm_apply, topSplit_apply]
  apply Prod.ext
  · funext edge
    have selected : (ap.lineEnds.topEndOf (lines.symm (B.lineOfEdge edge.val.val))).val ∈ A.fixedEndEdges := by
      apply (fixed _).mpr
      rw [Equiv.apply_symm_apply, bp.lineEnds.topEndOf_lineOfEdge]
      exact edge.property
    let old : FixedTopEdge A := ⟨ap.lineEnds.topEndOf (lines.symm (B.lineOfEdge edge.val.val)), selected⟩
    have readback := congrFun (congrArg Prod.fst split) old
    change top (A.lineOfEdge (ap.lineEnds.topEndOf (lines.symm (B.lineOfEdge edge.val.val))).val) = z at readback
    rw [ap.lineEnds.lineOfEdge_topEndOf] at readback
    exact readback
  · funext line
    obtain ⟨old, rfl⟩ := complements.surjective line
    change top (lines.symm (complements old).val) = _
    rw [complementRead, Equiv.symm_apply_apply]
    exact (congrFun (congrArg Prod.snd split) old).trans
      (MeasurableEquiv.piCongrLeft_apply_apply complements (β := fun _ => PhasePoint d) other old).symm

/-- Both actual top charts retain the SAME supplied fixed root phase. -/
theorem topSplit_transport {d : ℕ} (z : PhasePoint d)
    (other : ComplementTopPhase d (E).wellFormed.linePathWellFormed) :
    (fun line => ((topSplit (E).wellFormed.linePathWellFormed).symm (fun _ => z, other))
      (g.created.creation.lineEquiv.symm line)) =
    (topSplit (S).wellFormed.linePathWellFormed).symm
      (fun _ => z, complementPhases g hasAtom d other) := by
  apply split_transport (E).wellFormed.linePathWellFormed (S).wellFormed.linePathWellFormed
    g.created.creation.lineEquiv (complementLines g hasAtom) (fun _ => rfl) _ z other
  intro line
  rw [fixed_top_iff, fixed_top_iff, ← root_map g]
  exact g.created.creation.lineEquiv.injective.eq_iff.symm

end
end Boltzmann.Molecule.Section14ErrorRootVolume
