module

public import Boltzmann.Molecule.ActualODeletionPrefix
public import Boltzmann.Molecule.Cutting.CutSingle

/-!
# NoTwo survives the SAME actual O-deletion prefix

Definition 3.10, printed pages 28--29 of the locked paper, preserves
particle lines and maximal ov-segments when an O-atom is deleted. For
Proposition 10.4(2), every surviving target atom and its witnessing ports
have actual inverse names, and every target edge has an original edge
representative. Reflect the four segment-incidence witnesses, apply the
original NoTwo law, then map the resulting SAME segment relation forward.

The one-step law composes along the existing actual ODeletionPrefix.
Replacement edges, mixed C/O atoms and empty lines are retained. No
fullness, target-F, selected-layer, forest or successful-cutting premise
is added. This supplies the actual target NoTwo input of the upper-forest
marked-cut consumer; cyclic seeds and PL/counting endpoints are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace ODeletion

/-- One genuine O surgery preserves original NoTwo through its actual
atom/port names and maximal ov-segment relation, including the two
replacement edge identities. -/
theorem noTwoOvSegments {source target : MoleculeData}
    (deletion : ODeletion source target)
    (noTwo : source.incidence.NoTwoOvSegments) :
    target.incidence.NoTwoOvSegments := by
  have reflect (atom : RetainedODeletionAtom deletion.site)
      (edge : source.incidence.Edge)
      (member : deletion.atomEquiv atom ∈
        target.incidence.segmentAtoms (deletion.edgeMap edge)) :
      atom.val ∈ source.incidence.segmentAtoms edge := by
    obtain ⟨port, atAtom, sameSegment⟩ :=
      (target.incidence.mem_segmentAtoms _ _).mp member
    obtain ⟨originalPort, rfl⟩ := deletion.portEquiv.surjective port
    have mappedAtom : deletion.atomEquiv
        ⟨source.incidence.portAtom originalPort.val, originalPort.property⟩ =
          deletion.atomEquiv atom :=
      (deletion.portAtom_map originalPort).symm.trans atAtom
    have originalAtom : source.incidence.portAtom originalPort.val = atom.val :=
      congrArg Subtype.val (deletion.atomEquiv.injective mappedAtom)
    rw [deletion.portEdge_map] at sameSegment
    exact (source.incidence.mem_segmentAtoms edge atom.val).mpr
      ⟨originalPort.val, originalAtom,
        (deletion.sameMaximalOvSegment_map_iff edge
          (source.incidence.portEdge originalPort.val)).mp sameSegment⟩
  intro a b different first second firstA firstB secondA secondB
  obtain ⟨originalA, rfl⟩ := deletion.atomEquiv.surjective a
  obtain ⟨originalB, rfl⟩ := deletion.atomEquiv.surjective b
  obtain ⟨originalFirst, rfl⟩ := deletion.edgeMap_surjective first
  obtain ⟨originalSecond, rfl⟩ := deletion.edgeMap_surjective second
  have originalDifferent : originalA.val ≠ originalB.val := by
    intro same
    exact different (congrArg deletion.atomEquiv (Subtype.ext same))
  apply (deletion.sameMaximalOvSegment_map_iff originalFirst originalSecond).mpr
  exact noTwo originalA.val originalB.val originalDifferent originalFirst originalSecond
    (reflect originalA originalFirst firstA) (reflect originalB originalFirst firstB)
    (reflect originalA originalSecond secondA) (reflect originalB originalSecond secondB)

end ODeletion

namespace ODeletionPrefix

/-- Original NoTwo is transported to the SAME final molecule of every
actual finite deletion prefix. The empty prefix is the identity; each
step consumes the genuine one-step preservation law, not a target-family
or supplied intermediate NoTwo certificate. -/
theorem noTwoOvSegments {source target : MoleculeData}
    (trace : ODeletionPrefix source target)
    (noTwo : source.incidence.NoTwoOvSegments) :
    target.incidence.NoTwoOvSegments := by
  revert noTwo
  induction trace with
  | done _ _ =>
      intro noTwo
      exact noTwo
  | step first rest ih =>
      intro noTwo
      exact ih (first.noTwoOvSegments noTwo)

end ODeletionPrefix

end Boltzmann.Molecule
