module

public import Boltzmann.Molecule.LineEquivOfLocalPortIncidence

/-!
# Original line-end recovery from the local incidence decoder

Complete port incidence and physical side transport, together with the
actual edge-form law, preserve every bottom and top end. The proved line
equivalence and original unique-end certificates then identify the precise
original bottom and top edges of every recovered line. This includes empty
lines, whose same original edge is both ends.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LocalPortIncidenceEquiv

noncomputable section

variable {source target : RawIncidence} (maps : LocalPortIncidenceEquiv source target)
variable (forms : ∀ edge, target.edgeForm (maps.edgeEquiv edge) = source.edgeForm edge)

include forms

/-- Every original end on either physical side is preserved and reflected,
including the port-free empty case and both free/fixed nonempty cases. -/
theorem isEndOnSide_iff (side : Side) (edge : source.Edge) :
    target.IsEndOnSide side (maps.edgeEquiv edge) ↔ source.IsEndOnSide side edge := by
  have ports : (∃ port ∈ target.portsOfEdge (maps.edgeEquiv edge), target.portSide port = side) ↔
      ∃ port ∈ source.portsOfEdge edge, source.portSide port = side := by
    constructor
    · rintro ⟨targetPort, member, onSide⟩
      obtain ⟨port, rfl⟩ := maps.portEquiv.surjective targetPort
      have onEdge := (target.mem_portsOfEdge _ _).mp member
      rw [maps.portEdge_map] at onEdge
      exact ⟨port, (source.mem_portsOfEdge _ _).mpr (maps.edgeEquiv.injective onEdge),
        (maps.portSide_map port).symm.trans onSide⟩
    · rintro ⟨port, member, onSide⟩
      exact ⟨maps.portEquiv port, (target.mem_portsOfEdge _ _).mpr
        ((maps.portEdge_map port).trans
          (congrArg maps.edgeEquiv ((source.mem_portsOfEdge _ _).mp member))),
        (maps.portSide_map port).trans onSide⟩
  rw [target.isEndOnSide_iff, source.isEndOnSide_iff,
    target.mem_endEdges, source.mem_endEdges, forms]
  exact and_congr_right (fun _ => or_congr Iff.rfl ports)

/-- The recovered line's unique bottom end is exactly the image of its
original bottom edge, including an original empty edge. -/
theorem bottomEndOf_map (sourcePath : source.LinePathWellFormed)
    (targetPath : target.LinePathWellFormed) (line : source.Line) :
    maps.edgeEquiv (sourcePath.lineEnds.bottomEndOf line).1 =
      (targetPath.lineEnds.bottomEndOf (maps.lineEquiv sourcePath targetPath line)).1 := by
  have member : target.IsBottomEnd (maps.edgeEquiv (sourcePath.lineEnds.bottomEndOf line).1) :=
    (maps.isEndOnSide_iff forms .bottom _).mpr (sourcePath.lineEnds.bottomEndOf line).2
  have read := targetPath.lineEnds.bottomEndOf_lineOfEdge
    ⟨maps.edgeEquiv (sourcePath.lineEnds.bottomEndOf line).1, member⟩
  rw [← maps.lineEquiv_lineOfEdge sourcePath targetPath,
    sourcePath.lineEnds.lineOfEdge_bottomEndOf] at read
  exact congrArg Subtype.val read.symm

/-- The recovered line's unique top end is exactly the image of its
original top edge, including the SAME edge for an empty line. -/
theorem topEndOf_map (sourcePath : source.LinePathWellFormed)
    (targetPath : target.LinePathWellFormed) (line : source.Line) :
    maps.edgeEquiv (sourcePath.lineEnds.topEndOf line).1 =
      (targetPath.lineEnds.topEndOf (maps.lineEquiv sourcePath targetPath line)).1 := by
  have member : target.IsTopEnd (maps.edgeEquiv (sourcePath.lineEnds.topEndOf line).1) :=
    (maps.isEndOnSide_iff forms .top _).mpr (sourcePath.lineEnds.topEndOf line).2
  have read := targetPath.lineEnds.topEndOf_lineOfEdge
    ⟨maps.edgeEquiv (sourcePath.lineEnds.topEndOf line).1, member⟩
  rw [← maps.lineEquiv_lineOfEdge sourcePath targetPath,
    sourcePath.lineEnds.lineOfEdge_topEndOf] at read
  exact congrArg Subtype.val read.symm

end
end Boltzmann.Molecule.LocalPortIncidenceEquiv
