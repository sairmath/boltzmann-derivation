module

public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.Molecule.Cutting.Up

/-!
# Proposition 15.2: actual bottom-boundary edges control participating lines

Locked source: arXiv:2408.07818v3, printed page 179, first paragraph of the
proof of Proposition 15.2. The boundary is a set of ORIGINAL EDGE identities,
not a set of neighbors or an arbitrary cardinal bound. Every participating
line owns a boundary edge at its lowest selected atom. Thus the image of the
boundary under the original ownership map is exactly the participating set.

This counting statement needs no collision-count theorem and no AE input.
The later identification with actual physical collision histories is separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- All original particle lines meeting at least one atom of `A`. -/
def section15ParticipatingLines (M : RawIncidence) (A : Finset M.Atom) :
    Finset M.Line :=
  Finset.univ.filter fun line => ∃ a ∈ A, M.AtomOnLine a line

/-- The exact bottom edges counted by `q` in Proposition 15.2: incident
at the bottom of a selected atom and not a bond internal to the selection. -/
def section15BottomBoundary (M : RawIncidence) (A : Finset M.Atom) :
    Finset M.Edge :=
  Finset.univ.filter fun edge =>
    (∃ a ∈ A, M.EdgeAtAtomOnSide a .bottom edge) ∧
      ¬ ∃ a ∈ A, ∃ b ∈ A, M.ParentVia edge a b

@[simp] theorem mem_section15ParticipatingLines (M : RawIncidence)
    (A : Finset M.Atom) (line : M.Line) :
    line ∈ M.section15ParticipatingLines A ↔ ∃ a ∈ A, M.AtomOnLine a line := by
  simp [section15ParticipatingLines]

@[simp] theorem mem_section15BottomBoundary (M : RawIncidence)
    (A : Finset M.Atom) (edge : M.Edge) :
    edge ∈ M.section15BottomBoundary A ↔
      (∃ a ∈ A, M.EdgeAtAtomOnSide a .bottom edge) ∧
        ¬ ∃ a ∈ A, ∃ b ∈ A, M.ParentVia edge a b := by
  simp [section15BottomBoundary]

/-- Every counted boundary edge retains a participating original line. -/
theorem section15BottomBoundary_line_mem (M : RawIncidence)
    (A : Finset M.Atom) {edge : M.Edge} (member : edge ∈ M.section15BottomBoundary A) :
    M.lineOfEdge edge ∈ M.section15ParticipatingLines A := by
  obtain ⟨⟨a, ha, incident⟩, _⟩ := (M.mem_section15BottomBoundary A edge).mp member
  obtain ⟨p, hpa, _, hpe⟩ := (M.edgeAtAtomOnSide_iff a .bottom edge).mp incident
  exact (M.mem_section15ParticipatingLines A _).mpr
    ⟨a, ha, p, hpa, by rw [hpe]⟩

/-- A lowest selected atom on each original line supplies a bottom-boundary
edge owned by that same line. No time ordering is substituted for parent order. -/
theorem section15_exists_bottomBoundary_on_line (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (A : Finset M.Atom) {line : M.Line}
    (member : line ∈ M.section15ParticipatingLines A) :
    ∃ edge ∈ M.section15BottomBoundary A, M.lineOfEdge edge = line := by
  obtain ⟨a, ha, onLine⟩ := (M.mem_section15ParticipatingLines A line).mp member
  have nonempty : (A.filter fun b => M.AtomOnLine b line).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨ha, onLine⟩⟩
  obtain ⟨n, lowest⟩ := M.exists_isLowestIn acyclic nonempty
  obtain ⟨hnA, hnLine⟩ := Finset.mem_filter.mp lowest.1
  have lineBottom : line ∈ M.bottomLinesAtAtom n := by
    rw [← M.linesAtAtom_eq_bottomLinesAtAtom path top bottom n]
    exact (M.mem_linesAtAtom n line).mpr hnLine
  obtain ⟨p, hp, owner⟩ := Finset.mem_image.mp lineBottom
  have incident : M.EdgeAtAtomOnSide n .bottom (M.portEdge p) :=
    M.edgeAtAtomOnSide_iff n .bottom (M.portEdge p) |>.mpr
      ⟨p, (M.mem_bottomPortsAt n p).mp hp |>.1,
        (M.mem_bottomPortsAt n p).mp hp |>.2, rfl⟩
  refine ⟨M.portEdge p, ?_, owner⟩
  apply (M.mem_section15BottomBoundary A (M.portEdge p)).mpr
  refine ⟨⟨n, hnA, incident⟩, ?_⟩
  rintro ⟨_a, _ha, b, hb, internal⟩
  have via : M.ParentVia (M.portEdge p) n b :=
    ⟨internal.1, incident, internal.2.2⟩
  have hbLine : M.AtomOnLine b line := by
    rw [← owner]
    exact (M.parentVia_atomsOnLine via).2
  exact lowest.2 b (Finset.mem_filter.mpr ⟨hb, hbLine⟩)
    (M.precedes_of_parent ⟨M.portEdge p, via⟩)

/-- Exact image equality, stronger than just an inequality of cardinalities. -/
theorem section15BottomBoundary_image_lines (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (A : Finset M.Atom) :
    (M.section15BottomBoundary A).image M.lineOfEdge = M.section15ParticipatingLines A := by
  apply Finset.Subset.antisymm
  · intro line member
    obtain ⟨edge, he, rfl⟩ := Finset.mem_image.mp member
    exact M.section15BottomBoundary_line_mem A he
  · intro line member
    obtain ⟨edge, he, owner⟩ :=
      M.section15_exists_bottomBoundary_on_line path acyclic top bottom A member
    exact Finset.mem_image.mpr ⟨edge, he, owner⟩

/-- The source inequality `|B| ≤ q`, with `q` the actual bottom-boundary count. -/
theorem section15_participatingLines_card_le (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (A : Finset M.Atom) :
    (M.section15ParticipatingLines A).card ≤ (M.section15BottomBoundary A).card := by
  rw [← M.section15BottomBoundary_image_lines path acyclic top bottom A]
  exact Finset.card_image_le

end

end Boltzmann.Molecule.RawIncidence
