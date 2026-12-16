module

public import Boltzmann.Molecule.Section14RootSegmentInput
public import Boltzmann.Molecule.Cutting.Down
public import Boltzmann.Molecule.Cutting.SegmentLinear

/-!
# Point 5: actual regularization gives the initial DOWN boundary

All fixed output ports were proved to be original top ports on the root
ov-segment. The same-atom/side/line uniqueness theorem therefore bounds
the actual fixed-edge count at each atom by one. The output has no
C-bottom fixed end, and every actual atom has degree three or four.
These are produced input conditions for the Section 14.3 cutting proof,
not assumed degree data for its terminal pieces.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical RetainedFixedTopDisintegration
noncomputable section
namespace Section14RootSegment

variable {M : RawIncidence} (root : FixedTopEdge M) (path : M.LinePathWellFormed)
  (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)

include path uniqueFixed

/-- The concrete root-segment regularization has the literal input
condition for DOWN, without any original C-bottom boundary premise. -/
theorem incidence_noCBottomFixedEnd : (incidence root).NoCBottomFixedEnd := by
  intro port _ bottom fixed
  have top := (incidence_fixed_port_on_original_root_segment root path uniqueFixed port fixed).1
  change M.portSide port = .bottom at bottom
  rw [bottom] at top
  cases top

private theorem fixed_edges_card_le_one (acyclic : M.ParentAcyclic)
    (atom : (incidence root).Atom) :
    ((incidence root).fixedEdgesAtAtom atom).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro first firstFixed second secondFixed
  obtain ⟨firstAt, firstForm⟩ := ((incidence root).mem_fixedEdgesAtAtom atom first).mp firstFixed
  obtain ⟨secondAt, secondForm⟩ := ((incidence root).mem_fixedEdgesAtAtom atom second).mp secondFixed
  obtain ⟨p, pa, pe⟩ := ((incidence root).mem_edgesAtAtom atom first).mp firstAt
  obtain ⟨q, qa, qe⟩ := ((incidence root).mem_edgesAtAtom atom second).mp secondAt
  have pFixed : (incidence root).edgeForm ((incidence root).portEdge p) = .nonemptyEnd .fixed := by
    rw [pe]; exact firstForm
  have qFixed : (incidence root).edgeForm ((incidence root).portEdge q) = .nonemptyEnd .fixed := by
    rw [qe]; exact secondForm
  obtain ⟨pTop, pSegment⟩ := incidence_fixed_port_on_original_root_segment root path uniqueFixed p pFixed
  obtain ⟨qTop, qSegment⟩ := incidence_fixed_port_on_original_root_segment root path uniqueFixed q qFixed
  have samePort : p = q := M.port_eq_of_same_atom_side_line path acyclic
    (pa.trans qa.symm) (pTop.trans qTop.symm)
    ((M.lineOfEdge_eq_of_sameMaximalOvSegment pSegment).symm.trans
      (M.lineOfEdge_eq_of_sameMaximalOvSegment qSegment))
  exact pe.symm.trans ((congrArg (incidence root).portEdge samePort).trans qe)

/-- Every original atom in the actual split output has degree three or
four. In particular the initial DOWN input contains no degree-two atom. -/
theorem incidence_degree_three_or_four (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (atom : (incidence root).Atom) :
    (incidence root).degree atom = 3 ∨ (incidence root).degree atom = 4 := by
  have fixed := fixed_edges_card_le_one root path uniqueFixed acyclic atom
  have partition := (incidence root).degree_add_card_fixedEdgesAtAtom atom
  have four := (incidence root).card_edgesAtAtom
    (incidence_linePathWellFormed root path acyclic) (incidence_parentAcyclic root acyclic)
    (incidence_atomsHaveTwoTopPorts root top) (incidence_atomsHaveTwoBottomPorts root bottom) atom
  omega

end Section14RootSegment
namespace LabeledMolecule

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

local notation "Boundary" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot connected hasAtom

/-- The actual paper root marking and Point 4 output supply both initial
DOWN conditions. No boundary or degree conclusion is passed by the caller. -/
theorem section14RegularizedData_down_boundary (noLinks : M.data.incidence.linkCount = 0) :
    let output := M.section14RegularizedData uniqueRoot connected hasAtom noLinks
    output.incidence.NoCBottomFixedEnd ∧
      ∀ atom : output.incidence.Atom, output.incidence.degree atom = 3 ∨ output.incidence.degree atom = 4 := by
  constructor
  · exact Section14RootSegment.incidence_noCBottomFixedEnd Root
      (Boundary).wellFormed.linePathWellFormed (M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom)
  · exact Section14RootSegment.incidence_degree_three_or_four Root
      (Boundary).wellFormed.linePathWellFormed (M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom)
      (Boundary).wellFormed.parentAcyclic (Boundary).wellFormed.atomsHaveTwoTopPorts
      (Boundary).wellFormed.atomsHaveTwoBottomPorts

end LabeledMolecule
end
end Boltzmann.Molecule
