module

public import Boltzmann.Molecule.Section14RootSegmentDegreeThree
public import Boltzmann.Molecule.Section14RootBoundaryGeometry
public import Boltzmann.Molecule.Section15NativeConnectivity
public import Boltzmann.Molecule.Cutting.TreeCount

/-!
# Every actual regularized component contains a degree-three atom

Follow an original bond path from the root atom. Each bond either survives
in the actual output or was split on the original root ov-segment, where
both incident atoms have already been proved to have degree three.
This supplies a degree-three witness in every output atom component,
even when the original root segment disconnects the molecule.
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
  (acyclic : M.ParentAcyclic) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)

include path uniqueFixed acyclic top bottom

private theorem parent_survives_or_both_three {parent child : M.Atom}
    (step : M.Parent parent child) :
    (incidence root).OvConnected parent child ∨
      ((incidence root).degree parent = 3 ∧ (incidence root).degree child = 3) := by
  obtain ⟨edge, form, parentAt, childAt⟩ := step
  by_cases split : SplitAt root edge
  · right
    have degree (atom : M.Atom) (side : Side) (atSide : M.EdgeAtAtomOnSide atom side edge) :
        (incidence root).degree atom = 3 := by
      obtain ⟨port, pa, _, pe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp atSide
      have same : M.SameMaximalOvSegment root.1.1 (M.portEdge port) := pe.symm ▸ split.2
      simpa only [pa] using incidence_degree_three_of_port_on_original_root_segment
        root path uniqueFixed acyclic top bottom port same
    exact ⟨degree parent .bottom parentAt, degree child .top childAt⟩
  · left
    apply (incidence root).ovConnected_of_ovAdjacent
    apply (incidence root).ovAdjacent_of_ovParent
    apply (incidence root).ovParent_of_parent
    have copied (atom : M.Atom) (side : Side) (atSide : M.EdgeAtAtomOnSide atom side edge) :
        (raw root).EdgeAtAtomOnSide atom side (edgeNaming root (.inl ⟨edge, split⟩)) := by
      obtain ⟨port, pa, ps, pe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp atSide
      exact ((raw root).edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, pa, ps,
        (raw_portEdge_named_iff root port _).mpr ((portTarget_unchanged_iff root port ⟨edge, split⟩).mpr pe)⟩
    refine ⟨edgeNaming root (.inl ⟨edge, split⟩), ?_, copied parent .bottom parentAt, copied child .top childAt⟩
    change (raw root).edgeForm (edgeNaming root (.inl ⟨edge, split⟩)) = .bond
    rw [raw_edgeForm_named]
    exact form

/-- Every output atom is connected in the actual output to an actual
degree-three atom. Original connectedness is enough; output connectedness
is not assumed and may fail after splitting. -/
theorem incidence_component_has_degree_three (connected : M.IsOvConnected Finset.univ)
    (atom : (incidence root).Atom) :
    ∃ witness : (incidence root).Atom,
      (incidence root).OvConnected atom witness ∧ (incidence root).degree witness = 3 := by
  have rootNonempty : M.edgeForm root.1.1 ≠ .emptyEnd := by
    rw [(M.mem_fixedEndEdges _).mp root.2]
    intro impossible
    cases impossible
  obtain ⟨port, atRoot⟩ := (M.edge_ne_emptyEnd_iff_exists_port path root.1.1).mp rootNonempty
  have rootDegree := incidence_degree_three_of_port_on_original_root_segment
    root path uniqueFixed acyclic top bottom port
    (atRoot.symm ▸ M.sameMaximalOvSegment_refl root.1.1)
  have route := M.reachable_of_ovConnected path
    (connected (M.portAtom port) (Finset.mem_univ _) atom (Finset.mem_univ _))
  rw [SimpleGraph.reachable_iff_reflTransGen] at route
  induction route with
  | refl => exact ⟨M.portAtom port, (incidence root).ovConnected_refl _, rootDegree⟩
  | @tail before after _ adjacent ih =>
      have step : (incidence root).OvConnected before after ∨ (incidence root).degree after = 3 := by
        rcases M.bondAdjacent_of_bondGraph_adj adjacent with parent | parent
        · rcases parent_survives_or_both_three root path uniqueFixed acyclic top bottom parent with survives | low
          · exact Or.inl survives
          · exact Or.inr low.2
        · rcases parent_survives_or_both_three root path uniqueFixed acyclic top bottom parent with survives | low
          · exact Or.inl ((incidence root).ovConnected_symm survives)
          · exact Or.inr low.1
      rcases step with survives | low
      · obtain ⟨witness, reached, degree⟩ := ih
        exact ⟨witness, (incidence root).ovConnected_trans
          ((incidence root).ovConnected_symm survives) reached, degree⟩
      · exact ⟨after, (incidence root).ovConnected_refl _, low⟩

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

/-- The concrete paper input supplies a degree-three atom in each actual
regularized component. This is the no-full-component input to Point 5. -/
theorem section14RegularizedData_component_has_degree_three
    (noLinks : M.data.incidence.linkCount = 0)
    (atom : (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.Atom) :
    let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
    ∃ witness : output.Atom, output.OvConnected atom witness ∧ output.degree witness = 3 := by
  apply Section14RootSegment.incidence_component_has_degree_three Root
    (Boundary).wellFormed.linePathWellFormed
    (M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom)
    (Boundary).wellFormed.parentAcyclic (Boundary).wellFormed.atomsHaveTwoTopPorts
    (Boundary).wellFormed.atomsHaveTwoBottomPorts
  apply (Boundary).data.incidence.section15_native_connected_isOvConnected
    (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.atomsHaveTwoBottomPorts
  constructor
  intro first second
  refine Quotient.inductionOn₂ first second ?_
  intro e f
  apply Quotient.sound
  apply ((Boundary).data.incidence.moleculeComponentOfEdge_eq_iff e f).mp
  exact ((Boundary).data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      (Boundary).wellFormed.linePathWellFormed _ e rfl).trans
    (((M.section14RootBoundary_connected uniqueRoot connected hasAtom _).symm.trans
      (M.section14RootBoundary_connected uniqueRoot connected hasAtom _)).trans
      ((Boundary).data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
        (Boundary).wellFormed.linePathWellFormed _ f rfl).symm)

end LabeledMolecule
end
end Boltzmann.Molecule
