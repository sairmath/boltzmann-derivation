module

public import Boltzmann.Molecule.Section14ActualChildTreeClass
public import Boltzmann.Molecule.Cutting.SegmentLinear

/-! # Definition 14.1: intrinsic serial branch order at the original root -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical
noncomputable section

private def swapPresentation {M : RawIncidence} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) : M.Definition73AtomBranchPresentation atom where
  bottomFirst := p.bottomSecond
  bottomSecond := p.bottomFirst
  topFirst := p.topSecond
  topSecond := p.topFirst
  bottomFirst_mem := p.bottomSecond_mem
  bottomSecond_mem := p.bottomFirst_mem
  topFirst_mem := p.topSecond_mem
  topSecond_mem := p.topFirst_mem
  bottomFirst_ne_second := p.bottomFirst_ne_second.symm
  topFirst_ne_second := p.topFirst_ne_second.symm
  first_serial := p.second_serial
  second_serial := p.first_serial
  bottom_exhaustive := fun port member => (p.bottom_exhaustive port member).symm
  top_exhaustive := fun port member => (p.top_exhaustive port member).symm

private theorem presentation_eq_of_direct {M : RawIncidence} {atom : M.Atom}
    (first second : M.Definition73AtomBranchPresentation atom)
    (same : first.Direct second) : first = second := by
  cases first
  cases second
  rcases same with ⟨rfl, rfl, rfl, rfl⟩
  rfl

variable {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)

local notation "R" => M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom
local notation "rootEnd" => Subtype.val (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine tree.uniqueRoot))

private theorem rootPresentation_exists :
    ∃ p : M.data.incidence.Definition73AtomBranchPresentation (R), M.data.incidence.portEdge p.topFirst = (rootEnd) := by
  let p := Classical.choice (RawIncidence.Definition73AtomBranchPresentation.nonempty M.data.incidence
    M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoBottomPorts (R))
  obtain ⟨port, member, attached⟩ := (M.section14RootAtom_spec tree.uniqueRoot tree.connected tree.hasAtom).1
  rcases p.top_exhaustive port member with first | second
  · exact ⟨p, (congrArg M.data.incidence.portEdge first).symm.trans attached⟩
  · exact ⟨swapPresentation p, (congrArg M.data.incidence.portEdge second).symm.trans attached⟩

/-- The root's first serial branch is the one through the original root
particle. This order is intrinsic and introduces no extra quotient marking. -/
def rootPresentation : M.data.incidence.Definition73AtomBranchPresentation (R) :=
  Classical.choose (rootPresentation_exists tree)

/-- The first top port is exactly the original fixed root top end. -/
theorem rootPresentation_topFirst : M.data.incidence.portEdge tree.rootPresentation.topFirst = (rootEnd) :=
  Classical.choose_spec (rootPresentation_exists tree)

/-- The original root top end uniquely determines this branch order;
there is no remaining arbitrary direct/swap choice. -/
theorem rootPresentation_unique (p : M.data.incidence.Definition73AtomBranchPresentation (R))
    (anchored : M.data.incidence.portEdge p.topFirst = (rootEnd)) : p = tree.rootPresentation := by
  let q := tree.rootPresentation
  rcases p.direct_or_simultaneouslySwapped M.wellFormed.linePathWellFormed q with direct | swapped
  · exact presentation_eq_of_direct p q direct
  · have secondRoot : M.data.incidence.portEdge p.topSecond = (rootEnd) :=
      (congrArg M.data.incidence.portEdge swapped.2.2.2).trans tree.rootPresentation_topFirst
    have firstMember := (M.data.incidence.mem_topPortsAt (R) p.topFirst).mp p.topFirst_mem
    have secondMember := (M.data.incidence.mem_topPortsAt (R) p.topSecond).mp p.topSecond_mem
    exact False.elim (p.topFirst_ne_second (M.data.incidence.port_eq_of_same_atom_side_line
      M.wellFormed.linePathWellFormed M.wellFormed.parentAcyclic
      (firstMember.1.trans secondMember.1.symm) (firstMember.2.trans secondMember.2.symm)
      (congrArg M.data.incidence.lineOfEdge (anchored.trans secondRoot.symm))))

end
end Boltzmann.Molecule.Section14DescendantTree
