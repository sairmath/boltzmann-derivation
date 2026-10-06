module

public import Boltzmann.Molecule.Section14JoiningBranches
public import Boltzmann.Molecule.Section14EarlierClusterSegments
public import Boltzmann.Molecule.Section14RootUncutSegments

/-!
# The unique joining O-atom has degree three at its actual cut state

The current-cluster branch retains its nonfixed initial forms. The earlier
branch either carries an initial root fixed end or has an actual removed
atom. It contributes one fixed port, and regularity excludes two fixed
ports on this same serial branch. Thus the joining O-atom has degree three.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere
noncomputable section

private theorem fixed_same_segment_eq (N : RawIncidence) (path : N.LinePathWellFormed)
    (acyclic : N.ParentAcyclic) (regular : N.IsRegular) {S : Finset N.Atom} {a : N.Atom}
    (alive : a ∈ S) (kind : N.atomKind a = .O) {q r : N.Port}
    (qa : N.portAtom q = a) (ra : N.portAtom r = a)
    (qFixed : N.portForm S q = .nonemptyEnd .fixed)
    (rFixed : N.portForm S r = .nonemptyEnd .fixed)
    (same : N.SameMaximalOvSegment (N.portEdge q) (N.portEdge r)) : q = r := by
  have line := N.lineOfEdge_eq_of_sameMaximalOvSegment same
  by_cases side : N.portSide q = N.portSide r
  · exact N.port_eq_of_same_atom_side_line path acyclic (qa.trans ra.symm) side line
  · obtain ⟨other, serial, free⟩ := N.isRegularIn path regular S q (qa ▸ alive) (qa ▸ kind) qFixed
    have equal : other = r := N.port_eq_of_same_atom_side_line path acyclic
      (serial.1.symm.trans (qa.trans ra.symm))
      (Side.eq_of_ne_of_ne serial.2.1 side) (serial.2.2.symm.trans line)
    rw [equal, rFixed] at free
    cases free

private theorem fixed_port_of_three (N : RawIncidence) (path : N.LinePathWellFormed)
    (acyclic : N.ParentAcyclic) (top : N.AtomsHaveTwoTopPorts) (bottom : N.AtomsHaveTwoBottomPorts)
    {atom : N.Atom} (three : N.degree atom = 3) :
    ∃ port : N.Port, N.portAtom port = atom ∧ N.portForm Finset.univ port = .nonemptyEnd .fixed := by
  have total := N.degreeIn_add_card_fixedPortsIn top bottom Finset.univ atom
  rw [N.degreeIn_univ_eq_degree path acyclic, three] at total
  have positive : 0 < (N.fixedPortsIn Finset.univ atom).card := by omega
  obtain ⟨port, member⟩ := Finset.card_pos.mp positive
  exact ⟨port, (N.mem_fixedPortsIn _ _ _).mp member⟩

private theorem degree_three_of_one_fixed_segment (N : RawIncidence) (path : N.LinePathWellFormed)
    (acyclic : N.ParentAcyclic) (regular : N.IsRegular)
    (top : N.AtomsHaveTwoTopPorts) (bottom : N.AtomsHaveTwoBottomPorts)
    {S : Finset N.Atom} {atom : N.Atom} (alive : atom ∈ S) (kind : N.atomKind atom = .O)
    (hasFixed : ∃ port : N.Port, N.portAtom port = atom ∧ N.portForm S port = .nonemptyEnd .fixed)
    (same : ∀ q r : N.Port, N.portAtom q = atom → N.portAtom r = atom →
      N.portForm S q = .nonemptyEnd .fixed → N.portForm S r = .nonemptyEnd .fixed →
      N.SameMaximalOvSegment (N.portEdge q) (N.portEdge r)) : N.degreeIn S atom = 3 := by
  obtain ⟨fixedPort, fixedAtom, fixed⟩ := hasFixed
  have card : (N.fixedPortsIn S atom).card = 1 := by
    apply Finset.card_eq_one.mpr
    refine ⟨fixedPort, ?_⟩
    ext port
    rw [N.mem_fixedPortsIn, Finset.mem_singleton]
    constructor
    · rintro ⟨atAtom, fixedHere⟩
      exact fixed_same_segment_eq N path acyclic regular alive kind atAtom fixedAtom fixedHere fixed
        (same port fixedPort atAtom fixedAtom fixedHere fixed)
    · rintro rfl; exact ⟨fixedAtom, fixed⟩
  have total := N.degreeIn_add_card_fixedPortsIn top bottom S atom
  rw [card] at total
  omega

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

local notation "uniqueRoot" => And.left (And.right (And.right (And.right member)))
local notation "noLinks" => And.left (And.right (And.right member))
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot (section14_exact_T_connected member) hasAtom
local notation "Boundary" => M.section14RootBoundary uniqueRoot (section14_exact_T_connected member) hasAtom
local notation "Output" => MoleculeData.incidence (M.section14RegularizedData uniqueRoot
  (section14_exact_T_connected member) hasAtom noLinks)

private theorem boundary_segment_intact_original {S : Finset M.data.incidence.Atom}
    (port : M.data.incidence.Port)
    (intact : (Boundary).data.incidence.SegmentIntact S ((Boundary).data.incidence.portEdge port)) :
    M.data.incidence.SegmentIntact S (M.data.incidence.portEdge port) := by
  intro atom inside
  obtain ⟨q, owner, same⟩ := (M.data.incidence.mem_segmentAtoms _ atom).mp inside
  exact intact (((Boundary).data.incidence.mem_segmentAtoms _ atom).mpr ⟨q, owner, same⟩)

private theorem earlier_original_port_broken (current : M.data.incidence.DeletedCluster)
    (port : M.data.incidence.Port)
    (earlier : rank M member (M.data.incidence.deletedClusterOfEdge (M.data.incidence.portEdge port)) <
      rank M member current)
    (outside : ¬ (Boundary).data.incidence.SameMaximalOvSegment (Root).1.1
      ((Boundary).data.incidence.portEdge port)) :
    ¬ M.data.incidence.SegmentIntact (remainingAt M member current) (M.data.incidence.portEdge port) := by
  rcases earlier_segment_removed_or_root M member current (M.data.incidence.portEdge port) earlier with
    rootSegment | ⟨atom, inside, removed⟩
  · apply False.elim
    apply outside
    change M.data.incidence.SameMaximalOvSegment
      ((Boundary).wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine member.2.2.2.1)).1
      (M.data.incidence.portEdge port)
    rw [M.section14RootBoundary_root_top member.2.2.2.1 (section14_exact_T_connected member) hasAtom]
    exact rootSegment
  · exact fun intact => removed (intact inside)

private theorem earlier_port_broken (current : M.data.incidence.DeletedCluster)
    (port : M.data.incidence.Port)
    (earlier : rank M member (M.data.incidence.deletedClusterOfEdge (M.data.incidence.portEdge port)) <
      rank M member current)
    (outside : ¬ (Boundary).data.incidence.SameMaximalOvSegment (Root).1.1
      ((Boundary).data.incidence.portEdge port)) :
    ¬ (Output).SegmentIntact (remainingAt M member current) ((Output).portEdge port) := by
  intro intact
  have boundary := (Section14RootSegment.incidence_port_segmentIntact_iff_of_not_root
    (Root) port outside).mp intact
  exact earlier_original_port_broken M member hasAtom current port earlier outside
    (boundary_segment_intact_original M member hasAtom port boundary)

private theorem joining_child_nonfixed (atom : M.data.incidence.OAtom)
    (child : M.data.incidence.Port)
    (childCluster : M.data.incidence.deletedClusterOfEdge (M.data.incidence.portEdge child) = oOwner M member atom)
    (port : M.data.incidence.Port)
    (same : M.data.incidence.SameMaximalOvSegment (M.data.incidence.portEdge child)
      (M.data.incidence.portEdge port)) :
    (Output).portForm (remainingAt M member (oOwner M member atom)) port ≠ .nonemptyEnd .fixed := by
  have cluster := M.data.incidence.deletedClusterOfEdge_eq_of_lineOfEdge_eq
    M.wellFormed.linePathWellFormed (M.data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment same)
  have portCluster := cluster.symm.trans childCluster
  rw [regularized_cluster_port_form M member hasAtom _ port portCluster]
  intro fixed
  exact (oOwner_fibers M member).1 atom
    (portCluster.symm.trans (initial_fixed_port_root_cluster M member hasAtom port fixed))

private theorem joining_has_fixed (atom : M.data.incidence.OAtom)
    (prior : M.data.incidence.Port) (priorAtom : M.data.incidence.portAtom prior = atom.val)
    (priorSide : M.data.incidence.portSide prior = .bottom)
    (priorRank : rank M member (M.data.incidence.deletedClusterOfEdge (M.data.incidence.portEdge prior)) <
      rank M member (oOwner M member atom))
    (alive : atom.val ∈ remainingAt M member (oOwner M member atom)) :
    ∃ port : M.data.incidence.Port, M.data.incidence.portAtom port = atom.val ∧
      (Output).portForm (remainingAt M member (oOwner M member atom)) port = .nonemptyEnd .fixed := by
  let S := remainingAt M member (oOwner M member atom)
  have path := Section14RootSegment.incidence_linePathWellFormed (Root)
    (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
  have acyclic := Section14RootSegment.incidence_parentAcyclic (Root) (Boundary).wellFormed.parentAcyclic
  have uniqueFixed := M.section14RootSegment_uniqueFixed member.2.2.2.1
    (section14_exact_T_connected member) hasAtom
  have regular := Section14RootSegment.incidence_isRegular (Root) (Boundary).wellFormed.linePathWellFormed uniqueFixed
  by_cases rootBranch : (Boundary).data.incidence.SameMaximalOvSegment (Root).1.1
      ((Boundary).data.incidence.portEdge prior)
  · have three := Section14RootSegment.incidence_degree_three_of_port_on_original_root_segment
      (Root) (Boundary).wellFormed.linePathWellFormed uniqueFixed (Boundary).wellFormed.parentAcyclic
      (Boundary).wellFormed.atomsHaveTwoTopPorts (Boundary).wellFormed.atomsHaveTwoBottomPorts prior rootBranch
    change (Output).degree (M.data.incidence.portAtom prior) = 3 at three
    rw [priorAtom] at three
    obtain ⟨port, atAtom, fixed⟩ := fixed_port_of_three (Output) path acyclic
      (Boundary).wellFormed.atomsHaveTwoTopPorts (Boundary).wellFormed.atomsHaveTwoBottomPorts three
    exact ⟨port, atAtom, (Output).portForm_fixed_mono path regular (Finset.subset_univ S)
      (atAtom ▸ alive) fixed⟩
  · refine ⟨prior, priorAtom, (Output).portForm_of_broken_oAtom_bottom
      (earlier_port_broken M member hasAtom _ prior priorRank rootBranch) ?_ priorSide⟩
    change M.data.incidence.atomKind (M.data.incidence.portAtom prior) = .O
    rw [priorAtom]; exact atom.property

private theorem joining_fixed_ports_same (atom : M.data.incidence.OAtom)
    (child prior : M.data.incidence.Port)
    (childCluster : M.data.incidence.deletedClusterOfEdge (M.data.incidence.portEdge child) = oOwner M member atom)
    (covers : ∀ port : M.data.incidence.Port, M.data.incidence.portAtom port = atom.val →
      M.data.incidence.SameMaximalOvSegment (M.data.incidence.portEdge child) (M.data.incidence.portEdge port) ∨
      M.data.incidence.SameMaximalOvSegment (M.data.incidence.portEdge prior) (M.data.incidence.portEdge port))
    (q r : M.data.incidence.Port) (qa : M.data.incidence.portAtom q = atom.val)
    (ra : M.data.incidence.portAtom r = atom.val)
    (qFixed : (Output).portForm (remainingAt M member (oOwner M member atom)) q = .nonemptyEnd .fixed)
    (rFixed : (Output).portForm (remainingAt M member (oOwner M member atom)) r = .nonemptyEnd .fixed) :
    (Output).SameMaximalOvSegment ((Output).portEdge q) ((Output).portEdge r) := by
  let S := remainingAt M member (oOwner M member atom)
  have childNonfixed := joining_child_nonfixed M member hasAtom atom child childCluster
  have earlierBranch (port : M.data.incidence.Port) (atAtom : M.data.incidence.portAtom port = atom.val)
      (fixed : (Output).portForm S port = .nonemptyEnd .fixed) :
      M.data.incidence.SameMaximalOvSegment (M.data.incidence.portEdge prior)
        (M.data.incidence.portEdge port) := by
    rcases covers port atAtom with same | same
    · exact False.elim (childNonfixed port same fixed)
    · exact same
  have original := M.data.incidence.sameMaximalOvSegment_trans
    (M.data.incidence.sameMaximalOvSegment_symm (earlierBranch q qa qFixed))
    (earlierBranch r ra rFixed)
  exact Section14RootSegment.incidence_ports_same_segment_at_atom (Root)
    (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic q r
    (qa.trans ra.symm) original

/-- At its actual Choice 2 remaining state, the unique joining O-atom has
exactly one fixed port and therefore degree three. The state, removed
witness and original-root case are all produced from exact-T membership. -/
theorem joining_o_degree_three (atom : M.data.incidence.OAtom) :
    (Output).degreeIn (remainingAt M member (oOwner M member atom)) atom.val = 3 := by
  let S := remainingAt M member (oOwner M member atom)
  have path := Section14RootSegment.incidence_linePathWellFormed (Root)
    (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
  have acyclic := Section14RootSegment.incidence_parentAcyclic (Root) (Boundary).wellFormed.parentAcyclic
  have uniqueFixed := M.section14RootSegment_uniqueFixed member.2.2.2.1
    (section14_exact_T_connected member) hasAtom
  have regular := Section14RootSegment.incidence_isRegular (Root) (Boundary).wellFormed.linePathWellFormed uniqueFixed
  have notC : M.data.incidence.atomKind atom.val ≠ .C := by rw [atom.property]; decide
  have owner : atomOwner M member atom.val = oOwner M member atom := by
    simp only [atomOwner, dite_eq_right notC]
  have alive : atom.val ∈ S := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by rw [owner]⟩
  obtain ⟨child, prior, childAtom, priorAtom, _childSide, priorSide, childCluster, priorRank, covers⟩ :=
    joining_branch_ports M member atom
  exact degree_three_of_one_fixed_segment (Output) path acyclic regular
    (Boundary).wellFormed.atomsHaveTwoTopPorts (Boundary).wellFormed.atomsHaveTwoBottomPorts alive atom.property
    (joining_has_fixed M member hasAtom atom prior priorAtom priorSide priorRank alive)
    (joining_fixed_ports_same M member hasAtom atom child prior childCluster covers)

end
end Boltzmann.Molecule.Section14ClusterPieces
