module

public import Boltzmann.Molecule.Section14ClusterPieceDegrees

/-!
# The first Choice 2 cluster is C-only with one degree-three atom

The root cluster is cut at the full initial state. If it is nonempty,
its C-atoms include the endpoint of the original root ov-segment. All
initial fixed C-ports are top ports on that one segment, so the original
segment endpoint uniqueness makes this its only degree-three C-atom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere RetainedFixedTopDisintegration
noncomputable section

private theorem c_three_unique {N : RawIncidence} (root : FixedTopEdge N)
    (path : N.LinePathWellFormed) (acyclic : N.ParentAcyclic)
    (uniqueFixed : ∀ edge : N.Edge, N.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (top : N.AtomsHaveTwoTopPorts) (bottom : N.AtomsHaveTwoBottomPorts)
    {a b : N.Atom} (aC : N.atomKind a = .C) (bC : N.atomKind b = .C)
    (aThree : (Section14RootSegment.incidence root).degree a = 3)
    (bThree : (Section14RootSegment.incidence root).degree b = 3) : a = b := by
  let output := Section14RootSegment.incidence root
  have fixed (atom : N.Atom) (three : output.degree atom = 3) :
      ∃ port : N.Port, N.portAtom port = atom ∧ output.edgeForm (output.portEdge port) = .nonemptyEnd .fixed := by
    have count := output.card_fixedEdgesAtAtom_of_degree
      (Section14RootSegment.incidence_linePathWellFormed root path acyclic)
      (Section14RootSegment.incidence_parentAcyclic root acyclic) top bottom atom
    rw [three] at count
    have positive : 0 < (output.fixedEdgesAtAtom atom).card := by omega
    obtain ⟨edge, member⟩ := Finset.card_pos.mp positive
    obtain ⟨incident, form⟩ := (output.mem_fixedEdgesAtAtom _ _).mp member
    obtain ⟨port, owner, atEdge⟩ := (output.mem_edgesAtAtom _ _).mp incident
    exact ⟨port, owner, atEdge.symm ▸ form⟩
  obtain ⟨q, qa, qFixed⟩ := fixed a aThree
  obtain ⟨r, rb, rFixed⟩ := fixed b bThree
  obtain ⟨qTop, qRoot⟩ := Section14RootSegment.incidence_fixed_port_on_original_root_segment
    root path uniqueFixed q qFixed
  obtain ⟨rTop, rRoot⟩ := Section14RootSegment.incidence_fixed_port_on_original_root_segment
    root path uniqueFixed r rFixed
  have same := N.sameMaximalOvSegment_trans (N.sameMaximalOvSegment_symm qRoot) rRoot
  have equalEdge := N.eq_of_sameMaximalOvSegment_of_no_previous path
    (N.not_oSerialNext_of_collision_topPort path qTop (qa ▸ aC))
    (N.not_oSerialNext_of_collision_topPort path rTop (rb ▸ bC)) same
  have equalPort := N.port_eq_of_portEdge_of_portSide path rfl qTop equalEdge.symm rTop
  exact qa.symm.trans ((congrArg N.portAtom equalPort).trans rb)

/-- Two original C-ports on one ov-segment remain on one actual segment.
On the root segment the proved C-endpoint uniqueness puts them at the
same atom; elsewhere the already proved unchanged-segment map applies. -/
theorem regularized_c_ports_same_segment {N : RawIncidence} (root : FixedTopEdge N)
    (path : N.LinePathWellFormed) (acyclic : N.ParentAcyclic)
    (uniqueFixed : ∀ edge : N.Edge, N.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (top : N.AtomsHaveTwoTopPorts) (bottom : N.AtomsHaveTwoBottomPorts)
    (q r : N.Port) (qC : N.atomKind (N.portAtom q) = .C) (rC : N.atomKind (N.portAtom r) = .C)
    (same : N.SameMaximalOvSegment (N.portEdge q) (N.portEdge r)) :
    (Section14RootSegment.incidence root).SameMaximalOvSegment
      ((Section14RootSegment.incidence root).portEdge q) ((Section14RootSegment.incidence root).portEdge r) := by
  by_cases onRoot : N.SameMaximalOvSegment root.1.1 (N.portEdge q)
  · have qThree := Section14RootSegment.incidence_degree_three_of_port_on_original_root_segment
      root path uniqueFixed acyclic top bottom q onRoot
    have rThree := Section14RootSegment.incidence_degree_three_of_port_on_original_root_segment
      root path uniqueFixed acyclic top bottom r (onRoot.trans same)
    have atom := c_three_unique root path acyclic uniqueFixed top bottom qC rC qThree rThree
    exact Section14RootSegment.incidence_ports_same_segment_at_atom root path acyclic q r atom same
  · exact Section14RootSegment.incidence_ports_same_of_not_root root q r onRoot same

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

local notation "uniqueRoot" => And.left (And.right (And.right (And.right member)))
local notation "noLinks" => And.left (And.right (And.right member))
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot (section14_exact_T_connected member) hasAtom
local notation "Boundary" => M.section14RootBoundary uniqueRoot (section14_exact_T_connected member) hasAtom
local notation "Output" => MoleculeData.incidence (M.section14RegularizedData uniqueRoot
  (section14_exact_T_connected member) hasAtom noLinks)
local notation "rootCluster" => definition57ExactClusterOfLine M (M.section14RootLine uniqueRoot)
local notation "rootEdge" => Subtype.val (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot))

/-- The root piece is cut first, from the literal full atom state. -/
theorem root_remaining_univ : remainingAt M member rootCluster = Finset.univ := by
  ext atom
  simp only [remainingAt, Finset.mem_filter, Finset.mem_univ, true_and, rank_root, Nat.zero_le]

/-- The root cluster's assigned atom piece contains only C-atoms. -/
theorem root_piece_all_c (atom : M.data.incidence.Atom) (inside : atom ∈ piece M member rootCluster) :
    M.data.incidence.atomKind atom = .C := by
  cases kind : M.data.incidence.atomKind atom with
  | C => rfl
  | O =>
      have notC : M.data.incidence.atomKind atom ≠ .C := by rw [kind]; decide
      have owner := (Finset.mem_filter.mp inside).2
      have isRoot : oOwner M member ⟨atom, kind⟩ = rootCluster := by
        simpa only [atomOwner, dite_eq_right notC] using owner
      exact False.elim ((oOwner_fibers M member).1 ⟨atom, kind⟩ isRoot)

private theorem root_cluster_c_port (atom : M.data.incidence.CAtom)
    (owner : M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts atom = rootCluster) :
    ∃ port : M.data.incidence.Port,
      M.data.incidence.atomKind (M.data.incidence.portAtom port) = .C ∧
      M.data.incidence.SameMaximalOvSegment rootEdge (M.data.incidence.portEdge port) := by
  have rootOwner : M.data.incidence.deletedClusterOfEdge rootEdge = rootCluster :=
    definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner M _ _
      (M.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf _)
  have hasC : ∃ a ∈ M.data.incidence.segmentAtoms rootEdge, M.data.incidence.atomKind a = .C := by
    by_contra absent
    have noC : ∀ a ∈ M.data.incidence.segmentAtoms rootEdge, M.data.incidence.atomKind a ≠ .C := by
      intro a inside kind
      exact absent ⟨a, inside, kind⟩
    let q := (M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom.val).first
    have qMember := (M.data.incidence.mem_bottomPortsAt _ _).mp
      (M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom.val).first_mem
    have qOwner : M.data.incidence.deletedClusterOfEdge (M.data.incidence.portEdge q) = rootCluster := owner
    have same := same_segment_of_no_c noC (rootOwner.trans qOwner.symm)
    have inside := (M.data.incidence.mem_segmentAtoms _ _).mpr ⟨q, qMember.1, same⟩
    exact noC atom.val inside atom.property
  obtain ⟨a, inside, kind⟩ := hasC
  obtain ⟨port, pa, same⟩ := (M.data.incidence.mem_segmentAtoms _ _).mp inside
  exact ⟨port, pa ▸ kind, same⟩

private theorem root_initial_c_three (nonempty : (piece M member rootCluster).Nonempty) :
    ∃ atom : M.data.incidence.Atom, atom ∈ piece M member rootCluster ∧
      M.data.incidence.atomKind atom = .C ∧ (Output).degree atom = 3 := by
  obtain ⟨a, inside⟩ := nonempty
  have kind := root_piece_all_c M member a inside
  have owner := (piece_partition M member).2.2 ⟨a, kind⟩ rootCluster |>.mp inside
  obtain ⟨port, portC, same⟩ := root_cluster_c_port M member ⟨a, kind⟩ owner
  have boundarySame : (Boundary).data.incidence.SameMaximalOvSegment (Root).1.1
      ((Boundary).data.incidence.portEdge port) := by
    change M.data.incidence.SameMaximalOvSegment
      ((Boundary).wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine member.2.2.2.1)).1
      (M.data.incidence.portEdge port)
    rw [M.section14RootBoundary_root_top member.2.2.2.1 (section14_exact_T_connected member) hasAtom]
    exact same
  refine ⟨M.data.incidence.portAtom port, ?_, portC, ?_⟩
  · apply ((piece_partition M member).2.2 ⟨M.data.incidence.portAtom port, portC⟩ rootCluster).mpr
    have atC := M.data.incidence.deletedClusterOfCAtom_eq M.wellFormed.atomsHaveTwoBottomPorts
      ⟨M.data.incidence.portAtom port, portC⟩ ((M.data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, rfl⟩)
    have cluster := definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner M _ _
      ((M.data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment same).symm.trans
        (M.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf _))
    exact atC.symm.trans cluster
  · exact Section14RootSegment.incidence_degree_three_of_port_on_original_root_segment (Root)
      (Boundary).wellFormed.linePathWellFormed
      (M.section14RootSegment_uniqueFixed member.2.2.2.1 (section14_exact_T_connected member) hasAtom)
      (Boundary).wellFormed.parentAcyclic (Boundary).wellFormed.atomsHaveTwoTopPorts
      (Boundary).wellFormed.atomsHaveTwoBottomPorts port boundarySame

/-- A nonempty root piece has exactly one degree-three C-atom and otherwise
degree-four C-atoms, at its actual initial cut state. -/
theorem root_piece_degrees (nonempty : (piece M member rootCluster).Nonempty) :
    ∃ joining ∈ piece M member rootCluster,
      (Output).degreeIn (remainingAt M member rootCluster) joining = 3 ∧
      ∀ atom ∈ piece M member rootCluster, atom ≠ joining →
        (Output).degreeIn (remainingAt M member rootCluster) atom = 4 := by
  obtain ⟨joining, inside, isC, three⟩ := root_initial_c_three M member hasAtom nonempty
  have path := Section14RootSegment.incidence_linePathWellFormed (Root)
    (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
  have acyclic := Section14RootSegment.incidence_parentAcyclic (Root) (Boundary).wellFormed.parentAcyclic
  have degrees (atom : M.data.incidence.Atom) :
      (Output).degreeIn (remainingAt M member rootCluster) atom = (Output).degree atom := by
    rw [root_remaining_univ]
    exact (Output).degreeIn_univ_eq_degree path acyclic atom
  refine ⟨joining, inside, (degrees joining).trans three, ?_⟩
  intro atom selected different
  have kind := root_piece_all_c M member atom selected
  have alternatives := (M.section14RegularizedData_down_boundary member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1).2 atom
  rcases alternatives with low | four
  · exact False.elim (different (c_three_unique (Root) (Boundary).wellFormed.linePathWellFormed
      (Boundary).wellFormed.parentAcyclic
      (M.section14RootSegment_uniqueFixed member.2.2.2.1 (section14_exact_T_connected member) hasAtom)
      (Boundary).wellFormed.atomsHaveTwoTopPorts (Boundary).wellFormed.atomsHaveTwoBottomPorts kind isC low three))
  · exact (degrees atom).trans four

/-- The initial root piece also satisfies the literal DOWN C-bottom boundary. -/
theorem root_piece_no_c_bottom :
    (Output).NoCBottomFixedEndIn (remainingAt M member rootCluster) (piece M member rootCluster) := by
  intro port _ kind side fixed
  rw [root_remaining_univ] at fixed
  exact (M.section14RegularizedData_down_boundary member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1).1 port kind side
      (((Output).portForm_univ port).symm.trans fixed)

end
end Boltzmann.Molecule.Section14ClusterPieces
