module

public import Boltzmann.Molecule.Cutting.OvSegmentBondPortCoordinates

/-!
# Exact original port decomposition over affected maximal ov-segments

An original maximal edge class is affected precisely when its actual atom
carrier contains both a selected and an unselected atom. Its ordered
representative is obtained from the existing proved maximal-oriented/class
equivalence. The right-hand port block contains ONLY original bond ports
of affected classes. Inherited nonbond ends stay in the untouched block,
even when their maximal segment is affected.

The two inverse maps retain every literal `M.Port` identity. The unique
class of a port is proved from its original edge and the existing maximal
edge partition. Segment atom sets are NOT asserted disjoint: different
segments may share an atom, but cannot share the same original edge/port.
No cardinality identification, assumed partition, output molecule, new
incidence, or operator correspondence occurs here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.AffectedSegmentPorts

noncomputable section

variable {M : RawIncidence}

/-- The existing canonical oriented representative of the SAME edge class. -/
def canonicalOriginalSegment (hpath : M.LinePathWellFormed)
    (edgeClass : M.MaximalOvSegment) : M.OvSegment :=
  ((maximalOrientedOvSegmentEquiv hpath).symm edgeClass).val

theorem canonicalOriginalSegment_isMaximal (hpath : M.LinePathWellFormed)
    (edgeClass : M.MaximalOvSegment) :
    (canonicalOriginalSegment hpath edgeClass).IsMaximal :=
  ((maximalOrientedOvSegmentEquiv hpath).symm edgeClass).property

/-- The representative retains precisely the original maximal edge class. -/
theorem canonicalOriginalSegment_edges (hpath : M.LinePathWellFormed)
    (edgeClass : M.MaximalOvSegment) :
    (canonicalOriginalSegment hpath edgeClass).edges.toFinset = edgeClass.val :=
  maximalOrientedOvSegmentEquiv_symm_toFinset hpath edgeClass

/-- Affected means mixed membership of the actual original incident atoms. -/
def OriginalClassAffected (hpath : M.LinePathWellFormed) (selection : Finset M.Atom)
    (edgeClass : M.MaximalOvSegment) : Prop :=
  (∃ atom ∈ M.segmentAtoms (canonicalOriginalSegment hpath edgeClass).firstEdge,
    atom ∈ selection) ∧
  (∃ atom ∈ M.segmentAtoms (canonicalOriginalSegment hpath edgeClass).firstEdge,
    atom ∉ selection)

abbrev AffectedOriginalClass (hpath : M.LinePathWellFormed) (selection : Finset M.Atom) :=
  {edgeClass : M.MaximalOvSegment // OriginalClassAffected hpath selection edgeClass}

/-- The selected incident atoms needed by the local ordered block exist
because this actual class is affected, not by an extra selection premise. -/
theorem affectedClass_selected_nonempty (hpath : M.LinePathWellFormed)
    (selection : Finset M.Atom) (edgeClass : AffectedOriginalClass hpath selection) :
    (selection ∩ M.segmentAtoms (canonicalOriginalSegment hpath edgeClass.val).firstEdge).Nonempty := by
  obtain ⟨atom, incident, chosen⟩ := edgeClass.property.1
  exact ⟨atom, Finset.mem_inter.mpr ⟨chosen, incident⟩⟩

/-- The original incident atom carrier is nonempty for each affected class. -/
theorem affectedClass_atoms_nonempty (hpath : M.LinePathWellFormed)
    (selection : Finset M.Atom) (edgeClass : AffectedOriginalClass hpath selection) :
    (M.segmentAtoms (canonicalOriginalSegment hpath edgeClass.val).firstEdge).Nonempty := by
  obtain ⟨atom, incident, _⟩ := edgeClass.property.1
  exact ⟨atom, incident⟩

/-- Only original BOND ports of affected classes belong to the changed block. -/
def OriginalPortAffected (hpath : M.LinePathWellFormed) (selection : Finset M.Atom)
    (port : M.Port) : Prop :=
  M.edgeForm (M.portEdge port) = .bond ∧
    OriginalClassAffected hpath selection (M.maximalOvSegmentOf (M.portEdge port))

/-- Untouched ORIGINAL ports include every inherited nonbond-end port. -/
abbrev UntouchedOriginalPort (hpath : M.LinePathWellFormed) (selection : Finset M.Atom) :=
  {port : M.Port // ¬ OriginalPortAffected hpath selection port}

/-- Disjoint port blocks, indexed by actual maximal edge classes rather
than by possibly overlapping atom carriers. -/
abbrev AffectedOriginalPortBlocks (hpath : M.LinePathWellFormed)
    (selection : Finset M.Atom) :=
  Σ edgeClass : AffectedOriginalClass hpath selection,
    OriginalBondPort (canonicalOriginalSegment hpath edgeClass.val)

/-- The full source-port decomposition. No ports are created or removed. -/
abbrev OriginalPortDecomposition (hpath : M.LinePathWellFormed)
    (selection : Finset M.Atom) :=
  UntouchedOriginalPort hpath selection ⊕ AffectedOriginalPortBlocks hpath selection

/-- A bond port in one canonical representative has exactly that original
maximal class, by unique original edge-class membership. -/
theorem original_class_of_canonical_bond_port (hpath : M.LinePathWellFormed)
    (edgeClass : M.MaximalOvSegment)
    (port : OriginalBondPort (canonicalOriginalSegment hpath edgeClass)) :
    M.maximalOvSegmentOf (M.portEdge port.val) = edgeClass := by
  obtain ⟨bond, edgeEq⟩ := port.property
  have member : M.portEdge port.val ∈ edgeClass.val := by
    rw [edgeEq, ← canonicalOriginalSegment_edges hpath edgeClass]
    exact List.mem_toFinset.mpr
      ((mem_bondsInSegment (canonicalOriginalSegment hpath edgeClass) bond.val).mp bond.property)
  exact (M.existsUnique_maximalOvSegment (M.portEdge port.val)).unique
    (M.mem_maximalOvSegmentOf (M.portEdge port.val)) member

/-- A literal right-block port satisfies the changed-port predicate; this
fact is derived, not stored as an additional ownership certificate. -/
theorem originalPortAffected_of_block (hpath : M.LinePathWellFormed)
    (selection : Finset M.Atom) (block : AffectedOriginalPortBlocks hpath selection) :
    OriginalPortAffected hpath selection block.2.val := by
  obtain ⟨bond, edgeEq⟩ := block.2.property
  refine ⟨?_, ?_⟩
  · rw [edgeEq]
    exact bond.val.property
  · rw [original_class_of_canonical_bond_port hpath block.1.val block.2]
    exact block.1.property

/-- An affected port lies in its own original edge's canonical segment.
The constructed port value is definitionally the same literal source port. -/
def affectedPortInCanonicalSegment (hpath : M.LinePathWellFormed)
    (selection : Finset M.Atom) (port : M.Port)
    (affected : OriginalPortAffected hpath selection port) :
    OriginalBondPort
      (canonicalOriginalSegment hpath (M.maximalOvSegmentOf (M.portEdge port))) := by
  let bond : M.BondEdge := ⟨M.portEdge port, affected.1⟩
  have member : bond ∈
      (canonicalOriginalSegment hpath (M.maximalOvSegmentOf (M.portEdge port))).bondsInSegment := by
    apply (mem_bondsInSegment _ bond).mpr
    apply List.mem_toFinset.mp
    rw [canonicalOriginalSegment_edges]
    exact M.mem_maximalOvSegmentOf (M.portEdge port)
  exact ⟨port, ⟨⟨bond, member⟩, rfl⟩⟩

/-- Classification by the actual source edge and its unique maximal class. -/
def originalPortEncode (hpath : M.LinePathWellFormed) (selection : Finset M.Atom)
    (port : M.Port) : OriginalPortDecomposition hpath selection := by
  classical
  exact if affected : OriginalPortAffected hpath selection port then
    Sum.inr ⟨⟨M.maximalOvSegmentOf (M.portEdge port), affected.2⟩,
      affectedPortInCanonicalSegment hpath selection port affected⟩
  else Sum.inl ⟨port, affected⟩

/-- Decoding forgets only the block witnesses and keeps the original port. -/
def originalPortDecode (hpath : M.LinePathWellFormed) (selection : Finset M.Atom) :
    OriginalPortDecomposition hpath selection → M.Port
  | Sum.inl port => port.val
  | Sum.inr block => block.2.val

theorem originalPortDecode_encode (hpath : M.LinePathWellFormed)
    (selection : Finset M.Atom) (port : M.Port) :
    originalPortDecode hpath selection (originalPortEncode hpath selection port) = port := by
  classical
  unfold originalPortEncode
  split_ifs <;> rfl

/-- Re-encoding every independent block returns precisely that block.
The dependent class equality comes from the real maximal edge partition. -/
theorem originalPortEncode_decode (hpath : M.LinePathWellFormed)
    (selection : Finset M.Atom) (entry : OriginalPortDecomposition hpath selection) :
    originalPortEncode hpath selection (originalPortDecode hpath selection entry) = entry := by
  classical
  rcases entry with untouched | block
  · change originalPortEncode hpath selection untouched.val = Sum.inl untouched
    rw [originalPortEncode, dite_eq_right untouched.property]
  · rcases block with ⟨⟨edgeClass, classAffected⟩, ⟨port, portMember⟩⟩
    have classEq := original_class_of_canonical_bond_port hpath edgeClass ⟨port, portMember⟩
    change M.maximalOvSegmentOf (M.portEdge port) = edgeClass at classEq
    have affected : OriginalPortAffected hpath selection port :=
      originalPortAffected_of_block hpath selection
        ⟨⟨edgeClass, classAffected⟩, ⟨port, portMember⟩⟩
    change originalPortEncode hpath selection port =
      Sum.inr ⟨⟨edgeClass, classAffected⟩, ⟨port, portMember⟩⟩
    rw [originalPortEncode, dite_eq_left affected]
    subst edgeClass
    rfl

/-- Exact decomposition of ALL literal source ports, without cardinality
arguments or an assumed cover/uniqueness package. -/
def affectedSegmentPortEquiv (hpath : M.LinePathWellFormed) (selection : Finset M.Atom) :
    M.Port ≃ OriginalPortDecomposition hpath selection where
  toFun := originalPortEncode hpath selection
  invFun := originalPortDecode hpath selection
  left_inv := originalPortDecode_encode hpath selection
  right_inv := originalPortEncode_decode hpath selection

/-- The inverse of an untouched block retains its literal original port. -/
theorem affectedSegmentPortEquiv_symm_untouched (hpath : M.LinePathWellFormed)
    (selection : Finset M.Atom) (port : UntouchedOriginalPort hpath selection) :
    (affectedSegmentPortEquiv hpath selection).symm (Sum.inl port) = port.val := rfl

/-- The inverse of an affected block retains its literal original port. -/
theorem affectedSegmentPortEquiv_symm_affected (hpath : M.LinePathWellFormed)
    (selection : Finset M.Atom) (block : AffectedOriginalPortBlocks hpath selection) :
    (affectedSegmentPortEquiv hpath selection).symm (Sum.inr block) = block.2.val := rfl

/-- Atom, side, and original edge readers all survive the decomposition
exactly. The new cut incidence is deliberately not constructed here. -/
theorem affectedSegmentPortEquiv_original_readers (hpath : M.LinePathWellFormed)
    (selection : Finset M.Atom) (port : M.Port) :
    M.portAtom ((affectedSegmentPortEquiv hpath selection).symm
        (affectedSegmentPortEquiv hpath selection port)) = M.portAtom port ∧
    M.portSide ((affectedSegmentPortEquiv hpath selection).symm
        (affectedSegmentPortEquiv hpath selection port)) = M.portSide port ∧
    M.portEdge ((affectedSegmentPortEquiv hpath selection).symm
        (affectedSegmentPortEquiv hpath selection port)) = M.portEdge port := by
  have identity := (affectedSegmentPortEquiv hpath selection).symm_apply_apply port
  exact ⟨congrArg M.portAtom identity, congrArg M.portSide identity, congrArg M.portEdge identity⟩

/-- Every inherited nonbond-end port remains in the untouched summand,
even when the atom carrier of its maximal segment is mixed. -/
theorem originalPortEncode_of_nonbond (hpath : M.LinePathWellFormed)
    (selection : Finset M.Atom) (port : M.Port)
    (nonbond : M.edgeForm (M.portEdge port) ≠ .bond) :
    originalPortEncode hpath selection port =
      Sum.inl ⟨port, fun affected => nonbond affected.1⟩ := by
  classical
  rw [originalPortEncode, dite_eq_right (fun affected => nonbond affected.1)]

/-- A port whose original maximal class is unaffected remains untouched,
including original bonds in completely selected or unselected classes. -/
theorem originalPortEncode_of_class_unaffected (hpath : M.LinePathWellFormed)
    (selection : Finset M.Atom) (port : M.Port)
    (unaffected : ¬ OriginalClassAffected hpath selection
      (M.maximalOvSegmentOf (M.portEdge port))) :
    originalPortEncode hpath selection port =
      Sum.inl ⟨port, fun affected => unaffected affected.2⟩ := by
  classical
  rw [originalPortEncode, dite_eq_right (fun affected => unaffected affected.2)]

end
end Boltzmann.Molecule.RawIncidence.OvSegment.AffectedSegmentPorts
