module

public import Boltzmann.Molecule.ComponentRestrictionWellFormed
public import Boltzmann.Molecule.Definition73AllEdgePhaseAttachment

/-!
# Literal branch presentations through complete component restriction

Locked source: arXiv:2408.07818v3, Definition 3.1(1), (2), (5),
Definition 5.14, and Definition 7.3(1)--(2), equations (7.3)--(7.4),
printed pages 25--26, 49 and 64--65.

Any genuine target four-port presentation is decoded to a genuine source
presentation at the SAME inverse atom. Every displayed port is the literal
inverse retained-port value. Whole-component retention supplies every
source port at that atom, proving both exhaustive fibers rather than only
injectivity or an equal cardinality. The stored side, edge and line maps
preserve the two serial branch pairings.

The source state is pulled back using exactly the inverse retained edge
and atom maps. Incoming and outgoing phase pairs then commute literally.
There is no collision-word or dynamics premise, no C-only restriction,
no phase/port alignment hypothesis and no contact assumption. In particular
the construction applies to original mixed C/O molecule data. It does not
assert a global state equivalence, measure identity or associated integral.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionRealization

noncomputable section

variable {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)

private theorem inversePort_atom (port : target.incidence.Port) :
    source.incidence.portAtom (restriction.portEquiv.symm port).1 =
      (restriction.atomEquiv.symm (target.incidence.portAtom port)).1 := by
  have same : (restriction.portEquiv.symm port).atom =
      restriction.atomEquiv.symm (target.incidence.portAtom port) := by
    apply restriction.atomEquiv.injective
    rw [← restriction.portAtom_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg Subtype.val same

private theorem inversePort_edge (port : target.incidence.Port) :
    source.incidence.portEdge (restriction.portEquiv.symm port).1 =
      (restriction.edgeEquiv.symm (target.incidence.portEdge port)).1 := by
  have same : (restriction.portEquiv.symm port).edge =
      restriction.edgeEquiv.symm (target.incidence.portEdge port) := by
    apply restriction.edgeEquiv.injective
    rw [← restriction.portEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg Subtype.val same

private theorem inversePort_side (port : target.incidence.Port) :
    source.incidence.portSide (restriction.portEquiv.symm port).1 =
      target.incidence.portSide port := by
  exact (restriction.portSide_map (restriction.portEquiv.symm port)).symm.trans
    (congrArg target.incidence.portSide (restriction.portEquiv.apply_symm_apply port))

private theorem inverseEdge_line (edge : target.incidence.Edge) :
    source.incidence.lineOfEdge (restriction.edgeEquiv.symm edge).1 =
      (restriction.lineEquiv.symm (target.incidence.lineOfEdge edge)).1 := by
  have same : (restriction.edgeEquiv.symm edge).line restriction.sourceWellFormed =
      restriction.lineEquiv.symm (target.incidence.lineOfEdge edge) := by
    apply restriction.lineEquiv.injective
    rw [← restriction.lineOfEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg Subtype.val same

private theorem inversePort_mem_side
    (atom : target.incidence.Atom) (port : target.incidence.Port) (side : Side) :
    (restriction.portEquiv.symm port).1 ∈
        source.incidence.portsAtAtomOnSide (restriction.atomEquiv.symm atom).1 side ↔
      port ∈ target.incidence.portsAtAtomOnSide atom side := by
  rw [source.incidence.mem_portsAtAtomOnSide, target.incidence.mem_portsAtAtomOnSide,
    inversePort_atom restriction, inversePort_side restriction]
  constructor
  · rintro ⟨same, atSide⟩
    exact ⟨restriction.atomEquiv.symm.injective (Subtype.ext same), atSide⟩
  · rintro ⟨same, atSide⟩
    exact ⟨congrArg (fun a => (restriction.atomEquiv.symm a).1) same, atSide⟩

private theorem inversePort_surjective_at_atom
    (atom : target.incidence.Atom) (port : source.incidence.Port)
    (atAtom : source.incidence.portAtom port = (restriction.atomEquiv.symm atom).1) :
    ∃ targetPort : target.incidence.Port, (restriction.portEquiv.symm targetPort).1 = port := by
  let retained := ComponentRestrictionConstruction.portAtRetainedAtom components
    (restriction.atomEquiv.symm atom) port atAtom
  exact ⟨restriction.portEquiv retained,
    congrArg Subtype.val (restriction.portEquiv.symm_apply_apply retained)⟩

private theorem inversePort_serial
    (atom : target.incidence.Atom) (bottom top : target.incidence.Port)
    (serial : target.incidence.Definition73SerialPairAt atom bottom top) :
    source.incidence.Definition73SerialPairAt (restriction.atomEquiv.symm atom).1
      (restriction.portEquiv.symm bottom).1 (restriction.portEquiv.symm top).1 := by
  refine ⟨(inversePort_mem_side restriction atom bottom .bottom).mpr serial.1,
    (inversePort_mem_side restriction atom top .top).mpr serial.2.1, ?_⟩
  rw [inversePort_edge restriction bottom, inversePort_edge restriction top,
    inverseEdge_line restriction, inverseEdge_line restriction, serial.2.2]

/-- Decode ANY genuine target presentation into the original source's
four literal ports. Complete-component retention proves both exhaustive
source side fibers, and the stored line map preserves serial pairing. -/
def sourceAtomBranchPresentation {atom : target.incidence.Atom}
    (presentation : target.incidence.Definition73AtomBranchPresentation atom) :
    source.incidence.Definition73AtomBranchPresentation
      (restriction.atomEquiv.symm atom).1 where
  bottomFirst := (restriction.portEquiv.symm presentation.bottomFirst).1
  bottomSecond := (restriction.portEquiv.symm presentation.bottomSecond).1
  topFirst := (restriction.portEquiv.symm presentation.topFirst).1
  topSecond := (restriction.portEquiv.symm presentation.topSecond).1
  bottomFirst_mem := (inversePort_mem_side restriction atom presentation.bottomFirst .bottom).mpr
    presentation.bottomFirst_mem
  bottomSecond_mem := (inversePort_mem_side restriction atom presentation.bottomSecond .bottom).mpr
    presentation.bottomSecond_mem
  topFirst_mem := (inversePort_mem_side restriction atom presentation.topFirst .top).mpr
    presentation.topFirst_mem
  topSecond_mem := (inversePort_mem_side restriction atom presentation.topSecond .top).mpr
    presentation.topSecond_mem
  bottomFirst_ne_second same :=
    presentation.bottomFirst_ne_second (restriction.portEquiv.symm.injective (Subtype.ext same))
  topFirst_ne_second same :=
    presentation.topFirst_ne_second (restriction.portEquiv.symm.injective (Subtype.ext same))
  first_serial := inversePort_serial restriction atom _ _ presentation.first_serial
  second_serial := inversePort_serial restriction atom _ _ presentation.second_serial
  bottom_exhaustive port member := by
    obtain ⟨targetPort, equal⟩ := inversePort_surjective_at_atom restriction atom port
      ((source.incidence.mem_bottomPortsAt _ _).mp member).1
    have targetMember := (inversePort_mem_side restriction atom targetPort .bottom).mp
      (equal.symm ▸ member)
    rcases presentation.bottom_exhaustive targetPort targetMember with first | second
    · exact Or.inl (equal.symm.trans
        (congrArg (fun p => (restriction.portEquiv.symm p).1) first))
    · exact Or.inr (equal.symm.trans
        (congrArg (fun p => (restriction.portEquiv.symm p).1) second))
  top_exhaustive port member := by
    obtain ⟨targetPort, equal⟩ := inversePort_surjective_at_atom restriction atom port
      ((source.incidence.mem_topPortsAt _ _).mp member).1
    have targetMember := (inversePort_mem_side restriction atom targetPort .top).mp
      (equal.symm ▸ member)
    rcases presentation.top_exhaustive targetPort targetMember with first | second
    · exact Or.inl (equal.symm.trans
        (congrArg (fun p => (restriction.portEquiv.symm p).1) first))
    · exact Or.inr (equal.symm.trans
        (congrArg (fun p => (restriction.portEquiv.symm p).1) second))

/-- Restrict an arbitrary original all-edge/real-time state by the
literal inverse retained-edge and retained-atom values. This is a pullback,
not an equivalence with the larger source state carrier. -/
def pullbackAllEdgeRealAssociatedState {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    Definition73AllEdgeRealAssociatedVariables d target.incidence :=
  (fun edge => state.1 (restriction.edgeEquiv.symm edge).1,
    fun atom => state.2 (restriction.atomEquiv.symm atom).1)

/-- Both incoming phase coordinates are read from exactly the same
original source edges after decoding the complete target presentation. -/
theorem sourceAtomBranchPresentation_incomingPhasePair {d : ℕ}
    {atom : target.incidence.Atom}
    (presentation : target.incidence.Definition73AtomBranchPresentation atom)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    (restriction.sourceAtomBranchPresentation presentation).incomingPhasePair state.1 =
      presentation.incomingPhasePair (restriction.pullbackAllEdgeRealAssociatedState state).1 := by
  change (state.1 (source.incidence.portEdge
      (restriction.portEquiv.symm presentation.bottomFirst).1),
    state.1 (source.incidence.portEdge
      (restriction.portEquiv.symm presentation.bottomSecond).1)) = _
  rw [inversePort_edge restriction presentation.bottomFirst,
    inversePort_edge restriction presentation.bottomSecond]
  rfl

/-- Both outgoing phase coordinates retain their actual serial partners
under the same inverse edge decoder, for C and O atoms alike. -/
theorem sourceAtomBranchPresentation_outgoingPhasePair {d : ℕ}
    {atom : target.incidence.Atom}
    (presentation : target.incidence.Definition73AtomBranchPresentation atom)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    (restriction.sourceAtomBranchPresentation presentation).outgoingPhasePair state.1 =
      presentation.outgoingPhasePair (restriction.pullbackAllEdgeRealAssociatedState state).1 := by
  change (state.1 (source.incidence.portEdge
      (restriction.portEquiv.symm presentation.topFirst).1),
    state.1 (source.incidence.portEdge
      (restriction.portEquiv.symm presentation.topSecond).1)) = _
  rw [inversePort_edge restriction presentation.topFirst,
    inversePort_edge restriction presentation.topSecond]
  rfl

end

end Boltzmann.Molecule.ComponentRestrictionRealization
