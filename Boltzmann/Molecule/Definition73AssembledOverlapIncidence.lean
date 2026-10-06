module

public import Boltzmann.Molecule.Definition73AssembledGeneralAssociatedEvents
public import Boltzmann.Molecule.DeletedClusterGraphComponents

/-!
# Exact original incidence of the constructed overlap pair

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.7(3),
3.8--3.9, equation (7.4) and Remark 7.4(1), printed pages 26--28
and 64--65. The two actual bottom-port owners determine the unordered
particle pair used by the constructed overlap event. For either temporal
side, membership in that pair is exactly ownership of an original edge
incident to the same atom. Top ownership uses the original serial pairs;
the converse uses actual port exhaustivity, not supplied alignment.

The structural statement needs no contact or kind hypothesis. Its physical
consumer reads the actual C881 overlap embedding, whose overlap geometry,
normal and continuous velocities were already constructed by C878. It
retains the complete regular-state, whole-domain and injective-time inputs
of that actual event construction. No new overlap witness is assumed.

Membership refers only to this specified unordered pair. Incidental
overlaps of other pairs at the same time are not excluded. Temporal side
approach and the general maximal-segment/piece equivalence remain separate;
this is not a full associated reduction or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The actual presentation's unordered pair consists exactly of owners
of original edges on either specified side of that atom. -/
theorem mem_definition73PresentationPair_iff_incidence
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (labels : NormalizedLineLabeling M) {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (line : M.Line) (side : Side) :
    labels line ∈ Sym2.mk
        (labels (M.lineOfEdge (M.portEdge presentation.bottomFirst)))
        (labels (M.lineOfEdge (M.portEdge presentation.bottomSecond))) ↔
      ∃ edge : M.Edge, M.EdgeAtAtomOnSide atom side edge ∧ M.lineOfEdge edge = line := by
  rw [Sym2.mem_iff]
  constructor
  · rintro (first | second)
    · have owner := (labels.injective first).symm
      cases side with
      | bottom =>
          exact ⟨M.portEdge presentation.bottomFirst,
            RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomFirst_mem, owner⟩
      | top =>
          refine ⟨M.portEdge presentation.topFirst, ?_,
            presentation.first_serial.2.2.symm.trans owner⟩
          rw [M.edgeAtAtomOnSide_iff]
          exact ⟨presentation.topFirst,
            ((M.mem_topPortsAt atom _).mp presentation.topFirst_mem).1,
            ((M.mem_topPortsAt atom _).mp presentation.topFirst_mem).2, rfl⟩
    · have owner := (labels.injective second).symm
      cases side with
      | bottom =>
          exact ⟨M.portEdge presentation.bottomSecond,
            RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomSecond_mem, owner⟩
      | top =>
          refine ⟨M.portEdge presentation.topSecond, ?_,
            presentation.second_serial.2.2.symm.trans owner⟩
          rw [M.edgeAtAtomOnSide_iff]
          exact ⟨presentation.topSecond,
            ((M.mem_topPortsAt atom _).mp presentation.topSecond_mem).1,
            ((M.mem_topPortsAt atom _).mp presentation.topSecond_mem).2, rfl⟩
  · rintro ⟨edge, incidence, owner⟩
    have bottom : ∃ lower : M.Edge,
        M.EdgeAtAtomOnSide atom .bottom lower ∧ M.lineOfEdge lower = line := by
      cases side with
      | bottom => exact ⟨edge, incidence, owner⟩
      | top =>
          obtain ⟨lower, serial⟩ := hpath.exists_serialAt_of_top_incidence incidence
          exact ⟨lower, serial.1, serial.2.2.trans owner⟩
    obtain ⟨lower, incidence, owner⟩ := bottom
    obtain ⟨port, hatom, hside, hedge⟩ :=
      (M.edgeAtAtomOnSide_iff atom .bottom lower).mp incidence
    have hport : port ∈ M.bottomPortsAt atom :=
      (M.mem_bottomPortsAt atom port).mpr ⟨hatom, hside⟩
    have portOwner : M.lineOfEdge (M.portEdge port) = line := by
      rw [hedge]
      exact owner
    rcases presentation.bottom_exhaustive port hport with first | second
    · left
      rw [first] at portOwner
      exact congrArg labels portOwner.symm
    · right
      rw [second] at portOwner
      exact congrArg labels portOwner.symm

/-- Membership in the actual constructed O-event's unordered pair is
equivalent to the original molecular incidence, on either temporal side.
The event is the existing genuine overlap embedding, not an arbitrary
overlap sharing its time. -/
theorem mem_definition73AssembledGeneralOverlap_pair_iff_incidence
    {data : MoleculeData} {d : ℕ} (hpath : data.incidence.LinePathWellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (hinjective : Function.Injective state.2)
    (atom : data.incidence.OverlapAtom) (line : data.incidence.Line) (side : Side) :
    labels line ∈
        ((hpath.definition73AssembledGeneralAssociatedAtomEvents labels presentations tau
          hepsilon state hregular hD hinjective).overlapEmbedding atom).pair ↔
      ∃ edge : data.incidence.Edge,
        data.incidence.EdgeAtAtomOnSide atom.1 side edge ∧
          data.incidence.lineOfEdge edge = line := by
  change labels line ∈ Sym2.mk
      (labels (data.incidence.lineOfEdge
        (data.incidence.portEdge (presentations atom.1).bottomFirst)))
      (labels (data.incidence.lineOfEdge
        (data.incidence.portEdge (presentations atom.1).bottomSecond))) ↔ _
  exact hpath.mem_definition73PresentationPair_iff_incidence
    labels (presentations atom.1) line side

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
