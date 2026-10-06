module

public import Boltzmann.HardSphere.Remark513Equation532BoundedSingleLayerNormalizedFiniteCode
public import Mathlib.Data.Sym.Card

/-!
# Fixed-count raw-carrier reduction for Remark 5.13

This module isolates the sole raw-count input still needed by the
fixed-particle-count finite-code theorem: a uniform bound for the number of
retained collision atoms.  The other raw counts follow from exact source
conditions and well-formed incidence:

* the Definition-5.7 deleted-cluster forest bounds overlap atoms by particle
  lines;
* collision and overlap atoms partition the atom carrier;
* every atom has four ports;
* every edge is encoded by an incident port or, for a port-free empty end,
  by its particle line; and
* every initial link is encoded injectively by an unordered pair of line
  bottom ends.

No collision-atom estimate is asserted or constructed here.  In particular,
the final premise is a sufficient uniform bound, not a theorem of the paper.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private theorem atomCount_eq_collisionAtoms_card_add_overlapAtoms_card
    (M : RawIncidence) :
    M.atomCount = M.collisionAtoms.card + M.overlapAtoms.card := by
  have disjoint : Disjoint M.collisionAtoms M.overlapAtoms := by
    refine Finset.disjoint_left.mpr ?_
    intro atom collision overlap
    simp only [RawIncidence.mem_collisionAtoms] at collision
    simp only [RawIncidence.mem_overlapAtoms] at overlap
    rw [collision] at overlap
    contradiction
  rw [← M.card_atomFinset, ← M.atomKind_partition,
    Finset.card_union_of_disjoint disjoint]

private theorem portCount_eq_four_mul_atomCount (M : LabeledMolecule) :
    M.data.incidence.portCount = 4 * M.data.incidence.atomCount := by
  let raw := M.data.incidence
  have fiberCard (atom : raw.Atom) :
      Fintype.card {port : raw.Port // raw.portAtom port = atom} = 4 := by
    rw [Fintype.card_subtype]
    change (raw.portsAtAtom atom).card = 4
    rw [← raw.topPortsAt_union_bottomPortsAt atom,
      Finset.card_union_of_disjoint
        (raw.disjoint_topPortsAt_bottomPortsAt atom),
      M.wellFormed.atomsHaveTwoTopPorts atom,
      M.wellFormed.atomsHaveTwoBottomPorts atom]
  calc
    raw.portCount = Fintype.card raw.Port := Identity.card.symm
    _ = Fintype.card (Σ atom : raw.Atom,
          {port : raw.Port // raw.portAtom port = atom}) :=
      (Fintype.card_congr (Equiv.sigmaFiberEquiv raw.portAtom)).symm
    _ = ∑ atom : raw.Atom,
          Fintype.card {port : raw.Port // raw.portAtom port = atom} :=
      Fintype.card_sigma
    _ = ∑ _atom : raw.Atom, 4 := by
      exact Finset.sum_congr rfl fun atom _ ↦ fiberCard atom
    _ = Fintype.card raw.Atom * 4 := by simp
    _ = raw.atomCount * 4 := by rw [Identity.card]
    _ = 4 * raw.atomCount := Nat.mul_comm _ _

private theorem edgeForm_eq_emptyEnd_of_portsOfEdge_eq_empty
    (M : LabeledMolecule) (edge : M.data.incidence.Edge)
    (empty : M.data.incidence.portsOfEdge edge = ∅) :
    M.data.incidence.edgeForm edge = .emptyEnd := by
  cases form : M.data.incidence.edgeForm edge with
  | bond =>
      have card := M.wellFormed.bondsHaveTwoPorts edge form
      rw [empty] at card
      simp at card
  | nonemptyEnd status =>
      have card := M.wellFormed.nonemptyEndsHaveOnePort edge status form
      rw [empty] at card
      simp at card
  | emptyEnd => rfl

private noncomputable def edgeToPortOrLine (M : LabeledMolecule) :
    M.data.incidence.Edge →
      M.data.incidence.Port ⊕ M.data.incidence.Line :=
  fun edge ↦
    if nonempty : (M.data.incidence.portsOfEdge edge).Nonempty then
      Sum.inl (Classical.choose nonempty)
    else
      Sum.inr (M.data.incidence.lineOfEdge edge)

private theorem edgeToPortOrLine_injective (M : LabeledMolecule) :
    Function.Injective (edgeToPortOrLine M) := by
  intro first second equal
  by_cases firstNonempty :
      (M.data.incidence.portsOfEdge first).Nonempty
  · by_cases secondNonempty :
        (M.data.incidence.portsOfEdge second).Nonempty
    · have portEqual : Classical.choose firstNonempty =
          Classical.choose secondNonempty := by
        simpa [edgeToPortOrLine, firstNonempty, secondNonempty] using equal
      have firstOwner := (M.data.incidence.mem_portsOfEdge first
        (Classical.choose firstNonempty)).1
          (Classical.choose_spec firstNonempty)
      have secondOwner := (M.data.incidence.mem_portsOfEdge second
        (Classical.choose secondNonempty)).1
          (Classical.choose_spec secondNonempty)
      exact firstOwner.symm.trans (portEqual ▸ secondOwner)
    · simp [edgeToPortOrLine, firstNonempty, secondNonempty] at equal
  · by_cases secondNonempty :
        (M.data.incidence.portsOfEdge second).Nonempty
    · simp [edgeToPortOrLine, firstNonempty, secondNonempty] at equal
    · have lineEqual : M.data.incidence.lineOfEdge first =
          M.data.incidence.lineOfEdge second := by
        simpa [edgeToPortOrLine, firstNonempty, secondNonempty] using equal
      have firstEmpty : M.data.incidence.portsOfEdge first = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp firstNonempty
      have secondEmpty : M.data.incidence.portsOfEdge second = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp secondNonempty
      let firstEnd : M.data.incidence.BottomEnd :=
        ⟨first, M.data.incidence.emptyEnd_mem_bottomEndEdges
          (edgeForm_eq_emptyEnd_of_portsOfEdge_eq_empty M first firstEmpty)⟩
      let secondEnd : M.data.incidence.BottomEnd :=
        ⟨second, M.data.incidence.emptyEnd_mem_bottomEndEdges
          (edgeForm_eq_emptyEnd_of_portsOfEdge_eq_empty M second secondEmpty)⟩
      calc
        first = (M.wellFormed.lineEndWellFormed.bottomEndOf
            (M.data.incidence.lineOfEdge first)).1 := by
          exact congrArg Subtype.val
            (M.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge
              firstEnd).symm
        _ = (M.wellFormed.lineEndWellFormed.bottomEndOf
            (M.data.incidence.lineOfEdge second)).1 := by rw [lineEqual]
        _ = second := by
          exact congrArg Subtype.val
            (M.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge secondEnd)

private theorem edgeCount_le_portCount_add_lineCount (M : LabeledMolecule) :
    M.data.incidence.edgeCount ≤
      M.data.incidence.portCount + M.data.incidence.lineCount := by
  simpa only [Identity.card, Fintype.card_sum] using
    Fintype.card_le_of_injective (edgeToPortOrLine M)
      (edgeToPortOrLine_injective M)

private theorem linkCount_le_choose_lineCount_add_one_two
    (M : LabeledMolecule) :
    M.data.incidence.linkCount ≤
      Nat.choose (M.data.incidence.lineCount + 1) 2 := by
  let raw := M.data.incidence
  letI : Fintype raw.BottomEnd := Fintype.ofFinite _
  have bottomEndCard : Fintype.card raw.BottomEnd = raw.lineCount := by
    calc
      Fintype.card raw.BottomEnd = Fintype.card raw.Line :=
        Fintype.card_congr
          M.wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm
      _ = raw.lineCount := Identity.card
  calc
    raw.linkCount = Fintype.card raw.Link := Identity.card.symm
    _ ≤ Fintype.card (Sym2 raw.BottomEnd) :=
      Fintype.card_le_of_injective M.data.links.linkEnds
        M.wellFormed.initialLinkWellFormed.linkEnds_injective
    _ = Nat.choose (Fintype.card raw.BottomEnd + 1) 2 := Sym2.card
    _ = Nat.choose (raw.lineCount + 1) 2 := by rw [bottomEndCard]

private theorem definition57ExactClusterOfLine_surjective
    (M : LabeledMolecule) :
    Function.Surjective (definition57ExactClusterOfLine M) := by
  intro cluster
  refine Quotient.inductionOn cluster ?_
  intro edge
  refine ⟨M.data.incidence.lineOfEdge edge, ?_⟩
  exact (definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner
    M (M.data.incidence.lineOfEdge edge) edge rfl).symm

private theorem definition57ExactCluster_card_le_particleLineNumber
    (M : LabeledMolecule) :
    Fintype.card (Definition57ExactCluster M) ≤
      M.data.incidence.particleLineNumber := by
  rw [← fintypeCard_line]
  exact Fintype.card_le_of_surjective
    (definition57ExactClusterOfLine M)
    (definition57ExactClusterOfLine_surjective M)

private theorem overlapAtoms_card_le_particleLineNumber_of_exactClusterForest
    (M : LabeledMolecule)
    (forest : Definition57ExactClusterGraphIsForest M) :
    M.data.incidence.overlapAtoms.card ≤
      M.data.incidence.particleLineNumber := by
  let G := M.data.incidence.deletedClusterGraph
    M.wellFormed.atomsHaveTwoBottomPorts
  have forestCard :
      Fintype.card (Definition57ExactCluster M) =
        Fintype.card (M.data.incidence.OAtom ⊕ G.Component) :=
    Fintype.card_congr (Equiv.ofBijective G.rootedForestMap forest)
  rw [Fintype.card_sum] at forestCard
  have overlapLeCluster :
      M.data.incidence.overlapAtoms.card ≤
        Fintype.card (Definition57ExactCluster M) := by
    rw [← M.data.incidence.deletedClusterGraph_edge_card_eq_overlapAtoms_card]
    omega
  exact overlapLeCluster.trans
    (definition57ExactCluster_card_le_particleLineNumber M)

/-- Apart from a bound on retained C-atoms, the exact Definition-5.7 forest
and well-formed incidence determine explicit bounds for all five raw carrier
counts at fixed particle count.  The C-atom bound is an input, not a derived
paper statement. -/
theorem definition57Exact_fixedParticle_rawCountBounds_of_collisionAtoms_le
    (M : LabeledMolecule) (p collisionBound : ℕ)
    (particleCount : M.data.incidence.particleLineNumber = p)
    (forest : Definition57ExactClusterGraphIsForest M)
    (collisionAtomsLe : M.data.incidence.collisionAtoms.card ≤ collisionBound) :
    M.data.incidence.atomCount ≤ collisionBound + p ∧
      M.data.incidence.edgeCount ≤ 4 * (collisionBound + p) + p ∧
      M.data.incidence.portCount ≤ 4 * (collisionBound + p) ∧
      M.data.incidence.lineCount ≤ p ∧
      M.data.incidence.linkCount ≤ Nat.choose (p + 1) 2 := by
  have lineCount : M.data.incidence.lineCount = p := by
    rw [← M.data.incidence.particleLineNumber_eq_lineCount]
    exact particleCount
  have overlapAtomsLe : M.data.incidence.overlapAtoms.card ≤ p := by
    rw [← particleCount]
    exact overlapAtoms_card_le_particleLineNumber_of_exactClusterForest
      M forest
  have atomCountLe : M.data.incidence.atomCount ≤ collisionBound + p := by
    rw [atomCount_eq_collisionAtoms_card_add_overlapAtoms_card]
    exact Nat.add_le_add collisionAtomsLe overlapAtomsLe
  have portCountLe :
      M.data.incidence.portCount ≤ 4 * (collisionBound + p) := by
    rw [portCount_eq_four_mul_atomCount M]
    exact Nat.mul_le_mul_left 4 atomCountLe
  have edgeCountLe :
      M.data.incidence.edgeCount ≤ 4 * (collisionBound + p) + p :=
    (edgeCount_le_portCount_add_lineCount M).trans
      (Nat.add_le_add portCountLe lineCount.le)
  have linkCountLe :
      M.data.incidence.linkCount ≤ Nat.choose (p + 1) 2 := by
    simpa only [lineCount] using
      linkCount_le_choose_lineCount_add_one_two M
  exact ⟨atomCountLe, edgeCountLe, portCountLe, lineCount.le, linkCountLe⟩

/-- End-to-end sufficient reduction for the fixed-count Remark-5.13 carrier:
a single uniform C-atom bound on exact normalized representatives supplies
the five raw-count bounds expected by the committed finite-code theorem.
This theorem does not inhabit or otherwise justify that uniform bound. -/
theorem definition511FError_fixedParticleCount_finite_of_collisionAtoms_bound
    {parameters : Definition57Parameters} {ell s p collisionBound : ℕ}
    (collisionAtomsBound :
      ∀ M : Definition57ExactFErrorNormalizedFixedParticleCount
          parameters ell s p,
        M.1.1.data.incidence.collisionAtoms.card ≤ collisionBound) :
    Finite
      {moleculeClass : Definition511FError parameters ell s //
        definition537Definition511FErrorParticleCount moleculeClass = p} := by
  apply definition511FError_fixedParticleCount_finite_of_rawCountBounds
    (atomBound := collisionBound + p)
    (edgeBound := 4 * (collisionBound + p) + p)
    (portBound := 4 * (collisionBound + p))
    (lineBound := p)
    (linkBound := Nat.choose (p + 1) 2)
  intro M
  exact definition57Exact_fixedParticle_rawCountBounds_of_collisionAtoms_le
    M.1.1 p collisionBound M.2.1 M.1.2.1.2.2.2.2.2
      (collisionAtomsBound M)

end

end Boltzmann.HardSphere
