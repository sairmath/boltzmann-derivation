module

public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization
public import Boltzmann.Molecule.Cutting.Elementary
public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.Molecule.OSurgery

/-!
# The literal normal-three angular normalization

For THIS singleton-complement fixed output, whole-{3} supplies one atom
and one fixed port. Actual fixed-side allocation excludes empty edges,
without excluding any empty component from the complementary free output.
The exact edge/line counts then give three STAR edges, independently of
whether the fixed port is top or bottom. The already proved general-cut
prefactor product cancels this inverse surface scalar in the original
associated integral. No bottom-fixed shape or measure identity is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalThreeNormalization

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputNormalization

noncomputable section

private theorem fixed_three_counts
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (shape : (generalCutOutputData data wf selection false).incidence.PieceIsThree
      Finset.univ Finset.univ) :
    (generalCutOutputData data wf selection false).incidence.starEdges.card = 3 ∧
      (generalCutOutputData data wf selection false).incidence.atomNumber = 1 := by
  let N := generalCutOutputData data wf selection false
  let M := N.incidence
  have nWf : N.WellFormed := generalCutOutputData_wellFormed data wf selection false
  obtain ⟨atom, atoms, degree⟩ := shape
  change M.pieceDegree Finset.univ Finset.univ atom = 3 at degree
  have only (other : M.Atom) : other = atom := by
    have member := Finset.mem_univ other
    rw [atoms] at member
    exact Finset.mem_singleton.mp member
  have atomCard : Fintype.card M.Atom = 1 := Fintype.card_eq_one_iff.mpr ⟨atom, only⟩
  have atomCount : M.atomCount = 1 := by
    simpa only [Identity.card] using atomCard
  have noEmpty (edge : M.Edge) : M.edgeForm edge ≠ .emptyEnd := by
    intro empty
    let decoded := generalCutOutputEdgeEquiv data wf selection false edge
    have wholeEmpty : (generalCutData data wf selection).incidence.edgeForm
        decoded.val = .emptyEnd :=
      (generalCutOutputEdgeEquiv_edgeForm data wf selection false edge).trans empty
    exact (of_decide_eq_false decoded.property)
      (generalCutEdgeFree_of_emptyEnd data wf selection decoded.val wholeEmpty)
  have noBond (edge : M.Edge) : M.edgeForm edge ≠ .bond := by
    intro form
    let bond : M.BondEdge := ⟨edge, form⟩
    have parent : M.Parent (nWf.bondOrientation.parentAtom bond)
        (nWf.bondOrientation.childAtom bond) :=
      ⟨edge, nWf.bondOrientation.parentVia_endpoints bond⟩
    exact nWf.parentAcyclic.parent_ne parent ((only _).trans (only _).symm)
  have bonds : M.bondEdges = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro edge member
    exact noBond edge ((M.mem_bondEdges edge).mp member)
  have empties : M.emptyEndEdges = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro edge member
    exact noEmpty edge ((M.mem_emptyEndEdges edge).mp member)
  have edgeCount := M.card_edge_eq_two_mul_card_atom_add_card_line
    nWf.linePathWellFormed nWf.atomsHaveTwoTopPorts nWf.atomsHaveTwoBottomPorts
  have bondCount := M.card_bondEdges_add_card_line
    nWf.linePathWellFormed nWf.atomsHaveTwoTopPorts nWf.atomsHaveTwoBottomPorts
  rw [bonds, empties, Finset.card_empty, atomCard] at bondCount
  rw [atomCard] at edgeCount
  have four : Fintype.card M.Edge = 4 := by omega
  have balance := M.pieceDegree_add_card_fixedPiecePortsAt
    nWf.atomsHaveTwoTopPorts nWf.atomsHaveTwoBottomPorts Finset.univ Finset.univ atom
  have fixedPortCount : (M.fixedPiecePortsAt Finset.univ Finset.univ atom).card = 1 := by
    omega
  obtain ⟨port, singleton⟩ := Finset.card_eq_one.mp fixedPortCount
  have whole (other : M.Port) :
      other ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom ↔
        M.portAtom other = atom ∧ M.edgeForm (M.portEdge other) = .nonemptyEnd .fixed := by
    rw [M.mem_fixedPiecePortsAt,
      M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _)]
  have portMember : port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom := by
    rw [singleton]
    exact Finset.mem_singleton_self _
  have portFixed := ((whole port).mp portMember).2
  have fixedSet : M.fixedEndEdges = {M.portEdge port} := by
    ext edge
    rw [M.mem_fixedEndEdges, Finset.mem_singleton]
    constructor
    · intro form
      have arity := nWf.nonemptyEndsHaveOnePort edge .fixed form
      change (M.portsOfEdge edge).card = 1 at arity
      obtain ⟨other, member⟩ := Finset.card_pos.mp
        (by omega : 0 < (M.portsOfEdge edge).card)
      have read := (M.mem_portsOfEdge edge other).mp member
      have fixed : M.edgeForm (M.portEdge other) = .nonemptyEnd .fixed := by
        rw [read]
        exact form
      have belongs := (whole other).mpr ⟨only _, fixed⟩
      rw [singleton, Finset.mem_singleton] at belongs
      exact read.symm.trans (congrArg M.portEdge belongs)
    · rintro rfl
      exact portFixed
  have fixedCount : M.fixedEndEdges.card = 1 := by rw [fixedSet, Finset.card_singleton]
  have partition : M.starEdges.card + M.fixedEndEdges.card = Fintype.card M.Edge := by
    rw [← Finset.card_union_of_disjoint (disjoint_starEdges_fixedEndEdges M),
      starEdges_union_fixedEndEdges, RawIncidence.edgeFinset, Finset.card_univ]
  change M.starEdges.card = 3 ∧ M.atomNumber = 1
  exact ⟨by omega, M.atomNumber_eq_atomCount.trans atomCount⟩

/-- The genuine general-cut prefactor cancellation depends only on the
actual fixed child being normal-three, not on an O-deletion witness.
Both top/bottom orientations and every free empty component are retained. -/
theorem ofReal_generalCut_mul_surfaceScalar
    (source : MoleculeData) (wf : source.WellFormed)
    (selection : Finset source.incidence.Atom)
    (shape : (generalCutOutputData source wf selection false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
        ENNReal.ofReal (epsilon ^ (d - 1)) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData source wf selection true).incidence epsilon) := by
  let A := generalCutOutputData source wf selection true
  let B := generalCutOutputData source wf selection false
  obtain ⟨stars, atoms⟩ := fixed_three_counts source wf selection shape
  change B.incidence.starEdges.card = 3 at stars
  change B.incidence.atomNumber = 1 at atoms
  have fixedFactor : definition73AssociatedEpsilonFactor d B.incidence epsilon =
      (epsilon ^ (d - 1))⁻¹ := by
    simp only [definition73AssociatedEpsilonFactor, definition73AssociatedEpsilonExponent,
      stars, atoms]
    norm_num only
    simp only [mul_one, zpow_neg, zpow_natCast]
  have product := generalCutOutput_associatedEpsilonFactor_mul source wf selection d he.ne'
  have realEquality : definition73AssociatedEpsilonFactor d source.incidence epsilon *
      epsilon ^ (d - 1) = definition73AssociatedEpsilonFactor d A.incidence epsilon := by
    rw [← product, fixedFactor, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ he.ne'), mul_one]
  have nonnegative : 0 ≤ definition73AssociatedEpsilonFactor d source.incidence epsilon := by
    unfold definition73AssociatedEpsilonFactor
    positivity
  rw [← ENNReal.ofReal_mul nonnegative, realEquality]

/-- The actual original prefactor times the angular surface scalar is
exactly the actual free-output prefactor. The fixed output may be top- or
bottom-fixed; every original and new empty free edge remains counted. -/
theorem ofReal_original_mul_surfaceScalar
    {source target : MoleculeData} (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
    (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
        ENNReal.ofReal (epsilon ^ (d - 1)) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true).incidence epsilon) := by
  exact ofReal_generalCut_mul_surfaceScalar source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) shape d he

end

end Boltzmann.Molecule.ActualNormalThreeNormalization
