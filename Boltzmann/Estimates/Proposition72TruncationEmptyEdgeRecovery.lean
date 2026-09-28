import Boltzmann.Estimates.Proposition72TruncationBoundaryRecovery
import Boltzmann.HardSphere.OriginalAtomFreeEdgeEquiv

/-!
# Recover all original empty edges of the truncation molecule

Actual port incidence and owner readback preserve and reflect original
atom-on-line incidence. Thus the complete recovered line map restricts to
all original atom-free lines. The existing original path/end equivalence
recovers their actual unique empty edges, including both endpoint roles.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
noncomputable section
namespace RealScaleTruncationFClauses
variable {scales : RealScaleSequence} {Gamma : ℕ}
variable {ell : PositiveCumulantLayerIndex scales.layers} {M N : LabeledMolecule}
variable (source : RealScaleTruncationFClauses scales Gamma ell M)
variable (codes : PositiveCumulantLayerIndex ell.1 → Proposition72RealizedIncidenceCode)
variable (same : ∀ k, proposition72ActualCutIncidenceCode M (source.physicalLayer k) = (codes k).1)
variable (target : RealScaleTruncationFClauses scales Gamma ell N)
variable (sameTarget : ∀ k, proposition72ActualCutIncidenceCode N (target.physicalLayer k) = (codes k).1)
variable (sameLinks : ∀ k, (source.codeFiber codes same k).links = (target.codeFiber codes sameTarget k).links)
variable (sameRoots : ∀ k, (source.codeFiber codes same k).roots = (target.codeFiber codes sameTarget k).roots)
variable (graphs : ∀ (previous current : PositiveCumulantLayerIndex ell.1)
  (adjacent : previous.1 + 1 = current.1),
  source.codeMatchingGraph codes same previous current adjacent =
    target.codeMatchingGraph codes sameTarget previous current adjacent)

/-- Original atom-on-line incidence is preserved and reflected using all
actual port witnesses and their recovered owners. -/
theorem codeAtomEquiv_onLine_iff (atom : M.data.incidence.Atom) (line : M.data.incidence.Line) :
    N.data.incidence.AtomOnLine
        (source.codeAtomEquiv codes same target sameTarget sameLinks sameRoots atom)
        (source.codeLineEquiv codes same target sameTarget graphs line) ↔
      M.data.incidence.AtomOnLine atom line := by
  rw [RawIncidence.atomOnLine_iff, RawIncidence.atomOnLine_iff]
  constructor
  · rintro ⟨port, atomEq, ownerEq⟩
    obtain ⟨original, rfl⟩ :=
      (source.codePortEquiv codes same target sameTarget sameLinks sameRoots).surjective port
    rw [source.codePortEquiv_atom] at atomEq
    rw [← source.codePortEquiv_owner codes same target sameTarget sameLinks sameRoots graphs] at ownerEq
    exact ⟨original,
      (source.codeAtomEquiv codes same target sameTarget sameLinks sameRoots).injective atomEq,
      (source.codeLineEquiv codes same target sameTarget graphs).injective ownerEq⟩
  · rintro ⟨port, atomEq, ownerEq⟩
    refine ⟨source.codePortEquiv codes same target sameTarget sameLinks sameRoots port, ?_, ?_⟩
    · rw [source.codePortEquiv_atom, atomEq]
    · rw [← source.codePortEquiv_owner codes same target sameTarget sameLinks sameRoots graphs, ownerEq]

include sameLinks sameRoots in
/-- Empty original lines are preserved and reflected pointwise; no atom
count or claim that every line has a port is used. -/
theorem codeLineEquiv_atomFree_iff (line : M.data.incidence.Line) :
    (¬ ∃ atom : N.data.incidence.Atom, N.data.incidence.AtomOnLine atom
      (source.codeLineEquiv codes same target sameTarget graphs line)) ↔
    (¬ ∃ atom : M.data.incidence.Atom, M.data.incidence.AtomOnLine atom line) := by
  constructor
  · intro empty bearing
    obtain ⟨atom, incident⟩ := bearing
    exact empty ⟨source.codeAtomEquiv codes same target sameTarget sameLinks sameRoots atom,
      (source.codeAtomEquiv_onLine_iff codes same target sameTarget sameLinks sameRoots graphs atom line).mpr incident⟩
  · intro empty bearing
    obtain ⟨atom, incident⟩ := bearing
    obtain ⟨original, rfl⟩ :=
      (source.codeAtomEquiv codes same target sameTarget sameLinks sameRoots).surjective atom
    exact empty ⟨original,
      (source.codeAtomEquiv_onLine_iff codes same target sameTarget sameLinks sameRoots graphs original line).mp incident⟩

/-- The complete original empty-edge carrier is recovered through the
proved atom-free line restriction and the existing exact path/end decoder. -/
def codeEmptyEdgeEquiv :
    {edge : M.data.incidence.Edge // M.data.incidence.edgeForm edge = .emptyEnd} ≃
      {edge : N.data.incidence.Edge // N.data.incidence.edgeForm edge = .emptyEnd} :=
  (originalAtomFreeLineEquivEmptyEdge M.data.incidence M.wellFormed.linePathWellFormed).symm.trans
    (((source.codeLineEquiv codes same target sameTarget graphs).subtypeEquiv
      (fun line => (source.codeLineEquiv_atomFree_iff codes same target sameTarget
        sameLinks sameRoots graphs line).symm)).trans
      (originalAtomFreeLineEquivEmptyEdge N.data.incidence N.wellFormed.linePathWellFormed))

/-- Every recovered empty edge has precisely the already recovered
original owner; it is not an independently selected empty-line slot. -/
theorem codeEmptyEdgeEquiv_owner
    (edge : {edge : M.data.incidence.Edge // M.data.incidence.edgeForm edge = .emptyEnd}) :
    N.data.incidence.lineOfEdge
      (source.codeEmptyEdgeEquiv codes same target sameTarget sameLinks sameRoots graphs edge).1 =
    source.codeLineEquiv codes same target sameTarget graphs (M.data.incidence.lineOfEdge edge.1) := by
  exact originalAtomFreeLineEquivEmptyEdge_owner N.data.incidence N.wellFormed.linePathWellFormed _

/-- The recovered empty edge is the actual original bottom end of its
recovered owner, with its raw identity retained. -/
theorem codeEmptyEdgeEquiv_bottom
    (edge : {edge : M.data.incidence.Edge // M.data.incidence.edgeForm edge = .emptyEnd}) :
    (source.codeEmptyEdgeEquiv codes same target sameTarget sameLinks sameRoots graphs edge).1 =
      (N.wellFormed.lineEndWellFormed.bottomEndOf
        (source.codeLineEquiv codes same target sameTarget graphs (M.data.incidence.lineOfEdge edge.1))).1 := rfl

/-- That same recovered empty edge is also the original top end; neither
endpoint role is discarded in the empty-line branch. -/
theorem codeEmptyEdgeEquiv_top
    (edge : {edge : M.data.incidence.Edge // M.data.incidence.edgeForm edge = .emptyEnd}) :
    (N.wellFormed.lineEndWellFormed.topEndOf
      (source.codeLineEquiv codes same target sameTarget graphs (M.data.incidence.lineOfEdge edge.1))).1 =
    (source.codeEmptyEdgeEquiv codes same target sameTarget sameLinks sameRoots graphs edge).1 :=
by
  rw [source.codeEmptyEdgeEquiv_bottom]
  exact N.wellFormed.linePathWellFormed.topEndOf_eq_bottomEndOf_of_bottom_emptyEnd _
    (source.codeEmptyEdgeEquiv codes same target sameTarget sameLinks sameRoots graphs edge).2

end RealScaleTruncationFClauses
end
end Boltzmann.Molecule.Section10
