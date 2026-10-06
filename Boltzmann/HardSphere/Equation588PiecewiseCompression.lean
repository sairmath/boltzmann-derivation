module

public import Boltzmann.HardSphere.Equation588PiecewisePushoutEquiv
public import Boltzmann.HardSphere.Equation588GlobalEdgeSlotCarrier

/-!
# Complete occurrence and compression naturality under compatible piece maps

Source: actual particle lines and their unique top/bottom ends in
Definitions 3.1(2) and 3.6(1), printed pages 26--27; same-line merging
before (5.88), pages 57--58 with Figure 11, of the locked v3 paper.

The complete occurrence fiber is transported through the actual tagged
line and quotient equivalences. Each piece index and line identity is
retained. Literal top and bottom edges commute by actual endpoint maps;
the bottom-edge form proves exact emptiness preservation AND reflection.
A complete consecutive-nonempty run retains both endpoint occurrences,
strict order, endpoint nonemptiness, and EVERY interior emptiness witness,
including runs with adjacent endpoints. The global compression-bond map
crosses both registered maximal-gap/local-run equivalences.

Inputs are actual piecewise MoleculeDataIso maps and only the displayed
forward adjacent-interface square. No label law, kernel, forest, root-family
equality, or target glued-molecule isomorphism is assumed. Boundary ports
and the other edge-slot branches are addressed separately. No general
source-class descent, reverse coverage, enumeration, or (5.88) is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (source target :
  Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (pieceIso : ∀ piece : PositiveCumulantLayerIndex ell.1,
  MoleculeDataIso (source.pieces piece).1.data (target.pieces piece).1.data)
variable (hcompatible : Equation588PiecewiseInterfaceCompatible source target pieceIso)

/-- Restriction of the actual tagged equivalence to a complete quotient fiber. -/
def equation588OccurrenceEquivOfPieceIso
    (owner : Equation588PushoutLine source) :
    Equation588PushoutLineOccurrence source owner ≃
      Equation588PushoutLineOccurrence target
        (equation588PushoutLineEquivOfPieceIso source target pieceIso hcompatible owner) :=
  Equiv.subtypeEquiv (equation588TaggedLineEquivOfPieceIso source target pieceIso)
    fun line => by
      constructor
      · intro howner
        rw [← equation588PushoutLineEquivOfPieceIso_mk, howner]
      · intro howner
        apply (equation588PushoutLineEquivOfPieceIso
          source target pieceIso hcompatible).injective
        simpa only [equation588PushoutLineEquivOfPieceIso_mk] using howner

@[simp] theorem equation588OccurrenceEquivOfPieceIso_piece
    (owner : Equation588PushoutLine source)
    (occurrence : Equation588PushoutLineOccurrence source owner) :
    (equation588OccurrenceEquivOfPieceIso
      source target pieceIso hcompatible owner occurrence).1.1 = occurrence.1.1 := rfl

@[simp] theorem equation588OccurrenceEquivOfPieceIso_symm_piece
    (owner : Equation588PushoutLine source)
    (occurrence : Equation588PushoutLineOccurrence target
      (equation588PushoutLineEquivOfPieceIso source target pieceIso hcompatible owner)) :
    ((equation588OccurrenceEquivOfPieceIso
      source target pieceIso hcompatible owner).symm occurrence).1.1 = occurrence.1.1 := rfl

/-- The occurrence map retains the actual source piece line equivalence. -/
@[simp] theorem equation588OccurrenceEquivOfPieceIso_line
    (owner : Equation588PushoutLine source)
    (occurrence : Equation588PushoutLineOccurrence source owner) :
    (equation588OccurrenceEquivOfPieceIso
      source target pieceIso hcompatible owner occurrence).1.2 =
        (pieceIso occurrence.1.1).incidenceIso.lineEquiv occurrence.1.2 := rfl

@[simp] theorem equation588OccurrenceEquivOfPieceIso_symm_line
    (owner : Equation588PushoutLine source)
    (occurrence : Equation588PushoutLineOccurrence target
      (equation588PushoutLineEquivOfPieceIso source target pieceIso hcompatible owner)) :
    ((equation588OccurrenceEquivOfPieceIso
      source target pieceIso hcompatible owner).symm occurrence).1.2 =
        (pieceIso occurrence.1.1).incidenceIso.lineEquiv.symm occurrence.1.2 := rfl

/-- The actual bottom edge is transported, not selected anew by a count. -/
theorem equation588OccurrenceEquivOfPieceIso_bottomEdge
    (owner : Equation588PushoutLine source)
    (occurrence : Equation588PushoutLineOccurrence source owner) :
    equation588PushoutLineOccurrenceBottomEdge
        (equation588OccurrenceEquivOfPieceIso
          source target pieceIso hcompatible owner occurrence) =
      ⟨occurrence.1.1, (pieceIso occurrence.1.1).incidenceIso.edgeEquiv
        (equation588PushoutLineOccurrenceBottomEdge occurrence).2⟩ := by
  exact Sigma.ext rfl (heq_of_eq (congrArg Subtype.val
    ((pieceIso occurrence.1.1).incidenceIso.bottomEndOf_map
      (source.pieces occurrence.1.1).1.wellFormed.lineEndWellFormed occurrence.1.2)))

/-- The actual top edge is transported through the genuine endpoint map. -/
theorem equation588OccurrenceEquivOfPieceIso_topEdge
    (owner : Equation588PushoutLine source)
    (occurrence : Equation588PushoutLineOccurrence source owner) :
    equation588PushoutLineOccurrenceTopEdge
        (equation588OccurrenceEquivOfPieceIso
          source target pieceIso hcompatible owner occurrence) =
      ⟨occurrence.1.1, (pieceIso occurrence.1.1).incidenceIso.edgeEquiv
        (equation588PushoutLineOccurrenceTopEdge occurrence).2⟩ := by
  exact Sigma.ext rfl (heq_of_eq (congrArg Subtype.val
    ((pieceIso occurrence.1.1).incidenceIso.topEndOf_map
      (source.pieces occurrence.1.1).1.wellFormed.lineEndWellFormed occurrence.1.2)))

/-- Exact emptiness is reflected by the actual bottom edge and its form. -/
theorem equation588OccurrenceEquivOfPieceIso_empty_iff
    (owner : Equation588PushoutLine source)
    (occurrence : Equation588PushoutLineOccurrence source owner) :
    Equation588PushoutLineOccurrenceIsEmpty
        (equation588OccurrenceEquivOfPieceIso
          source target pieceIso hcompatible owner occurrence) ↔
      Equation588PushoutLineOccurrenceIsEmpty occurrence := by
  unfold Equation588PushoutLineOccurrenceIsEmpty
  rw [equation588OccurrenceEquivOfPieceIso_bottomEdge]
  change (target.pieces occurrence.1.1).1.data.incidence.edgeForm
      ((pieceIso occurrence.1.1).incidenceIso.edgeEquiv
        (equation588PushoutLineOccurrenceBottomEdge occurrence).2) = .emptyEnd ↔
    (source.pieces occurrence.1.1).1.data.incidence.edgeForm
      (equation588PushoutLineOccurrenceBottomEdge occurrence).2 = .emptyEnd
  rw [(pieceIso occurrence.1.1).incidenceIso.edgeForm_map]

/-- The full consecutive-nonempty run is transported on literal occurrences. -/
def equation588CompressionRunEquivOfPieceIso
    (owner : Equation588PushoutLine source) :
    Equation588MaximalEmptyRunCompression source owner ≃
      Equation588MaximalEmptyRunCompression target
        (equation588PushoutLineEquivOfPieceIso source target pieceIso hcompatible owner) where
  toFun run := {
    lower := equation588OccurrenceEquivOfPieceIso
      source target pieceIso hcompatible owner run.lower
    upper := equation588OccurrenceEquivOfPieceIso
      source target pieceIso hcompatible owner run.upper
    lower_lt_upper := run.lower_lt_upper
    lower_nonempty := fun empty => run.lower_nonempty
      ((equation588OccurrenceEquivOfPieceIso_empty_iff
        source target pieceIso hcompatible owner run.lower).mp empty)
    upper_nonempty := fun empty => run.upper_nonempty
      ((equation588OccurrenceEquivOfPieceIso_empty_iff
        source target pieceIso hcompatible owner run.upper).mp empty)
    interior_empty := by
      intro middle hlower hupper
      have sourceEmpty := run.interior_empty
        ((equation588OccurrenceEquivOfPieceIso
          source target pieceIso hcompatible owner).symm middle) hlower hupper
      have targetEmpty := (equation588OccurrenceEquivOfPieceIso_empty_iff
        source target pieceIso hcompatible owner
        ((equation588OccurrenceEquivOfPieceIso
          source target pieceIso hcompatible owner).symm middle)).mpr sourceEmpty
      simpa only [Equiv.apply_symm_apply] using targetEmpty }
  invFun run := {
    lower := (equation588OccurrenceEquivOfPieceIso
      source target pieceIso hcompatible owner).symm run.lower
    upper := (equation588OccurrenceEquivOfPieceIso
      source target pieceIso hcompatible owner).symm run.upper
    lower_lt_upper := run.lower_lt_upper
    lower_nonempty := by
      intro empty
      have targetEmpty := (equation588OccurrenceEquivOfPieceIso_empty_iff
        source target pieceIso hcompatible owner
        ((equation588OccurrenceEquivOfPieceIso
          source target pieceIso hcompatible owner).symm run.lower)).mpr empty
      apply run.lower_nonempty
      simpa only [Equiv.apply_symm_apply] using targetEmpty
    upper_nonempty := by
      intro empty
      have targetEmpty := (equation588OccurrenceEquivOfPieceIso_empty_iff
        source target pieceIso hcompatible owner
        ((equation588OccurrenceEquivOfPieceIso
          source target pieceIso hcompatible owner).symm run.upper)).mpr empty
      apply run.upper_nonempty
      simpa only [Equiv.apply_symm_apply] using targetEmpty
    interior_empty := by
      intro middle hlower hupper
      exact (equation588OccurrenceEquivOfPieceIso_empty_iff
        source target pieceIso hcompatible owner middle).mp
          (run.interior_empty
            (equation588OccurrenceEquivOfPieceIso
              source target pieceIso hcompatible owner middle) hlower hupper) }
  left_inv run := by
    apply equation588MaximalEmptyRunCompression_ext
    · exact (equation588OccurrenceEquivOfPieceIso
        source target pieceIso hcompatible owner).symm_apply_apply _
    · exact (equation588OccurrenceEquivOfPieceIso
        source target pieceIso hcompatible owner).symm_apply_apply _
  right_inv run := by
    apply equation588MaximalEmptyRunCompression_ext
    · exact (equation588OccurrenceEquivOfPieceIso
        source target pieceIso hcompatible owner).apply_symm_apply _
    · exact (equation588OccurrenceEquivOfPieceIso
        source target pieceIso hcompatible owner).apply_symm_apply _

@[simp] theorem equation588CompressionRunEquivOfPieceIso_lower
    (owner : Equation588PushoutLine source)
    (run : Equation588MaximalEmptyRunCompression source owner) :
    (equation588CompressionRunEquivOfPieceIso
      source target pieceIso hcompatible owner run).lower =
      equation588OccurrenceEquivOfPieceIso
        source target pieceIso hcompatible owner run.lower := rfl

@[simp] theorem equation588CompressionRunEquivOfPieceIso_upper
    (owner : Equation588PushoutLine source)
    (run : Equation588MaximalEmptyRunCompression source owner) :
    (equation588CompressionRunEquivOfPieceIso
      source target pieceIso hcompatible owner run).upper =
      equation588OccurrenceEquivOfPieceIso
        source target pieceIso hcompatible owner run.upper := rfl

/-- Cross both registered global-gap/local-run representation equivalences. -/
def equation588GlobalCompressionBondEquivOfPieceIso :
    Equation588GlobalCompressionBond source ≃ Equation588GlobalCompressionBond target :=
  (equation588GlobalCompressionBondEquivLocal source).trans
    ((Equiv.sigmaCongr
      (equation588PushoutLineEquivOfPieceIso source target pieceIso hcompatible)
      (equation588CompressionRunEquivOfPieceIso
        source target pieceIso hcompatible)).trans
      (equation588GlobalCompressionBondEquivLocal target).symm)

@[simp] theorem equation588GlobalCompressionBondEquivOfPieceIso_owner
    (bond : Equation588GlobalCompressionBond source) :
    (equation588GlobalCompressionBondEquivOfPieceIso
      source target pieceIso hcompatible bond).1 =
      equation588PushoutLineEquivOfPieceIso
        source target pieceIso hcompatible bond.1 := rfl

/-- The represented run is the actual transported source run. -/
theorem equation588GlobalCompressionBondEquivOfPieceIso_run
    (bond : Equation588GlobalCompressionBond source) :
    equation588GlobalCompressionBondRun
        (equation588GlobalCompressionBondEquivOfPieceIso
          source target pieceIso hcompatible bond) =
      equation588CompressionRunEquivOfPieceIso
        source target pieceIso hcompatible bond.1
        (equation588GlobalCompressionBondRun bond) :=
  (equation588MaximalEmptyGapEquivCompression target
    (equation588PushoutLineEquivOfPieceIso
      source target pieceIso hcompatible bond.1)).apply_symm_apply _

end

end Boltzmann.HardSphere
