module

public import Boltzmann.Molecule.Cutting.ToyGoodnessCarriers
public import Boltzmann.Molecule.Cutting.ToyRefinementThirtyThreeKinds

/-!
# Literal goodness on actual nested macro outputs

The existing original-coordinate reader also reads the actual refinement
carrier: its atom and edge identities are the very same free-piece
identities. The layer reader inherits the original labels. Fixed ends,
nonempty ends, distinct edges, and the support-wide alternatives are
transported with those literal maps before counting any output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- The refinement changes port forms, while its layer reader is exactly
the already constructed free-piece reader on the same identities. -/
noncomputable abbrev toyRefinementLayerReaders (M : RawIncidence) (layers : LayerData M)
    (S A : Finset M.Atom) : LayerData (M.toyRefinementPiece S A) where
  bounds := (M.toyFreeLayerReaders layers A).bounds
  atomLayer := (M.toyFreeLayerReaders layers A).atomLayer
  startLayer := (M.toyFreeLayerReaders layers A).startLayer
  finishLayer := (M.toyFreeLayerReaders layers A).finishLayer

section Nested

variable (M : RawIncidence) (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
variable (layers : LayerData M) (d : ℕ) (epsilon : ℝ)
  (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
variable {S A B C : Finset M.Atom} (hAS : A ⊆ S) (hBA : B ⊆ A) (hCsub : C ⊆ A \ B)

include hpath hC hAS hBA hCsub

/-- The A-subtype retains the same two fixed ends and the same single
support-wide alternative in (9.47), including its unequal-layer option. -/
theorem toyRefinementPiece_nested_goodThirtyThreeA :
    (M.toyRefinementPiece S A).ToyGoodThirtyThreeA
      (M.toyRefinementLayerReaders layers S A) d epsilon
      (M.toyFreeAssociatedReader d A '' support)
      (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A C) ↔
      M.ToyGoodThirtyThreeA layers d epsilon support (S \ B) C := by
  unfold ToyGoodThirtyThreeA
  rw [M.toyRefinementPiece_nested_thirtyThreeA hpath hC hAS hBA hCsub]
  apply and_congr_right
  intro _
  apply M.toyRefinement_pair_witness_iff (hCsub.trans Finset.sdiff_subset)
  intro m n _ hm hn
  have hpm := M.toyRefinementPiece_nested_fixedPorts_image hpath hC hAS hBA hCsub m hm
  have hqn := M.toyRefinementPiece_nested_fixedPorts_image hpath hC hAS hBA hCsub n hn
  rw [← hpm, ← hqn]
  constructor
  · rintro ⟨p, q, hp, hq, hg⟩
    refine ⟨_, _, Finset.mem_image.mpr ⟨p, hp, rfl⟩,
      Finset.mem_image.mpr ⟨q, hq, rfl⟩, ?_⟩
    simpa only [Set.forall_mem_image, toyFreeAssociatedReader,
      M.toyFreePiece_portEdge, toyRefinementLayerReaders, toyFreeLayerReaders] using hg
  · rintro ⟨p, q, hp, hq, hg⟩
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
    refine ⟨p', q', hp', hq', ?_⟩
    simpa only [Set.forall_mem_image, toyFreeAssociatedReader,
      M.toyFreePiece_portEdge, toyRefinementLayerReaders, toyFreeLayerReaders] using hg

/-- The B-subtype retains the same atom pair and the same two distinct
actual end edges at one atom, together with both support-wide inequalities
in (9.48). -/
theorem toyRefinementPiece_nested_goodThirtyThreeB :
    (M.toyRefinementPiece S A).ToyGoodThirtyThreeB d epsilon
      (M.toyFreeAssociatedReader d A '' support)
      (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A C) ↔
      M.ToyGoodThirtyThreeB d epsilon support (S \ B) C := by
  unfold ToyGoodThirtyThreeB
  rw [M.toyRefinementPiece_nested_thirtyThreeB hpath hC hAS hBA hCsub]
  apply and_congr_right
  intro _
  apply M.toyRefinement_pair_witness_iff (hCsub.trans Finset.sdiff_subset)
  intro m n _ _ _
  simp only [toyFreePiece_atomKind]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a, ha, p, q, hp, hq, hpq, hpe, hqe, hv, ht⟩
    have haC := (M.mem_toyRefinementAtoms A C a).mp ha
    have hp' : M.portAtom (M.toyFreePortEquiv A p).1 =
        (M.toyFreeAtomEquiv A a).1 := by
      simpa only [toyRefinementPiece, M.toyFreePiece_portAtom] using
        congrArg (fun x => (M.toyFreeAtomEquiv A x).1) hp
    have hq' : M.portAtom (M.toyFreePortEquiv A q).1 =
        (M.toyFreeAtomEquiv A a).1 := by
      simpa only [toyRefinementPiece, M.toyFreePiece_portAtom] using
        congrArg (fun x => (M.toyFreeAtomEquiv A x).1) hq
    refine ⟨_, haC, _, _, hp', hq', ?_, ?_, ?_, ?_, ?_⟩
    · intro he
      apply hpq
      apply M.toyFreeEdge_injective A
      simpa only [toyRefinementPiece, M.toyFreePiece_portEdge] using he
    · simpa only [M.toyRefinementPiece_nested_form hpath hC hAS hBA hCsub p
        (hp'.symm ▸ haC)] using hpe
    · simpa only [M.toyRefinementPiece_nested_form hpath hC hAS hBA hCsub q
        (hq'.symm ▸ haC)] using hqe
    · simpa only [Set.forall_mem_image, toyFreeAssociatedReader,
        M.toyFreePiece_portEdge] using hv
    · simpa only [Set.forall_mem_image, toyFreeAssociatedReader] using ht
  · rintro ⟨a, ha, p, q, hp, hq, hpq, hpe, hqe, hv, ht⟩
    have hi := M.toyRefinementAtoms_image (hCsub.trans Finset.sdiff_subset)
    obtain ⟨a', ha', haeq⟩ := Finset.mem_image.mp (hi.symm ▸ ha)
    have hpA : p ∈ M.toyFreePiecePorts A :=
      (M.mem_toyFreePiecePorts A p).mpr (hp.symm ▸ (hCsub ha |> Finset.mem_sdiff.mp |>.1))
    have hqA : q ∈ M.toyFreePiecePorts A :=
      (M.mem_toyFreePiecePorts A q).mpr (hq.symm ▸ (hCsub ha |> Finset.mem_sdiff.mp |>.1))
    let p' := (M.toyFreePortEquiv A).symm ⟨p, hpA⟩
    let q' := (M.toyFreePortEquiv A).symm ⟨q, hqA⟩
    have hpeq : (M.toyFreePortEquiv A p').1 = p :=
      congrArg Subtype.val ((M.toyFreePortEquiv A).apply_symm_apply _)
    have hqeq : (M.toyFreePortEquiv A q').1 = q :=
      congrArg Subtype.val ((M.toyFreePortEquiv A).apply_symm_apply _)
    refine ⟨a', ha', p', q', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply M.toyFreeAtom_injective A
      simpa only [toyRefinementPiece, M.toyFreePiece_portAtom, hpeq, haeq] using hp
    · apply M.toyFreeAtom_injective A
      simpa only [toyRefinementPiece, M.toyFreePiece_portAtom, hqeq, haeq] using hq
    · intro he
      apply hpq
      simpa only [toyRefinementPiece, M.toyFreePiece_portEdge, hpeq, hqeq] using
        congrArg (fun e => (M.toyFreeEdgeEquiv A e).1) he
    · simpa only [M.toyRefinementPiece_nested_form hpath hC hAS hBA hCsub p'
        (hpeq.symm ▸ hp.symm ▸ ha), hpeq] using hpe
    · simpa only [M.toyRefinementPiece_nested_form hpath hC hAS hBA hCsub q'
        (hqeq.symm ▸ hq.symm ▸ ha), hqeq] using hqe
    · simpa only [Set.forall_mem_image, toyFreeAssociatedReader,
        M.toyFreePiece_portEdge, hpeq, hqeq] using hv
    · simpa only [Set.forall_mem_image, toyFreeAssociatedReader] using ht

/-- Goodness is preserved in both directions on the image of the original
support under the literal coordinate reader. -/
theorem toyRefinementPiece_nested_goodThirtyThree :
    (M.toyRefinementPiece S A).ToyGoodThirtyThree
      (M.toyRefinementLayerReaders layers S A) d epsilon
      (M.toyFreeAssociatedReader d A '' support)
      (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A C) ↔
      M.ToyGoodThirtyThree layers d epsilon support (S \ B) C := by
  exact or_congr
    (M.toyRefinementPiece_nested_goodThirtyThreeA hpath hC layers d epsilon support hAS hBA hCsub)
    (M.toyRefinementPiece_nested_goodThirtyThreeB hpath hC d epsilon support hAS hBA hCsub)

/-- The literal source goodness premise gives the actual nested good
predicate exactly at each original thirty-three output. -/
theorem toyRefinementPiece_nested_good_iff_thirtyThree
    (hgood : M.ToyAllThirtyThreeGood layers d epsilon support) :
    (M.toyRefinementPiece S A).ToyGoodThirtyThree
      (M.toyRefinementLayerReaders layers S A) d epsilon
      (M.toyFreeAssociatedReader d A '' support)
      (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A C) ↔
      M.PieceIsThirtyThree (S \ B) C := by
  rw [M.toyRefinementPiece_nested_goodThirtyThree hpath hC layers d epsilon support hAS hBA hCsub]
  exact hgood.good_iff (hCsub.trans (Finset.sdiff_subset_sdiff hAS (Finset.Subset.refl B)))

end Nested

end Boltzmann.Molecule.RawIncidence
