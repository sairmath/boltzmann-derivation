module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateEventIndices

/-!
# Original source layers of the actual candidate event indices

The original tagged-atom layer is retained by the native candidate. Decoding
an actual core event index therefore gives its source layer as `group / 2 + 1`.
The separate original isolated atom is in layer one. Both empty upper atom
carriers are eliminated by their actual empty types, not by counting.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere

noncomputable section

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

private theorem candidate_encoded_atom_layer
    (piece : PositiveCumulantLayerIndex 2)
    (atom : ((sequence parameters hL m hcap₁ hcap₂).pieces piece).1.data.incidence.Atom) :
    ((candidate parameters hL m hcap₁ hcap₂).data.layers.atomLayer
      (equation588CandidateRawAtom (sequence := sequence parameters hL m hcap₁ hcap₂)
        piece atom)).val = piece.val := by
  change ((equation588CandidateLayerData (sequence parameters hL m hcap₁ hcap₂)).atomLayer
    (equation588TaggedAtomEquivIdentity (sequence parameters hL m hcap₁ hcap₂)
      ⟨piece, atom⟩)).val = _
  rw [equation588CandidateAtomLayer_tagged]

/-- The original actual atom layer is exactly the source layer of its
decoded original group/interface, with the isolated original atom in layer one. -/
theorem candidateAtomEquivEventIndex_layer
    (atom : (candidate parameters hL m hcap₁ hcap₂).data.incidence.Atom) :
    ((candidate parameters hL m hcap₁ hcap₂).data.layers.atomLayer atom).val =
      match candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ atom with
      | Sum.inl index => index.1.1.val / 2 + 1
      | Sum.inr _ => 1 := by
  obtain ⟨⟨piece, source⟩, rfl⟩ :=
    (equation588TaggedAtomEquivIdentity (sequence parameters hL m hcap₁ hcap₂)).surjective atom
  have hpiece := Finset.mem_Icc.mp piece.2
  change 1 ≤ piece.1 ∧ piece.1 ≤ 2 at hpiece
  by_cases hone : piece.1 = 1
  · have heq : piece = (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2) := Subtype.ext hone
    subst piece
    change _ = match candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂
      (equation588CandidateRawAtom (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2) source) with
      | Sum.inl index => index.1.1.val / 2 + 1
      | Sum.inr _ => 1
    change ((candidate parameters hL m hcap₁ hcap₂).data.layers.atomLayer
      (equation588CandidateRawAtom (sequence := sequence parameters hL m hcap₁ hcap₂)
        (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2) source)).val = _
    rw [candidate_encoded_atom_layer]
    obtain ⟨original, rfl⟩ :=
      (RawIncidence.disjointUnionAtomEquiv (ToyPathCore.raw m) ToyPathIsolated.piece).surjective source
    rcases original with core | isolated
    · change 1 = match candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂
        (equation588CandidateRawAtom (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2)
          (RawIncidence.inlAtom (ToyPathCore.raw m) ToyPathIsolated.piece
            (ToyPathCore.atom m core.val))) with
        | Sum.inl index => index.1.1.val / 2 + 1
        | Sum.inr _ => 1
      have heval := congrArg
        (fun result : ({index : Fin 4 × Fin (2 * m + 1) //
          index.2.val % 2 = index.1.val % 2} ⊕ Unit) =>
          match result with | .inl index => index.1.1.val / 2 + 1 | .inr _ => 1)
        (candidateAtomEquivEventIndex_lower_core parameters hL m hcap₁ hcap₂ core.val)
      exact (show 1 = (core.val.val % 2) / 2 + 1 by omega).trans heval.symm
    · exact (congrArg
        (fun result : ({index : Fin 4 × Fin (2 * m + 1) //
          index.2.val % 2 = index.1.val % 2} ⊕ Unit) =>
          match result with | .inl index => index.1.1.val / 2 + 1 | .inr _ => 1)
        (candidateAtomEquivEventIndex_isolated parameters hL m hcap₁ hcap₂ isolated)).symm
  · have heq : piece = (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2) :=
      Subtype.ext (show piece.1 = 2 by omega)
    subst piece
    change ((candidate parameters hL m hcap₁ hcap₂).data.layers.atomLayer
      (equation588CandidateRawAtom (sequence := sequence parameters hL m hcap₁ hcap₂)
        (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2) source)).val = _
    rw [candidate_encoded_atom_layer]
    obtain ⟨original, rfl⟩ :=
      (RawIncidence.disjointUnionAtomEquiv
        (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
        RawIncidence.emptyLineIncidence).surjective source
    rcases original with inner | empty
    · obtain ⟨original, rfl⟩ :=
        (RawIncidence.disjointUnionAtomEquiv (ToyPathCore.raw m)
          RawIncidence.emptyLineIncidence).surjective inner
      rcases original with core | empty
      · change 2 = match candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂
          (equation588CandidateRawAtom (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2)
            (RawIncidence.inlAtom
              (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
              RawIncidence.emptyLineIncidence
              (RawIncidence.inlAtom (ToyPathCore.raw m) RawIncidence.emptyLineIncidence
                (ToyPathCore.atom m core.val)))) with
          | Sum.inl index => index.1.1.val / 2 + 1
          | Sum.inr _ => 1
        have heval := congrArg
          (fun result : ({index : Fin 4 × Fin (2 * m + 1) //
            index.2.val % 2 = index.1.val % 2} ⊕ Unit) =>
            match result with | .inl index => index.1.1.val / 2 + 1 | .inr _ => 1)
          (candidateAtomEquivEventIndex_upper_core parameters hL m hcap₁ hcap₂ core.val)
        exact (show 2 = (2 + core.val.val % 2) / 2 + 1 by omega).trans heval.symm
      · exact Fin.elim0 empty.val
    · exact Fin.elim0 empty.val

/-- The same original layer identity holds on the original collision-atom
subtype, using the existing all-C carrier equivalence. -/
theorem candidateCollisionAtomEquivEventIndex_layer
    (atom : (candidate parameters hL m hcap₁ hcap₂).data.incidence.CollisionAtom) :
    ((candidate parameters hL m hcap₁ hcap₂).data.layers.atomLayer atom.1).val =
      match candidateCollisionAtomEquivEventIndex parameters hL m hcap₁ hcap₂ atom with
      | Sum.inl index => index.1.1.val / 2 + 1
      | Sum.inr _ => 1 :=
  candidateAtomEquivEventIndex_layer parameters hL m hcap₁ hcap₂ atom.1

end

end Boltzmann.Molecule.ToyPathSequence
