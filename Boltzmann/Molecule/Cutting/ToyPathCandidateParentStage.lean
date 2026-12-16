module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateEventIndices
public import Boltzmann.Molecule.Cutting.ToyPathCompressionEndpoints

/-!
# Strict native event-stage order along every original candidate parent edge

The stage is read from the existing actual atom/event-index equivalence:
core group `g` has stage `g+1`, and the original isolated atom has stage 0.
The proof classifies actual surviving source bonds and actual compression
bonds. It neither assumes a dynamical time order nor replaces the molecule.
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

local notation "S" => sequence parameters hL m hcap₁ hcap₂
local notation "M" => candidate parameters hL m hcap₁ hcap₂

private def stage (atom : (M).data.incidence.Atom) : ℕ :=
  match candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ atom with
  | Sum.inl index => index.1.1.val + 1
  | Sum.inr _ => 0

private theorem lower_core_stage (atom : (ToyPathCore.raw m).Atom) :
    stage parameters hL m hcap₁ hcap₂
      (equation588CandidateRawAtom (sequence := S) (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2)
        (RawIncidence.inlAtom (ToyPathCore.raw m) ToyPathIsolated.piece atom)) =
      atom.val.val % 2 + 1 :=
  congrArg (fun event :
      {index : Fin 4 × Fin (2 * m + 1) // index.2.val % 2 = index.1.val % 2} ⊕ Unit =>
    match event with | Sum.inl index => index.1.1.val + 1 | Sum.inr _ => 0)
    (candidateAtomEquivEventIndex_lower_core parameters hL m hcap₁ hcap₂ atom.val)

private theorem upper_core_stage (atom : (ToyPathCore.raw m).Atom) :
    stage parameters hL m hcap₁ hcap₂
      (equation588CandidateRawAtom (sequence := S) (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2)
        (RawIncidence.inlAtom
          (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
          RawIncidence.emptyLineIncidence
          (RawIncidence.inlAtom (ToyPathCore.raw m) RawIncidence.emptyLineIncidence atom))) =
      (2 + atom.val.val % 2) + 1 :=
  congrArg (fun event :
      {index : Fin 4 × Fin (2 * m + 1) // index.2.val % 2 = index.1.val % 2} ⊕ Unit =>
    match event with | Sum.inl index => index.1.1.val + 1 | Sum.inr _ => 0)
    (candidateAtomEquivEventIndex_upper_core parameters hL m hcap₁ hcap₂ atom.val)

private theorem isolated_stage (atom : ToyPathIsolated.piece.Atom) :
    stage parameters hL m hcap₁ hcap₂
      (equation588CandidateRawAtom (sequence := S) (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2)
        (RawIncidence.inrAtom (ToyPathCore.raw m) ToyPathIsolated.piece atom)) = 0 :=
  congrArg (fun event :
      {index : Fin 4 × Fin (2 * m + 1) // index.2.val % 2 = index.1.val % 2} ⊕ Unit =>
    match event with | Sum.inl index => index.1.1.val + 1 | Sum.inr _ => 0)
    (candidateAtomEquivEventIndex_isolated parameters hL m hcap₁ hcap₂ atom)

private theorem lower_stage_le
    (atom : (ToyPathLocal.lower m 1 (Finset.Icc 1 (2 * m + 2))).data.incidence.Atom) :
    stage parameters hL m hcap₁ hcap₂
      (equation588CandidateRawAtom (sequence := S) (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2) atom) ≤ 2 := by
  apply RawIncidence.disjointUnion_atom_cases (ToyPathCore.raw m) ToyPathIsolated.piece
    (fun atom => stage parameters hL m hcap₁ hcap₂
      (equation588CandidateRawAtom (sequence := S) (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2) atom) ≤ 2)
  · intro atom
    rw [lower_core_stage]
    omega
  · intro atom
    rw [isolated_stage]
    omega

private theorem upper_stage_ge
    (atom : (ToyPathLocal.upper m 2 {1}).data.incidence.Atom) :
    3 ≤ stage parameters hL m hcap₁ hcap₂
      (equation588CandidateRawAtom (sequence := S) (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2) atom) := by
  apply RawIncidence.disjointUnion_atom_cases
    (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
    RawIncidence.emptyLineIncidence
    (fun atom => 3 ≤ stage parameters hL m hcap₁ hcap₂
      (equation588CandidateRawAtom (sequence := S) (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2) atom))
  · intro atom
    apply RawIncidence.disjointUnion_atom_cases (ToyPathCore.raw m) RawIncidence.emptyLineIncidence
      (fun atom => 3 ≤ stage parameters hL m hcap₁ hcap₂
        (equation588CandidateRawAtom (sequence := S) (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2)
          (RawIncidence.inlAtom
            (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
            RawIncidence.emptyLineIncidence atom)))
    · intro atom
      rw [upper_core_stage]
      omega
    · intro atom
      exact Fin.elim0 atom.val
  · intro atom
    exact Fin.elim0 atom.val

private theorem lower_parent_stage
    {parent child : (ToyPathLocal.lower m 1 (Finset.Icc 1 (2 * m + 2))).data.incidence.Atom}
    (hparent : (ToyPathLocal.lower m 1 (Finset.Icc 1 (2 * m + 2))).data.incidence.Parent parent child) :
    stage parameters hL m hcap₁ hcap₂
        (equation588CandidateRawAtom (sequence := S) (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2) child) <
      stage parameters hL m hcap₁ hcap₂
        (equation588CandidateRawAtom (sequence := S) (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2) parent) := by
  rcases RawIncidence.parent_disjointUnion_cases (ToyPathCore.raw m) ToyPathIsolated.piece hparent with
    ⟨p, c, rfl, rfl, hp⟩ | ⟨p, c, _, _, hp⟩
  · rw [lower_core_stage, lower_core_stage]
    have h := ToyPathCore.parent_stages m hp
    omega
  · obtain ⟨edge, hedge, _⟩ := hp
    exact False.elim (ToyPathIsolated.no_bond ⟨edge, hedge⟩)

private theorem upper_parent_stage
    {parent child : (ToyPathLocal.upper m 2 {1}).data.incidence.Atom}
    (hparent : (ToyPathLocal.upper m 2 {1}).data.incidence.Parent parent child) :
    stage parameters hL m hcap₁ hcap₂
        (equation588CandidateRawAtom (sequence := S) (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2) child) <
      stage parameters hL m hcap₁ hcap₂
        (equation588CandidateRawAtom (sequence := S) (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2) parent) := by
  rcases RawIncidence.parent_disjointUnion_cases
    (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
    RawIncidence.emptyLineIncidence hparent with
      ⟨p, c, rfl, rfl, hp⟩ | ⟨p, _, _, _, _⟩
  · rcases RawIncidence.parent_disjointUnion_cases (ToyPathCore.raw m)
      RawIncidence.emptyLineIncidence hp with
        ⟨p, c, rfl, rfl, hcore⟩ | ⟨p, _, _, _, _⟩
    · rw [upper_core_stage, upper_core_stage]
      have h := ToyPathCore.parent_stages m hcore
      omega
    · exact Fin.elim0 p.val
  · exact Fin.elim0 p.val

/-- Every actual candidate parent edge strictly increases the stage read
from the original event-index bijection. The isolated stage is 0 and each
native core stage is its original group plus 1. -/
theorem candidate_parent_event_stage_lt
    {parent child : (M).data.incidence.Atom}
    (hparent : (M).data.incidence.Parent parent child) :
    (match candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ child with
      | Sum.inl index => index.1.1.val + 1 | Sum.inr _ => 0) <
    (match candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ parent with
      | Sum.inl index => index.1.1.val + 1 | Sum.inr _ => 0) := by
  change stage parameters hL m hcap₁ hcap₂ child < stage parameters hL m hcap₁ hcap₂ parent
  rcases (equation588CandidateRaw_parent_iff_classification S parent child).mp hparent with
    ⟨source, p, c, rfl, rfl, hp⟩ | ⟨bond, rfl, rfl⟩
  · rcases source with ⟨⟨piece, edge⟩, hsource⟩
    have hpiece := Finset.mem_Icc.mp piece.2
    change 1 ≤ piece.1 ∧ piece.1 ≤ 2 at hpiece
    by_cases hone : piece.1 = 1
    · have heq : piece = (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2) := Subtype.ext hone
      subst piece
      exact lower_parent_stage parameters hL m hcap₁ hcap₂ ⟨edge, hp⟩
    · have heq : piece = (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2) :=
        Subtype.ext (show piece.1 = 2 by omega)
      subst piece
      exact upper_parent_stage parameters hL m hcap₁ hcap₂ ⟨edge, hp⟩
  · obtain ⟨_, _, p, q, _, _, _, _, _, _, _, hc, hp⟩ :=
      candidate_compression_endpoints parameters hL m hcap₁ hcap₂ bond
    simp only [equation588CandidateRawCompressionBondChildAtom,
      equation588CandidateRawCompressionBondParentAtom] at hc hp
    rw [hc, hp]
    have hl := lower_stage_le parameters hL m hcap₁ hcap₂
      ((ToyPathLocal.lower m 1 (Finset.Icc 1 (2 * m + 2))).data.incidence.portAtom p)
    have hu := upper_stage_ge parameters hL m hcap₁ hcap₂
      ((ToyPathLocal.upper m 2 {1}).data.incidence.portAtom q)
    exact lt_of_le_of_lt hl (lt_of_lt_of_le (by omega : 2 < 3) hu)

end

end Boltzmann.Molecule.ToyPathSequence
