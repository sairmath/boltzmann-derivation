module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateParticleLabels
public import Boltzmann.Molecule.Cutting.ToyPathCandidateEventIndices

/-!
# Actual native candidate ports, physical particles, and event indices

Each statement uses the existing native source-port injection and its actual
final target edge, including boundary compression. The core atom interface
`a` retains the adjacent physical ranks `a` and `a+1`. The isolated ports
retain their original free-piece owner, whose source line is 3 or 4. These
are incidence identities; no maximal trajectory-piece map is asserted.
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

/-- The original lower core port belongs to its unchanged physical rank,
even when its edge becomes a native compression edge. -/
theorem candidatePortParticle_lower_core (atom : Fin (2 * m + 1)) (slot : Fin 4) :
    candidateLineEquivParticle parameters hL m hcap₁ hcap₂
      ((candidate parameters hL m hcap₁ hcap₂).data.incidence.lineOfEdge
        (equation588CandidateRawPortTargetEdge
          (sequence := sequence parameters hL m hcap₁ hcap₂)
          (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2)
          (RawIncidence.inlPort (ToyPathCore.raw m) ToyPathIsolated.piece
            (ToyPathCore.port m atom slot)))) =
      Fin.castAdd 2 ⟨atom.val + slot.val % 2, by
        have := atom.isLt; have := Nat.mod_lt slot.val (by omega : 0 < 2); omega⟩ := by
  apply Fin.ext
  have h := candidateLineEquivParticle_port_label parameters hL m hcap₁ hcap₂
    (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2)
    (RawIncidence.inlPort (ToyPathCore.raw m) ToyPathIsolated.piece
      (ToyPathCore.port m atom slot))
  change _ + 1 = (ToyPathLocal.lower m 1 (Finset.Icc 1 (2 * m + 2))).labels
    ((RawIncidence.disjointUnion (ToyPathCore.raw m) ToyPathIsolated.piece).lineOfEdge
      ((RawIncidence.disjointUnion (ToyPathCore.raw m) ToyPathIsolated.piece).portEdge _)) at h
  rw [RawIncidence.disjointUnion_portEdge_inl, RawIncidence.disjointUnion_lineOfEdge_inl,
    ToyPathCore.port_line] at h
  have hlabel := h.trans (ToyPathLocal.lower_label_core m 1 (Finset.Icc 1 (2 * m + 2))
    (ToyPathCore.line m ⟨atom.val + slot.val % 2, by
      have := atom.isLt; have := Nat.mod_lt slot.val (by omega : 0 < 2); omega⟩))
  exact Nat.add_right_cancel hlabel

/-- Both original upper native injections preserve the same core particle
rank; no new atom is assigned to either empty upper tail. -/
theorem candidatePortParticle_upper_core (atom : Fin (2 * m + 1)) (slot : Fin 4) :
    candidateLineEquivParticle parameters hL m hcap₁ hcap₂
      ((candidate parameters hL m hcap₁ hcap₂).data.incidence.lineOfEdge
        (equation588CandidateRawPortTargetEdge
          (sequence := sequence parameters hL m hcap₁ hcap₂)
          (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2)
          (RawIncidence.inlPort
            (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
            RawIncidence.emptyLineIncidence
            (RawIncidence.inlPort (ToyPathCore.raw m) RawIncidence.emptyLineIncidence
              (ToyPathCore.port m atom slot))))) =
      Fin.castAdd 2 ⟨atom.val + slot.val % 2, by
        have := atom.isLt; have := Nat.mod_lt slot.val (by omega : 0 < 2); omega⟩ := by
  apply Fin.ext
  have h := candidateLineEquivParticle_port_label parameters hL m hcap₁ hcap₂
    (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2)
    (RawIncidence.inlPort
      (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
      RawIncidence.emptyLineIncidence
      (RawIncidence.inlPort (ToyPathCore.raw m) RawIncidence.emptyLineIncidence
        (ToyPathCore.port m atom slot)))
  change _ + 1 = (ToyPathLocal.upper m 2 {1}).labels
    ((RawIncidence.disjointUnion
      (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
      RawIncidence.emptyLineIncidence).lineOfEdge
      ((RawIncidence.disjointUnion
        (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
        RawIncidence.emptyLineIncidence).portEdge _)) at h
  rw [RawIncidence.disjointUnion_portEdge_inl, RawIncidence.disjointUnion_lineOfEdge_inl,
    RawIncidence.disjointUnion_portEdge_inl, RawIncidence.disjointUnion_lineOfEdge_inl,
    ToyPathCore.port_line] at h
  have hlabel := h.trans (ToyPathLocal.upper_label_core m 2 {1}
    (ToyPathCore.line m ⟨atom.val + slot.val % 2, by
      have := atom.isLt; have := Nat.mod_lt slot.val (by omega : 0 < 2); omega⟩))
  exact Nat.add_right_cancel hlabel

/-- An isolated original port maps to the appended particle whose offset is
its retained original line index minus 3, namely 0 or 1. -/
theorem candidatePortParticle_isolated (port : ToyPathIsolated.piece.Port) :
    let owner := ToyPathIsolated.piece.lineOfEdge (ToyPathIsolated.piece.portEdge port)
    candidateLineEquivParticle parameters hL m hcap₁ hcap₂
      ((candidate parameters hL m hcap₁ hcap₂).data.incidence.lineOfEdge
        (equation588CandidateRawPortTargetEdge
          (sequence := sequence parameters hL m hcap₁ hcap₂)
          (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2)
          (RawIncidence.inrPort (ToyPathCore.raw m) ToyPathIsolated.piece port))) =
      Fin.natAdd (2 * m + 2)
        ⟨(((ToyLayerChainFixture.raw 2).toyFreeLineEquiv ToyPathIsolated.atoms owner).1.val.val - 3), by
          have h := ToyPathIsolated.line_source owner
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h <;> simp only [h] <;> norm_num⟩ := by
  dsimp only
  apply Fin.ext
  have h := candidateLineEquivParticle_port_label parameters hL m hcap₁ hcap₂
    (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2)
    (RawIncidence.inrPort (ToyPathCore.raw m) ToyPathIsolated.piece port)
  change _ + 1 = (ToyPathLocal.lower m 1 (Finset.Icc 1 (2 * m + 2))).labels
    ((RawIncidence.disjointUnion (ToyPathCore.raw m) ToyPathIsolated.piece).lineOfEdge
      ((RawIncidence.disjointUnion (ToyPathCore.raw m) ToyPathIsolated.piece).portEdge _)) at h
  rw [RawIncidence.disjointUnion_portEdge_inr, RawIncidence.disjointUnion_lineOfEdge_inr] at h
  have hlabel := h.trans (ToyPathLocal.lower_label_isolated m 1 (Finset.Icc 1 (2 * m + 2))
    (ToyPathIsolated.piece.lineOfEdge (ToyPathIsolated.piece.portEdge port)))
  rw [ToyPathIsolated.singleLayerLabels_apply] at hlabel
  have hsource := ToyPathIsolated.line_source
    (ToyPathIsolated.piece.lineOfEdge (ToyPathIsolated.piece.portEdge port))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hsource
  rcases hsource with hsource | hsource <;>
    simp only [hsource, Fin.val_natAdd] at hlabel ⊢ <;>
    norm_num at hlabel ⊢ <;> omega

/-- The same lower native port retains its actual event index and side. -/
theorem candidatePortEvent_lower_core (atom : Fin (2 * m + 1)) (slot : Fin 4) :
    let port := equation588CandidateRawPort
      (sequence := sequence parameters hL m hcap₁ hcap₂)
      (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2)
      (RawIncidence.inlPort (ToyPathCore.raw m) ToyPathIsolated.piece
        (ToyPathCore.port m atom slot))
    candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂
      ((candidate parameters hL m hcap₁ hcap₂).data.incidence.portAtom port) =
        Sum.inl ⟨(⟨atom.val % 2, by omega⟩, atom), by dsimp; omega⟩ ∧
    (candidate parameters hL m hcap₁ hcap₂).data.incidence.portSide port =
      (if slot.val < 2 then .top else .bottom) := by
  dsimp only
  constructor
  · change candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂
      ((equation588CandidateRawIncidence (sequence parameters hL m hcap₁ hcap₂)).portAtom _) = _
    rw [equation588CandidateRawPort_atom]
    change candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ (equation588CandidateRawAtom
      (sequence := sequence parameters hL m hcap₁ hcap₂)
      (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2)
      ((RawIncidence.disjointUnion (ToyPathCore.raw m) ToyPathIsolated.piece).portAtom _)) = _
    rw [RawIncidence.disjointUnion_portAtom_inl, ToyPathCore.port_atom]
    exact candidateAtomEquivEventIndex_lower_core parameters hL m hcap₁ hcap₂ atom
  · change (equation588CandidateRawIncidence (sequence parameters hL m hcap₁ hcap₂)).portSide _ = _
    rw [equation588CandidateRawPort_side]
    change (RawIncidence.disjointUnion (ToyPathCore.raw m) ToyPathIsolated.piece).portSide _ = _
    rw [RawIncidence.disjointUnion_portSide_inl, ToyPathCore.port_side]

/-- The upper event uses group `2 + a % 2` and the unchanged original side. -/
theorem candidatePortEvent_upper_core (atom : Fin (2 * m + 1)) (slot : Fin 4) :
    let port := equation588CandidateRawPort
      (sequence := sequence parameters hL m hcap₁ hcap₂)
      (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2)
      (RawIncidence.inlPort
        (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
        RawIncidence.emptyLineIncidence
        (RawIncidence.inlPort (ToyPathCore.raw m) RawIncidence.emptyLineIncidence
          (ToyPathCore.port m atom slot)))
    candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂
      ((candidate parameters hL m hcap₁ hcap₂).data.incidence.portAtom port) =
        Sum.inl ⟨(⟨2 + atom.val % 2, by omega⟩, atom), by dsimp; omega⟩ ∧
    (candidate parameters hL m hcap₁ hcap₂).data.incidence.portSide port =
      (if slot.val < 2 then .top else .bottom) := by
  dsimp only
  constructor
  · change candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂
      ((equation588CandidateRawIncidence (sequence parameters hL m hcap₁ hcap₂)).portAtom _) = _
    rw [equation588CandidateRawPort_atom]
    change candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ (equation588CandidateRawAtom
      (sequence := sequence parameters hL m hcap₁ hcap₂)
      (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2)
      ((RawIncidence.disjointUnion
        (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
        RawIncidence.emptyLineIncidence).portAtom _)) = _
    rw [RawIncidence.disjointUnion_portAtom_inl, RawIncidence.disjointUnion_portAtom_inl,
      ToyPathCore.port_atom]
    exact candidateAtomEquivEventIndex_upper_core parameters hL m hcap₁ hcap₂ atom
  · change (equation588CandidateRawIncidence (sequence parameters hL m hcap₁ hcap₂)).portSide _ = _
    rw [equation588CandidateRawPort_side]
    change (RawIncidence.disjointUnion
      (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
      RawIncidence.emptyLineIncidence).portSide _ = _
    rw [RawIncidence.disjointUnion_portSide_inl, RawIncidence.disjointUnion_portSide_inl,
      ToyPathCore.port_side]

/-- Every isolated source port is at the isolated original event and keeps
its own free-piece side, read on the original retained port. -/
theorem candidatePortEvent_isolated (source : ToyPathIsolated.piece.Port) :
    let port := equation588CandidateRawPort
      (sequence := sequence parameters hL m hcap₁ hcap₂)
      (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2)
      (RawIncidence.inrPort (ToyPathCore.raw m) ToyPathIsolated.piece source)
    candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂
      ((candidate parameters hL m hcap₁ hcap₂).data.incidence.portAtom port) = Sum.inr () ∧
    (candidate parameters hL m hcap₁ hcap₂).data.incidence.portSide port =
      ToyPathIsolated.piece.portSide source := by
  dsimp only
  constructor
  · change candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂
      ((equation588CandidateRawIncidence (sequence parameters hL m hcap₁ hcap₂)).portAtom _) = _
    rw [equation588CandidateRawPort_atom]
    change candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ (equation588CandidateRawAtom
      (sequence := sequence parameters hL m hcap₁ hcap₂)
      (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2)
      ((RawIncidence.disjointUnion (ToyPathCore.raw m) ToyPathIsolated.piece).portAtom _)) = _
    rw [RawIncidence.disjointUnion_portAtom_inr]
    exact candidateAtomEquivEventIndex_isolated parameters hL m hcap₁ hcap₂ _
  · change (equation588CandidateRawIncidence (sequence parameters hL m hcap₁ hcap₂)).portSide _ = _
    rw [equation588CandidateRawPort_side]
    exact RawIncidence.disjointUnion_portSide_inr _ _ source

end

end Boltzmann.Molecule.ToyPathSequence
