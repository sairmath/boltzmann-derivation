module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateFacts
public import Boltzmann.Molecule.Cutting.ToyPathCompressionExists

/-!
# Original candidate line labels as actual trajectory particles

The candidate's already proved label image is the literal interval
`[1, 2*m+4]`. Subtracting one from the existing injective physical labeling
therefore gives an explicit bijection to the native appended particle
carrier. Surjectivity uses membership of each specified positive label,
not equality of carrier sizes. Original source-line and compression-edge
readers retain their exact labels.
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

private theorem candidate_label_bounds
    (line : (candidate parameters hL m hcap₁ hcap₂).data.incidence.Line) :
    1 ≤ (candidate parameters hL m hcap₁ hcap₂).labels line ∧
      (candidate parameters hL m hcap₁ hcap₂).labels line ≤ 2 * m + 4 := by
  have h := ((candidate parameters hL m hcap₁ hcap₂).labels.mem_labelSet _).mpr ⟨line, rfl⟩
  rw [candidate_labelSet] at h
  exact Finset.mem_Icc.mp h

/-- Each original candidate line maps to its actual positive physical
label minus one in the native core-then-two-particle carrier. -/
def candidateLineEquivParticle :
    (candidate parameters hL m hcap₁ hcap₂).data.incidence.Line ≃ Fin ((2 * m + 2) + 2) := by
  let forward (line : (candidate parameters hL m hcap₁ hcap₂).data.incidence.Line) :
      Fin ((2 * m + 2) + 2) :=
    ⟨(candidate parameters hL m hcap₁ hcap₂).labels line - 1, by
      have := candidate_label_bounds parameters hL m hcap₁ hcap₂ line
      omega⟩
  apply Equiv.ofBijective forward
  constructor
  · intro first second heq
    apply (candidate parameters hL m hcap₁ hcap₂).labels.injective
    have hfirst := candidate_label_bounds parameters hL m hcap₁ hcap₂ first
    have hsecond := candidate_label_bounds parameters hL m hcap₁ hcap₂ second
    have hvalue := congrArg Fin.val heq
    change _ - 1 = _ - 1 at hvalue
    omega
  · intro particle
    have hmem : particle.val + 1 ∈ (candidate parameters hL m hcap₁ hcap₂).labels.labelSet := by
      rw [candidate_labelSet]
      apply Finset.mem_Icc.mpr
      have := particle.isLt
      omega
    obtain ⟨line, hlabel⟩ :=
      ((candidate parameters hL m hcap₁ hcap₂).labels.mem_labelSet _).mp hmem
    refine ⟨line, Fin.ext ?_⟩
    change (candidate parameters hL m hcap₁ hcap₂).labels line - 1 = particle.val
    rw [hlabel]
    omega

/-- The map retains each original positive particle label exactly. -/
theorem candidateLineEquivParticle_label
    (line : (candidate parameters hL m hcap₁ hcap₂).data.incidence.Line) :
    (candidateLineEquivParticle parameters hL m hcap₁ hcap₂ line).val + 1 =
      (candidate parameters hL m hcap₁ hcap₂).labels line := by
  change _ - 1 + 1 = _
  have := candidate_label_bounds parameters hL m hcap₁ hcap₂ line
  omega

/-- Every tagged source line keeps its original source-piece physical label
after the native candidate pushout and actual particle map. -/
theorem candidateLineEquivParticle_piece_label
    (piece : PositiveCumulantLayerIndex 2)
    (line : ((sequence parameters hL m hcap₁ hcap₂).pieces piece).1.data.incidence.Line) :
    (candidateLineEquivParticle parameters hL m hcap₁ hcap₂
      (equation588PieceLineToCandidateRaw (sequence parameters hL m hcap₁ hcap₂)
        piece line)).val + 1 =
      ((sequence parameters hL m hcap₁ hcap₂).pieces piece).1.labels line := by
  rw [candidateLineEquivParticle_label]
  exact equation588CandidateLineLabeling_mk (sequence parameters hL m hcap₁ hcap₂)
    (inheritedLabelKernel parameters hL m hcap₁ hcap₂) ⟨piece, line⟩

/-- A native port's actual final edge keeps its actual source owner label,
including ports whose edges undergo original boundary compression. -/
theorem candidateLineEquivParticle_port_label
    (piece : PositiveCumulantLayerIndex 2)
    (port : ((sequence parameters hL m hcap₁ hcap₂).pieces piece).1.data.incidence.Port) :
    (candidateLineEquivParticle parameters hL m hcap₁ hcap₂
      ((candidate parameters hL m hcap₁ hcap₂).data.incidence.lineOfEdge
        (equation588CandidateRawPortTargetEdge
          (sequence := sequence parameters hL m hcap₁ hcap₂) piece port))).val + 1 =
      ((sequence parameters hL m hcap₁ hcap₂).pieces piece).1.labels
        (((sequence parameters hL m hcap₁ hcap₂).pieces piece).1.data.incidence.lineOfEdge
          (((sequence parameters hL m hcap₁ hcap₂).pieces piece).1.data.incidence.portEdge port)) := by
  rw [candidateLineEquivParticle_label]
  change equation588CandidateLineLabeling _ _
    ((equation588CandidateRawIncidence _).lineOfEdge _) = _
  rw [equation588CandidateRawPortTargetEdge_owner]
  exact equation588CandidateLineLabeling_mk (sequence parameters hL m hcap₁ hcap₂)
    (inheritedLabelKernel parameters hL m hcap₁ hcap₂) _

/-- An original core compression bond is assigned its original physical
rank in the left native block of the appended trajectory. -/
theorem candidateLineEquivParticle_coreCompressionBond
    (line : (ToyPathCore.raw m).Line) :
    candidateLineEquivParticle parameters hL m hcap₁ hcap₂
      ((candidate parameters hL m hcap₁ hcap₂).data.incidence.lineOfEdge
        (equation588CandidateRawCompressionBondEdge
          (coreCompressionBond parameters hL m hcap₁ hcap₂ line))) =
      Fin.castAdd 2 line.val := by
  apply Fin.ext
  have h := candidateLineEquivParticle_label parameters hL m hcap₁ hcap₂
    ((candidate parameters hL m hcap₁ hcap₂).data.incidence.lineOfEdge
      (equation588CandidateRawCompressionBondEdge
        (coreCompressionBond parameters hL m hcap₁ hcap₂ line)))
  have hlabel := h.trans (coreCompressionBond_label parameters hL m hcap₁ hcap₂ line)
  simpa only [Fin.val_castAdd] using Nat.add_right_cancel hlabel

end

end Boltzmann.Molecule.ToyPathSequence
