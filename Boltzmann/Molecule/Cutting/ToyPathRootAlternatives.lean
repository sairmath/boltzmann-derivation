module

public import Boltzmann.Molecule.Cutting.ToyPathRootAlternativesEndpoints
public import Boltzmann.Molecule.Cutting.ToyPathRootCycle

/-!
# Every original path root satisfies the literal closed-prefix alternative

The bottom roots use actual first-piece descent. At the top, inherited
labels classify the root carrier into the main root and the two original
empty continuations. The main root meets the actual native-candidate cycle;
the two extra roots meet each other at their original lower isolated atom.
No upper-atom premise, new cycle definition or physical realization is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere

noncomputable section

/-- The exact closed-prefix distinct-root/cycle alternative of Proposition
10.4(9), for every actual root in every physical layer of this candidate.
The original initial-link alternative is unnecessary because H0 is empty. -/
theorem candidate_root_prefix_alternative
    (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
    (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
    (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2) (hm : 1 ≤ m)
    (orientation : (candidate parameters hL m hcap₁ hcap₂).data.incidence.BondOrientationWellFormed)
    (layer : AtomLayer (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds)
    (line : (candidate parameters hL m hcap₁ hcap₂).data.incidence.Line)
    (hroot : line ∈ (candidate parameters hL m hcap₁ hcap₂).data.layers.linesCrossingAt layer) :
    (∃ other ∈ (candidate parameters hL m hcap₁ hcap₂).data.layers.linesCrossingAt layer,
      other ≠ line ∧ (candidate parameters hL m hcap₁ hcap₂).data.incidence.LinesConnectedVia
        ((candidate parameters hL m hcap₁ hcap₂).data.layers.toySelectedAtoms
          (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.bottom layer) line other) ∨
    (candidate parameters hL m hcap₁ hcap₂).data.incidence.LineConnectedToCycleWithin orientation
      ((candidate parameters hL m hcap₁ hcap₂).data.layers.toySelectedAtoms
        (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.bottom layer) line := by
  let M := candidate parameters hL m hcap₁ hcap₂
  have hcases : layer = M.data.layers.bounds.bottom ∨ layer = M.data.layers.bounds.top := by
    have h := Finset.mem_Icc.mp layer.2
    change 1 ≤ layer.1 ∧ layer.1 ≤ 2 at h
    rcases (show layer.1 = 1 ∨ layer.1 = 2 by omega) with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  rcases hcases with rfl | rfl
  · exact Or.inl (candidate_bottom_root_prefix parameters hL m hcap₁ hcap₂ line hroot)
  · rcases (candidate_top_crossing_iff_label parameters hL m hcap₁ hcap₂ line).mp hroot with
      hlabel | hlabel | hlabel
    · exact Or.inr (candidate_label_one_line_cycle parameters hL m hcap₁ hcap₂ hm
        orientation line hlabel)
    · have hname : line = candidateFirstEmptyLine parameters hL m hcap₁ hcap₂ :=
        M.labels.injective (hlabel.trans (candidateFirstEmptyLine_label parameters hL m hcap₁ hcap₂).symm)
      rw [hname]
      refine Or.inl ⟨candidateSecondEmptyLine parameters hL m hcap₁ hcap₂, ?_,
        (candidateEmptyLines_ne parameters hL m hcap₁ hcap₂).symm,
        candidateEmptyLines_connected_prefix parameters hL m hcap₁ hcap₂⟩
      exact (candidate_top_crossing_iff_label parameters hL m hcap₁ hcap₂ _).mpr
        (Or.inr (Or.inr (candidateSecondEmptyLine_label parameters hL m hcap₁ hcap₂)))
    · have hname : line = candidateSecondEmptyLine parameters hL m hcap₁ hcap₂ :=
        M.labels.injective (hlabel.trans (candidateSecondEmptyLine_label parameters hL m hcap₁ hcap₂).symm)
      rw [hname]
      refine Or.inl ⟨candidateFirstEmptyLine parameters hL m hcap₁ hcap₂, ?_,
        candidateEmptyLines_ne parameters hL m hcap₁ hcap₂, ?_⟩
      · exact (candidate_top_crossing_iff_label parameters hL m hcap₁ hcap₂ _).mpr
          (Or.inr (Or.inl (candidateFirstEmptyLine_label parameters hL m hcap₁ hcap₂)))
      · exact M.data.incidence.linesConnectedVia_symm _
          (candidateEmptyLines_connected_prefix parameters hL m hcap₁ hcap₂)

end
end Boltzmann.Molecule.ToyPathSequence
