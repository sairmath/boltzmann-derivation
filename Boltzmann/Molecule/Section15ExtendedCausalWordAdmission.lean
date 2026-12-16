module

public import Boltzmann.Molecule.Section15CausalWordGate
public import Boltzmann.Molecule.ActualCollisionWordOpenGapGate

/-!
# Preserve an actual E word when its literal preceding-event gates hold

Source: Definitions 4.3 and 4.6 and Appendix A of arXiv:2408.07818v3.
This gate-only induction uses the SAME word, selected times and physical
updates. The initial past is extended by precisely its take-prefix;
no unordered-word identification or equal-length substitution is used.
Application to actual E histories separately proves these static gates
from their original component caps and supplies the genuine canonical
open-gap word. No output equality or error estimate is assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
noncomputable section

/-- The same all-pair word is causally admitted once each original event
is enabled on its exact accumulated original past. -/
theorem section15CausalWordGate_of_extended_prefix_gates
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (start stop : ℝ) (phases : Definition73LinePhaseConfiguration d M)
    (extended : definition73ActualCollisionWordOpenGapGate he word start stop phases)
    (enabled : ∀ index : Fin word.length,
      section15LineWordPairEnabled reading Lambda Gamma (past ++ word.take index.val)
        (word.get index).1.1 (word.get index).1.2) :
    section15CausalWordGate he reading Lambda Gamma word past start stop phases := by
  induction word generalizing past start phases with
  | nil => exact section15CausalOpenGapGate_of_extended reading Lambda Gamma past extended
  | cons pair word ih =>
    have headEnabled : section15LineWordPairEnabled reading Lambda Gamma past pair.1.1 pair.1.2 := by
      simpa only [List.take_zero, List.append_nil, List.get_eq_getElem, List.getElem_cons_zero] using
        enabled ⟨0, by simp only [List.length_cons]; omega⟩
    have tailEnabled : ∀ index : Fin word.length,
        section15LineWordPairEnabled reading Lambda Gamma ((past ++ [pair]) ++ word.take index.val)
          (word.get index).1.1 (word.get index).1.2 := by
      intro index
      have next := enabled ⟨index.val + 1, by simp only [List.length_cons]; omega⟩
      simpa only [List.take_succ_cons, List.get_eq_getElem, List.getElem_cons_succ,
        List.append_assoc, List.cons_append, List.nil_append] using next
    exact ⟨headEnabled, extended.1, extended.2.1, extended.2.2.1,
      section15CausalOpenGapGate_of_extended reading Lambda Gamma past extended.2.2.2.1,
      ih (past ++ [pair]) _ _ extended.2.2.2.2 tailEnabled⟩

end
end Boltzmann.Molecule

