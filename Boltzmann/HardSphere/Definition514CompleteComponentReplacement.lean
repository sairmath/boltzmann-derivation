module

public import Boltzmann.HardSphere.Definition514NormalizedSeparableOperatorProduct
public import Boltzmann.HardSphere.Definition514ComponentProductFlowConjugacy

/-!
# Complete ordered block replacement reconstructs the actual configuration

The exact component reader/replacement identities show that replacing every
component in any complete list reconstructs the existing dependent-family
configuration equivalence. The proof keeps the actual paper list and its
empty residual slot. It does not commute operators, assume an input tensor,
or identify any physical flow or indicator. This is the coordinate bridge
between ordered arbitrary-input local transport and the ambient fiber sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence) (d : ℕ)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (input : (part : Option (Definition514SingleRoot M Hprev)) →
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount)

/-- A block reader after sequential replacement is the supplied block if
visited, and its original value otherwise. Repeated visits use the same
supplied block, so no nodup assumption is needed for this coordinate fact. -/
theorem definition514ReadComponentConfiguration_foldl_replace
    (parts : List (Option (Definition514SingleRoot M Hprev)))
    (selected : Option (Definition514SingleRoot M Hprev))
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    definition514ReadComponentConfiguration M Hprev ambientLabels d selected
        (componentLabels selected)
        (parts.foldl (fun current part =>
          definition514ReplaceComponentConfiguration M Hprev ambientLabels d
            part (componentLabels part) (input part) current) z) =
      if selected ∈ parts then input selected
      else definition514ReadComponentConfiguration M Hprev ambientLabels d
        selected (componentLabels selected) z := by
  induction parts generalizing z with
  | nil => simp only [List.foldl_nil, List.not_mem_nil, ite_false]
  | cons first rest ih =>
      simp only [List.foldl_cons]
      rw [ih]
      by_cases member : selected ∈ rest
      · simp only [member, ite_true, List.mem_cons, or_true]
      · by_cases equal : selected = first
        · subst selected
          simp only [member, ite_false, List.mem_cons, true_or, ite_true,
            definition514ReadComponentConfiguration_replace_self]
        · simp only [member, ite_false, List.mem_cons, equal, false_or]
          exact definition514ReadComponentConfiguration_replace_other
            M Hprev ambientLabels d selected first equal
              (componentLabels selected) (componentLabels first) (input first) z

/-- Visiting every actual component reconstructs the original normalized
configuration through the existing family equivalence, independently of
the initial ambient point. No replacement of the dependent carrier occurs. -/
theorem definition514CompleteComponentReplacement_eq_familyReconstruction
    (parts : List (Option (Definition514SingleRoot M Hprev)))
    (complete : ∀ part, part ∈ parts)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    definition51FullConfigurationEquiv d M.1.data.incidence.lineCount
        (parts.foldl (fun current part =>
          definition514ReplaceComponentConfiguration M Hprev ambientLabels d
            part (componentLabels part) (input part) current) z) =
      (definition514ComponentConfigurationFamilyEquiv (d := d) M Hprev
        ambientLabels componentLabels).symm input := by
  apply (definition514ComponentConfigurationFamilyEquiv (d := d) M Hprev
    ambientLabels componentLabels).injective
  rw [Equiv.apply_symm_apply]
  funext part
  change definition514ReadComponentConfiguration M Hprev ambientLabels d
    part (componentLabels part) _ = input part
  exact (definition514ReadComponentConfiguration_foldl_replace M Hprev
    ambientLabels d componentLabels input parts part z).trans
      (ite_eq_left (complete part))

/-- The exact singles-first, residual-last paper list reconstructs all
supplied component configurations; even an empty residual is retained. -/
theorem definition514PaperComponentReplacement_eq_familyReconstruction
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    definition51FullConfigurationEquiv d M.1.data.incidence.lineCount
        ((definition514PaperComponentOrder M Hprev).foldl (fun current part =>
          definition514ReplaceComponentConfiguration M Hprev ambientLabels d
            part (componentLabels part) (input part) current) z) =
      (definition514ComponentConfigurationFamilyEquiv (d := d) M Hprev
        ambientLabels componentLabels).symm input :=
  definition514CompleteComponentReplacement_eq_familyReconstruction M Hprev
    ambientLabels d componentLabels input (definition514PaperComponentOrder M Hprev)
      (definition514PaperComponentOrder_spec M Hprev).2.2.1 z

end

end Boltzmann.HardSphere
