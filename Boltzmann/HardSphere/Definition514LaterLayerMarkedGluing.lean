module

public import Boltzmann.HardSphere.Definition514ComponentFamilyMarkedIsoGluing

/-!
# Marked component gluing away from physical layer one

Definition 3.1(3), printed p. 26, permits initial links only when the
lowest physical layer equals one. Definition 5.7, printed p. 41, has a
single physical layer `ell`. The actual exact-F predicate therefore gives
`bounds.ellLo = ell`, not a shifted or shortened layer convention.

For `ell ≠ 1`, these original conditions force the entire original link
carrier to be empty. Both link-coverage obligations in marked component
gluing are consequently derived. Genuine local labeled isomorphisms and
their previous-marking compatibility remain the inputs to the construction.

This result does not cover layer one. It neither removes the initial-link
boundary for arbitrary marked exact-F objects nor establishes unrestricted
outer decoder injectivity or the paper's factorization identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- Every original initial-link identity is absent for an actual exact-F
representative whose unique physical layer differs from one. -/
theorem definition57ExactFAtRoot_linkFinset_eq_empty_of_layer_ne_one
    (M : Definition57ExactFAtRoot parameters ell Q) (hell : ell ≠ 1) :
    M.1.data.incidence.linkFinset = ∅ := by
  have lowest : M.1.data.layers.bounds.ellLo = ell := M.2.1.2.1.1
  apply M.1.wellFormed.initialLinkWellFormed.linkFinset_eq_empty_of_ellLo_ne_one
  intro lowestOne
  exact hell (lowest.symm.trans lowestOne)

/-- The actual original link carrier is covered by the canonical component
slots away from layer one, because that entire carrier is empty. -/
theorem definition514ComponentLinksInternal_of_layer_ne_one
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (hell : ell ≠ 1) :
    ∀ link : M.1.data.incidence.Link,
      ∃ part : Option (Definition514SingleRoot M Hprev),
        M.1.data.InitialLinkInternalToMoleculeComponents
          (definition514ActualComponentSet M Hprev part) link := by
  intro link
  exact False.elim (Finset.eq_empty_iff_forall_notMem.mp
    (definition57ExactFAtRoot_linkFinset_eq_empty_of_layer_ne_one M hell)
    link (M.1.data.incidence.mem_linkFinset link))

/-- Genuine marked component gluing at `ell ≠ 1`, with both complete
original-link coverage obligations proved rather than assumed. Layer one
is deliberately excluded; local root-label and marking laws are unchanged. -/
def definition514ComponentFamilyMarkedIsoOfLayerNeOne
    (source target : Definition514MarkedExactFAtRoot parameters ell Q)
    (hell : ell ≠ 1)
    (partEquiv : Option (Definition514SingleRoot source.molecule source.previousLabels) ≃
      Option (Definition514SingleRoot target.molecule target.previousLabels))
    (componentIso : ∀ part :
        Option (Definition514SingleRoot source.molecule source.previousLabels),
      LabeledMoleculeIso
        (definition514ComponentPart source.molecule source.previousLabels part)
        (definition514ComponentPart target.molecule target.previousLabels (partEquiv part)))
    (componentPrevious_mem : ∀ part line,
      (definition514ComponentPart target.molecule target.previousLabels (partEquiv part)).labels
          ((componentIso part).dataIso.incidenceIso.lineEquiv line) ∈ target.previousLabels ↔
        (definition514ComponentPart source.molecule source.previousLabels part).labels line ∈
          source.previousLabels) :
    Definition514MarkedExactFAtRootIso source target :=
  definition514ComponentFamilyMarkedIsoOfInternalLinkCoverage source target
    partEquiv componentIso componentPrevious_mem
    (definition514ComponentLinksInternal_of_layer_ne_one
      source.molecule source.previousLabels hell)
    (definition514ComponentLinksInternal_of_layer_ne_one
      target.molecule target.previousLabels hell)

end

end Boltzmann.HardSphere
