module

public import Boltzmann.HardSphere.Definition514CrossSlotInitialLinkWitness
public import Boltzmann.HardSphere.Definition514MarkedInitialLinkCoverageInvariance
public import Boltzmann.HardSphere.Definition514AssembledInitialLinkCoverage
public import Boltzmann.HardSphere.Definition514OuterClassChoiceSection

/-!
# First-layer noninjectivity of the current unrestricted marked decoder

Definition 3.1(3), printed p. 26, stores initial links as genuine molecule
data. The current incidence-generated complete-component carrier can put
the two endpoints of an initial link in different canonical slots. The
actual first-layer witness has precisely such a link. In contrast, the
existing finite-assembly section of the equation-(5.61) decoder has every
original link internal to one of its actual canonical slots.

This coverage property is invariant under the existing genuine marked
isomorphisms. Consequently the witness class differs from its actual
section-after-decoder image, while the existing section right-inverse law
makes their decoder images equal. No second molecule is chosen or assumed:
it is exactly the already constructed section.

This is a theorem about the CURRENT unrestricted marked-model decoder at
layer one, Lambda two, Gamma one and root labels {1, 2}. It is not a claim
that the paper's component convention or Proposition 5.16 is false. It does
not concern the separate physical zero-link carrier, the physical H0
incident-line requirement, or layers other than one. No weighted identity
or operator nonimplication is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Definition514MarkedExactFAtRootIso

noncomputable section

/-- The actual section cannot recover the cross-slot initial-link witness
as an original marked molecule class: its original links satisfy a genuine
isomorphism-invariant coverage property which that witness violates. -/
theorem definition514Equation561MarkedClassChoiceSection_decode_crossSlot_ne :
    definition514Equation561MarkedClassChoiceSection
        (definition514Equation561MarkedClassChoiceDecoder
          { Lambda := 2, Gamma := 1 } 1 {1, 2}
          (definition514MarkedExactFAtRootClass
            { Lambda := 2, Gamma := 1 } 1 {1, 2}
            definition514CrossSlotInitialLinkMarkedWitness)) ≠
      definition514MarkedExactFAtRootClass
        { Lambda := 2, Gamma := 1 } 1 {1, 2}
        definition514CrossSlotInitialLinkMarkedWitness := by
  let choice := definition514Equation561MarkedClassChoiceDecoder
    { Lambda := 2, Gamma := 1 } 1 {1, 2}
    (definition514MarkedExactFAtRootClass
      { Lambda := 2, Gamma := 1 } 1 {1, 2}
      definition514CrossSlotInitialLinkMarkedWitness)
  let realization := definition514Equation561IndependentRHSRealizationOf
    (definition514Equation561IndependentRHSOfClassChoice choice)
  let ambient :=
    (definition514Equation561ActualPermutationRobustReconstruction realization).ambient
  intro equal
  have sameClass : definition514MarkedExactFAtRootClass
      { Lambda := 2, Gamma := 1 } 1 {1, 2} ambient =
        definition514MarkedExactFAtRootClass
          { Lambda := 2, Gamma := 1 } 1 {1, 2}
          definition514CrossSlotInitialLinkMarkedWitness := equal
  obtain ⟨iso⟩ :=
    (definition514MarkedExactFAtRootClass_eq_iff
      { Lambda := 2, Gamma := 1 } 1 {1, 2}
      ambient definition514CrossSlotInitialLinkMarkedWitness).mp sameClass
  have covered := iso.linksInternal_canonicalParts_iff.mpr
    (definition514Equation561ActualPermutationRobustReconstruction_links_internal
      realization)
  obtain ⟨link, uncovered⟩ :=
    definition514CrossSlotInitialLinkMarkedWitness_has_uncovered_link
  obtain ⟨part, internal⟩ := covered link
  exact uncovered part internal

/-- The existing unrestricted first-layer marked-class decoder is not
injective. Its own section and the concrete cross-link witness provide the
distinct classes with exactly the same complete independent class choice. -/
theorem definition514Equation561MarkedClassChoiceDecoder_not_injective_firstLayer :
    ¬ Function.Injective
      (definition514Equation561MarkedClassChoiceDecoder
        { Lambda := 2, Gamma := 1 } 1 {1, 2}) := by
  intro injective
  apply definition514Equation561MarkedClassChoiceSection_decode_crossSlot_ne
  apply injective
  exact definition514Equation561MarkedClassChoiceSection_rightInverse
    (parameters := { Lambda := 2, Gamma := 1 }) (ell := 1) (Q := {1, 2})
    (definition514Equation561MarkedClassChoiceDecoder
      { Lambda := 2, Gamma := 1 } 1 {1, 2}
      (definition514MarkedExactFAtRootClass
        { Lambda := 2, Gamma := 1 } 1 {1, 2}
        definition514CrossSlotInitialLinkMarkedWitness))

end

end Boltzmann.HardSphere
