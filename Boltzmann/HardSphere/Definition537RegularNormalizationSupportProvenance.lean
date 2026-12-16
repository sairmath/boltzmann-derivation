module

public import Boltzmann.HardSphere.Definition537RealizedRangeNormalizationTransport
public import Boltzmann.HardSphere.Definition537RealizedRegularSubsetPointwiseCovariance

/-!
# Provenance of the regular equation-(5.37) support hypothesis

The regular branch of the equation-(5.37) covariance reduction was stated with
`Definition537PhysicalPaperRootRealizedRegularNormalizationSupport` as an
explicit hypothesis: the ambient label action has to preserve membership in the
range of the paper-root pair-to-retained map.  It was recorded as unproved,
with a note that discharging it would need an ambient action on the
equation-(5.25) created classes together with functoriality of the chosen
equation-(5.26) split.

That is now carried out, and the hypothesis follows.  This module supplies it.

Read the result carefully.  Nothing here is unconditional.  The support
condition stops being an assumption of its own, but only by being derived from
the creation-trace transport obligation, which enters as the two named
hypotheses that record it at the level of an existential and at the level of raw
split data.  Those two are one obligation seen twice, not two independent
inputs.  So the honest description is that one assumption has been replaced by a
more primitive one, not that an assumption has been removed: the count does not
go down, and no conditional boundary has become an unconditional theorem.

What is gained is that the surviving obligation sits at equations
(5.25)--(5.26), where the paper has actual content -- relabel a physical base
and carry its schedule, creation trace, and restriction realization along --
rather than being a `Set.range` condition in the (5.37) layer with no visible
mathematical handle.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false

noncomputable section

/-- The regular equation-(5.37) support-transport condition, derived from the
creation-trace transport obligation.

The two hypotheses are indexed by the permutation because the support condition
quantifies over it internally.  Both record the same obligation: relabeling a
physical base and transporting its schedule, creation trace, and restriction
realization. -/
theorem definition537PhysicalPaperRootRealizedRegularNormalizationSupport_of_createdTransport
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {n : ℕ} {s_le_ambient : s ≤ s + n}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient)
    (invariant : ∀ (sigma : Equiv.Perm ℕ),
      Definition537AmbientNormalizationPermutation (s + n) s sigma →
        Definition510Equation525PhysicalCreatedPredicateAmbientInvariant
          (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i)
          s_le_ambient sigma)
    (transport : ∀ (sigma : Equiv.Perm ℕ)
      (admissible :
        Definition537AmbientNormalizationPermutation (s + n) s sigma),
      Definition510Equation526PhysicalSplitAmbientTransport
        (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i)
        s_le_ambient sigma admissible (invariant sigma admissible)) :
    Definition537PhysicalPaperRootRealizedRegularNormalizationSupport source := by
  intro retained sigma admissible realized
  obtain ⟨pairClass, retained_eq⟩ := realized
  refine ⟨Definition510Equation517PhysicalPaperRootRealizedRegularPairClass.normalize
    admissible (invariant sigma admissible) (transport sigma admissible)
    pairClass, ?_⟩
  refine Subtype.ext ?_
  refine Eq.trans
    (definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained_normalize
      admissible (invariant sigma admissible) (transport sigma admissible)
      pairClass) ?_
  exact congrArg
    (fun candidate :
        Definition510Equation517PhysicalRegularRetainedClass
          (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) ↦
      Definition510Equation517PhysicalRetainedClass.normalize candidate.1 sigma
        admissible)
    retained_eq

end

end Boltzmann.HardSphere
