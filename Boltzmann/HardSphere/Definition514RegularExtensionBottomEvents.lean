module

public import Boltzmann.HardSphere.Definition514AssociatedRegularDomainFactorization
public import Boltzmann.HardSphere.Definition514AssociatedBottomCoordinates
public import Boltzmann.Molecule.Definition73ResidualDiracTimeEventMass

/-!
# Exact regular-extension bottom events on actual Definition-5.14 parts

Locked source: arXiv:2408.07818v3, Definition 5.14 and the complete-component
decomposition preceding (5.58)--(5.61), printed pages 49 and 52--53;
Definition 7.3, Remark 7.4 and the bottom-conditioned construction in
Proposition 7.5, printed pages 64--67.

The original existential regular-extension event in the whole strict real
time domain is exactly the inverse image of the product of the events on
the actual residual and single-root components. The forward direction
restricts the same original state. The reverse direction assembles genuine
component states using the proved inverse state chart, including all original
bottom ends, empty lines and the empty residual part. No existence witness,
fullness, diameter positivity, total chronological order or schedule agreement
is assumed. This is a regular-extension identity, not a physical molecule
indicator identity or a closure of Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ}
    (sourcePresentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (componentPresentations : ∀ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Definition73AtomBranchPresentationFamily)

/-- A literal original bottom admits a complete regular extension in the
whole strict domain exactly when every actual component bottom does. -/
theorem definition514_mem_regularTimeExtensionBottomSet_iff_components
    (tau : PositiveLayerWidth) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M.1.data.incidence) :
    bottom ∈ definition73RegularTimeExtensionBottomSet sourcePresentations epsilon
        (definition73RealAssociatedTimeDomain M.1.data.layers tau) ↔
      ∀ part : Option (Definition514SingleRoot M Hprev),
        definition514AssociatedBottomMeasurableEquiv M Hprev d bottom part ∈
          definition73RegularTimeExtensionBottomSet (componentPresentations part) epsilon
            (definition73RealAssociatedTimeDomain
              (definition514ComponentPart M Hprev part).data.layers tau) := by
  classical
  let stateChart := definition514AssociatedStateMeasurableEquiv M Hprev d
  let bottomChart := definition514AssociatedBottomMeasurableEquiv M Hprev d
  constructor
  · rintro ⟨state, sameBottom, regular, timeDomain⟩ part
    have localDomain :=
      (definition514RegularTimeDomain_iff_componentRegularDomains M Hprev
        sourcePresentations componentPresentations state tau epsilon).mp
          ⟨timeDomain, regular⟩ part
    refine ⟨stateChart state part, ?_, ?_, ?_⟩
    · exact (definition514AssociatedStateMeasurableEquiv_bottom M Hprev d state part).trans
        (congrArg (fun boundary => bottomChart boundary part) sameBottom)
    · simpa only [stateChart, definition514AssociatedStateMeasurableEquiv_apply]
        using localDomain.2
    · simpa only [stateChart, definition514AssociatedStateMeasurableEquiv_apply]
        using localDomain.1
  · intro components
    change ∀ part : Option (Definition514SingleRoot M Hprev),
      ∃ state : Definition73AllEdgeRealAssociatedVariables d
          (definition514ComponentPart M Hprev part).data.incidence,
        definition73BottomEndPhaseRestriction state.1 = bottomChart bottom part ∧
          (∀ atom, state ∈
            (componentPresentations part atom).definition73RegularContactStateSet epsilon) ∧
          state.2 ∈ definition73RealAssociatedTimeDomain
            (definition514ComponentPart M Hprev part).data.layers tau at components
    choose states sameBottom regular timeDomain using components
    let assembled := stateChart.symm states
    have assembledBottom : definition73BottomEndPhaseRestriction assembled.1 = bottom :=
      (definition514AssociatedStateMeasurableEquiv_symm_bottom_iff
        M Hprev d states bottom).mpr sameBottom
    have reader (part : Option (Definition514SingleRoot M Hprev)) :
        (definition514ActualComponentRestriction M Hprev part
          ).pullbackAllEdgeRealAssociatedState assembled = states part :=
      (definition514AssociatedStateMeasurableEquiv_apply
        M Hprev d assembled part).symm.trans
          (congrFun (stateChart.apply_symm_apply states) part)
    have assembledDomain :
        assembled.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau ∧
          ∀ atom, assembled ∈
            (sourcePresentations atom).definition73RegularContactStateSet epsilon := by
      apply (definition514RegularTimeDomain_iff_componentRegularDomains M Hprev
        sourcePresentations componentPresentations assembled tau epsilon).mpr
      intro part
      change ((definition514ActualComponentRestriction M Hprev part
        ).pullbackAllEdgeRealAssociatedState assembled).2 ∈ _ ∧ _
      rw [reader part]
      exact ⟨timeDomain part, regular part⟩
    exact ⟨assembled, assembledBottom, assembledDomain.2, assembledDomain.1⟩

/-- The original regular-extension event is the exact preimage of the
component-event product under the unchanged all-bottom coordinate chart.
The product retains the genuine residual part and every single-root part. -/
theorem definition514RegularTimeExtensionBottomSet_eq_components
    (tau : PositiveLayerWidth) (epsilon : ℝ) :
    definition73RegularTimeExtensionBottomSet (d := d) sourcePresentations epsilon
        (definition73RealAssociatedTimeDomain M.1.data.layers tau) =
      (definition514AssociatedBottomMeasurableEquiv M Hprev d) ⁻¹'
        Set.pi Set.univ (fun part : Option (Definition514SingleRoot M Hprev) =>
          definition73RegularTimeExtensionBottomSet (componentPresentations part) epsilon
            (definition73RealAssociatedTimeDomain
              (definition514ComponentPart M Hprev part).data.layers tau)) := by
  ext bottom
  change bottom ∈ definition73RegularTimeExtensionBottomSet sourcePresentations epsilon
      (definition73RealAssociatedTimeDomain M.1.data.layers tau) ↔
    ∀ part, part ∈ Set.univ →
      definition514AssociatedBottomMeasurableEquiv M Hprev d bottom part ∈
        definition73RegularTimeExtensionBottomSet (componentPresentations part) epsilon
          (definition73RealAssociatedTimeDomain
            (definition514ComponentPart M Hprev part).data.layers tau)
  simp only [Set.mem_univ, true_implies]
  exact definition514_mem_regularTimeExtensionBottomSet_iff_components
    M Hprev sourcePresentations componentPresentations tau epsilon bottom

end

end Boltzmann.HardSphere
