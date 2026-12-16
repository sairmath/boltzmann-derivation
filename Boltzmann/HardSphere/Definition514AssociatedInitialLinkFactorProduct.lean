module

public import Boltzmann.HardSphere.Definition514InitialLinkProductPartition
public import Boltzmann.Molecule.ComponentRestrictionInitialLinkFactor

/-!
# Actual initial-link factors with the complete cross-part remainder

Locked source: arXiv:2408.07818v3, Definition 3.22(2), equation (3.9),
printed pp. 32--33; the complete-component decomposition in Definition
5.14 and Proposition 5.16, pp. 49--53; and equation (7.8), pp. 64--65.

The original initial-link factor is exactly the product of the actual
local initial-link factors AND the explicit product over cross-part links.
Each local factor inherits the SAME source per-link boundary convention
through the actual inverse link decoder. Independent normalized source
and component labels read the actual bottom phases and require no
alignment premise. Termwise distance/factor covariance is proved before
using the exact carrier partition; no termwise claim is inferred from
an aggregate identity.

All original links remain, including links joining distinct canonical
parts, diagonal endpoint pairs and links on empty lines. The factors are
the actual real equation-(3.9) values, not Boolean indicators. Arbitrary
epsilon and all-edge real states are allowed; no fullness, time-domain,
prescribed-flow or independent-observable factorization is assumed.
For positive epsilon at most one, the explicit cross-part remainder is
proved positive and at most one; it is never declared identically one.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

attribute [local instance 100] Fintype.ofFinite

/-- The exact original initial-link factor keeps every cross-part link as
an explicit remainder; each actual local factor uses the inherited source
boundary convention. No agreement of arbitrary admissible factors is used. -/
theorem definition514InitialLinkFactor_eq_components_mul_cross
    {d : ℕ}
    (sourceLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling (definition514ComponentPart M Hprev part).data.incidence)
    (boundary : M.1.data.incidence.Link → InitialLinkBoundaryConvention)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :
    initialLinkFactor M.1.wellFormed sourceLabels boundary epsilon
        (definition73NormalizedBottomEndConfiguration
          M.1.wellFormed.lineEndWellFormed sourceLabels state.1) =
      (∏ part : Option (Definition514SingleRoot M Hprev),
        initialLinkFactor (definition514ComponentPart M Hprev part).wellFormed
          (componentLabels part)
          (fun link => boundary (((definition514ActualComponentRestriction M Hprev part
            ).linkEquiv.symm link).1)) epsilon
          (definition73NormalizedBottomEndConfiguration
            (definition514ComponentPart M Hprev part).wellFormed.lineEndWellFormed
            (componentLabels part)
            ((definition514ActualComponentRestriction M Hprev part
              ).pullbackAllEdgeRealAssociatedState state).1)) *
      ∏ link : {link : M.1.data.incidence.Link //
        ¬ ∃ part : Option (Definition514SingleRoot M Hprev),
          M.1.data.InitialLinkInternalToMoleculeComponents
            (definition514ActualComponentSet M Hprev part) link},
        initialLinkSingleFactor M.1.wellFormed sourceLabels (boundary link.1) epsilon
          (definition73NormalizedBottomEndConfiguration
            M.1.wellFormed.lineEndWellFormed sourceLabels state.1) link.1 := by
  unfold initialLinkFactor
  simp only [RawIncidence.linkFinset]
  rw [definition514InitialLink_prod_eq_internal_mul_cross M Hprev]
  congr 1
  apply Fintype.prod_congr
  intro part
  apply Fintype.prod_congr
  intro link
  exact ((definition514ActualComponentRestriction M Hprev part
    ).initialLinkSingleFactor_normalizedBottom_pullback sourceLabels
      (componentLabels part) boundary epsilon state link).symm

/-- In the source small-diameter regime the explicit cross-part remainder
is positive and at most one, not necessarily equal to one. The actual far
value epsilon^upsilon and every inherited boundary convention are retained. -/
theorem definition514CrossPartInitialLinkFactor_mem_Ioc
    {d : ℕ}
    (sourceLabels : NormalizedLineLabeling M.1.data.incidence)
    (boundary : M.1.data.incidence.Link → InitialLinkBoundaryConvention)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilonOne : epsilon ≤ 1)
    (z : Boltzmann.Configuration d M.1.data.incidence.lineCount) :
    (∏ link : {link : M.1.data.incidence.Link //
      ¬ ∃ part : Option (Definition514SingleRoot M Hprev),
        M.1.data.InitialLinkInternalToMoleculeComponents
          (definition514ActualComponentSet M Hprev part) link},
      initialLinkSingleFactor M.1.wellFormed sourceLabels (boundary link.1)
        epsilon z link.1) ∈ Set.Ioc (0 : ℝ) 1 := by
  constructor
  · apply Finset.prod_pos
    intro link _
    exact initialLinkDistanceFactor_pos (boundary link.1) hepsilon
  · apply Finset.prod_le_one₀
    · intro link _
      exact (initialLinkDistanceFactor_pos (boundary link.1) hepsilon).le
    · intro link _
      rcases initialLinkSingleFactor_satisfies_printed_relation M.1.wellFormed
          sourceLabels (boundary link.1) epsilon z link.1 with near | far
      · rw [near.2]
      · rw [far.2]
        exact Real.rpow_le_one hepsilon.le hepsilonOne (initialLinkUpsilon_pos d).le

end

end Boltzmann.HardSphere
