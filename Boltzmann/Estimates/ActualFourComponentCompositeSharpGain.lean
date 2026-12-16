module

public import Boltzmann.Molecule.ActualFourComponentFullCarriers
public import Boltzmann.Estimates.ActualFullCompositeSharpAmbientNormGain

/-!
# The original three-way gain on an actual whole-{4} component


Locked Definition8.11(3), printed71, and Proposition9.2(2), (9.16)--(9.17),
complete printed75--78. The actual canonical complete component's literal
whole-{4} predicate derives fullness, one atom, a genuine presentation
family and its original end carriers BEFORE every analytic parameter.
The existing full-source three-way estimate then applies to the SAME
continuous compact associated test cut by the inherited strict D.

The original legal pair, O-serial exclusions, all original phase boxes
and position-pair/external-position/velocity-pair alternative are retained.
The real exponents, dimension/tau-only threshold, free upsilon, one inverse
epsilon factor and SAME unselected sharp-input norm are unchanged.
Actual source L1 is a conclusion. No fullness, atom-count, family, carrier,
numerical bound, source law or source-L1 premise is supplied. Other complete
components, including isolated empty edges, are untouched. This is the
continuous-compact sharp subclass, not arbitrary measurable traces,
unrestricted physical Delta or complete Proposition9.2/Section6.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFourComponentCompositeSharpGain

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Actual whole-{4} geometry discharges every structural input to the
three-way original event gain, preserving the SAME sharp-input own norm. -/
theorem exists_full_family_memLp_integrable_and_composite_gain
    (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
    (component : sourceData.incidence.MoleculeComponent)
    (schedule :
      (componentRestrictionData sourceData wellFormed {component}).incidence.Definition73AtomLinearization)
    (shape : (componentRestrictionData sourceData wellFormed {component}).incidence.PieceIsFour
      Finset.univ Finset.univ) :
    let target := componentRestrictionData sourceData wellFormed {component}
    let hpath := (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
      wellFormed {component}).linePathWellFormed
    ∃ hfull : target.incidence.IsFull,
      ∃ one : target.incidence.atomCount = 1,
        ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
          ∀ (d : ℕ), 2 ≤ d → ∀ (i j : Fin 4), i ≠ j →
            (target.incidence.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O →
              ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧
              ({i, j} : Finset (Fin 4)) ≠ {1, 3}) →
            ∀ (tau : PositiveLayerWidth) (epsilon : ℝ), 0 < epsilon →
              (let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
               let c := (Estimates.euclideanBallVolumeConstant d).toReal
               let Kv := max ((tau.1 : ℝ) * sigma * c ^ 3)
                 ((2 : ℝ) ^ (d + 1) * (tau.1 : ℝ) * sigma * c ^ 2)
               let Kp := ActualFullIndexedPositionPairLogGain.uniformPositionPairLogConstant
                 d (tau.1 : ℝ)
               let Ke := 2 * (tau.1 : ℝ) * sigma * c ^ 3
               epsilon ≤ Real.exp (-(max 3 (max Kv (max Kp Ke))))) →
              ∀ (upsilon : ℝ), (0 < upsilon ∧ upsilon < 1 / 2) →
                ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d) (xStar : Position d)
                  (Q : Definition73RealAssociatedVariables d target.incidence → ℝ),
                  Continuous Q → HasCompactSupport Q →
                  (let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
                   let edge : Fin 4 → target.incidence.Edge :=
                     Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
                   ∀ input, Q input ≠ 0 →
                     input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau →
                     (∀ original : target.incidence.Edge,
                       ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).1 -
                           centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
                       ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).2‖ ≤
                         |Real.log epsilon| ^ Cv) ∧
                     (‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 -
                         (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).1‖ ≤
                         epsilon ^ (1 - upsilon) ∨
                       ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 - xStar‖ ≤
                         epsilon ^ (1 - upsilon) ∨
                       ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).2 -
                         (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).2‖ ≤
                         epsilon ^ upsilon)) →
                  let ambient := definition73RealAssociatedLebesgueVolume d target.incidence
                  let sharpQ := {input : Definition73RealAssociatedVariables d target.incidence |
                    input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator Q
                  let Pv := max ((d : ℝ) * (Cx + Cv))
                    (max ((d : ℝ) * (Cx + 2 * Cv)) ((d : ℝ) * Cx + ((d : ℝ) + 2) * Cv)) + 1
                  let Pp := (d : ℝ) * (Cx + Cv) + ((d : ℝ) + 1) * max 0 Cv + 2
                  let Pe := (2 * (d : ℝ) + 1) * Cv + 1
                  let P := max Pv (max Pp Pe)
                  MemLp sharpQ ∞ ambient ∧
                    Integrable sharpQ (schedule.definition73FullRegularAssociatedMeasure
                      hfull hpath presentations epsilon) ∧
                    |schedule.definition73FullRegularAssociatedIntegral
                        hfull hpath presentations epsilon sharpQ| ≤
                      (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * lpNorm sharpQ ∞ ambient) *
                        |Real.log epsilon| ^ (P + 1) := by
  let target := componentRestrictionData sourceData wellFormed {component}
  let hpath : target.incidence.LinePathWellFormed :=
    (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
      wellFormed {component}).linePathWellFormed
  obtain ⟨hfull, one, presentations, bottom_shape, _top_shape⟩ :=
    ActualFourComponentFullCarriers.exists_full_family_and_original_carriers
      sourceData wellFormed component schedule shape
  refine ⟨hfull, one, presentations, ?_⟩
  intro d hd i j hij hlegal tau epsilon he hsmall upsilon hupsilon
    Cx Cv centers xStar Q continuousQ compactQ support
  exact ActualFullCompositeSharpAmbientNormGain.memLp_integrable_and_abs_associatedIntegral_le
    hd schedule hpath hfull presentations one bottom_shape i j hij hlegal target.layers tau
    he hsmall upsilon hupsilon Cx Cv centers xStar Q continuousQ compactQ support

end

end Boltzmann.Molecule.ActualFourComponentCompositeSharpGain
