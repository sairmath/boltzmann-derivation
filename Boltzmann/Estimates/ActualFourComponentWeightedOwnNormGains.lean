module

public import Boltzmann.Molecule.ActualFourComponentFullCarriers
public import Boltzmann.Estimates.ActualFullWeightedExternalAmbientNormGain
public import Boltzmann.Estimates.ActualFullWeightedPairAmbientNormGain

/-!
# Both original weighted gains on the same actual whole-{4} component


Locked Definition8.11(3), printed71, and Proposition9.2(4), (9.20),
complete printed77--78. The original whole-{4} component derives its
fullness, sole atom, presentation family and end carriers. The SAME family
is chosen before every analytic parameter and serves BOTH weighted cases:
an original position relative to an external center, and a legal original
position pair, including both O-serial exclusions.

The two existing near/far arguments are applied without changing their
dimension ranges, thresholds, real exponents or original star coordinates.
The input is the same continuous compact associated Q restricted to its
inherited strict time domain. Each estimate uses its OWN UNWEIGHTED sharp
ambient norm, and derives weighted source L1. Fullness, atom count, family,
carrier, source identities, L1 and numerical norm bounds are not premises.
The single natural-power inverse epsilon factor and real epsilon gain
remain separate. We use the existing near-closed weights, not an asserted
pointwise equality of the overlapping printed boundary clauses. This is
the continuous-compact sharp subclass, not an arbitrary Borel collision
trace, unrestricted physical Delta or full Section6 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFourComponentWeightedOwnNormGains

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- One actual whole-{4} family supplies both weighted estimates (9.20),
with each original threshold and the SAME unweighted sharp-input norm. -/
theorem exists_full_family_external_and_pair_weighted_gains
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
          (∀ (d : ℕ), 0 < d → ∀ (i : Fin 4) (tau : PositiveLayerWidth) (epsilon : ℝ),
            0 < epsilon →
              epsilon ≤ Real.exp (-(max 2
                (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
                  (Estimates.euclideanBallVolumeConstant d).toReal ^ 3))) →
              ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
                ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d) (xStar : Position d)
                  (Q : Definition73RealAssociatedVariables d target.incidence → ℝ),
                  Continuous Q → HasCompactSupport Q →
                  (∀ input, Q input ≠ 0 →
                    input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau →
                    ∀ original : target.incidence.Edge,
                      ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).1 -
                        centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
                      ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).2‖ ≤
                        |Real.log epsilon| ^ Cv) →
                  let ambient := definition73RealAssociatedLebesgueVolume d target.incidence
                  let sharpQ := {input : Definition73RealAssociatedVariables d target.incidence |
                    input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator Q
                  let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
                  let edge : Fin 4 → target.incidence.Edge :=
                    Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
                  let W : Definition73RealAssociatedVariables d target.incidence → ℝ := fun input =>
                    if ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 - xStar‖ ≤
                        epsilon ^ (1 - upsilon) then 1 else epsilon ^ upsilon
                  MemLp sharpQ ∞ ambient ∧
                    Integrable (fun input => W input * sharpQ input)
                      (schedule.definition73FullRegularAssociatedMeasure
                        hfull hpath presentations epsilon) ∧
                    |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon
                      (fun input => W input * sharpQ input)| ≤
                      (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * lpNorm sharpQ ∞ ambient) *
                        |Real.log epsilon| ^
                          (max ((2 * (d : ℝ) + 1) * Cv)
                            ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv) + 2)) ∧
          (∀ (d : ℕ), 2 ≤ d → ∀ (i j : Fin 4), i ≠ j →
            (target.incidence.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O →
              ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧
              ({i, j} : Finset (Fin 4)) ≠ {1, 3}) →
            ∀ (tau : PositiveLayerWidth) (epsilon : ℝ), 0 < epsilon →
              epsilon ≤ Real.exp (-(max 2
                (max (ActualFullIndexedPositionPairLogGain.uniformPositionPairLogConstant d (tau.1 : ℝ))
                  (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
                    (Estimates.euclideanBallVolumeConstant d).toReal ^ 3)))) →
              ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
                ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
                  (Q : Definition73RealAssociatedVariables d target.incidence → ℝ),
                  Continuous Q → HasCompactSupport Q →
                  (∀ input, Q input ≠ 0 →
                    input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau →
                    ∀ original : target.incidence.Edge,
                      ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).1 -
                        centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
                      ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).2‖ ≤
                        |Real.log epsilon| ^ Cv) →
                  let ambient := definition73RealAssociatedLebesgueVolume d target.incidence
                  let sharpQ := {input : Definition73RealAssociatedVariables d target.incidence |
                    input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator Q
                  let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
                  let edge : Fin 4 → target.incidence.Edge :=
                    Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
                  let W : Definition73RealAssociatedVariables d target.incidence → ℝ := fun input =>
                    if ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 -
                        (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).1‖ ≤
                        epsilon ^ (1 - upsilon) then 1 else epsilon ^ upsilon
                  MemLp sharpQ ∞ ambient ∧
                    Integrable (fun input => W input * sharpQ input)
                      (schedule.definition73FullRegularAssociatedMeasure
                        hfull hpath presentations epsilon) ∧
                    |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon
                      (fun input => W input * sharpQ input)| ≤
                      (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * lpNorm sharpQ ∞ ambient) *
                        |Real.log epsilon| ^
                          (max ((d : ℝ) * (Cx + Cv) + ((d : ℝ) + 1) * max 0 Cv + 2)
                            ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv + 1) + 1)) := by
  let target := componentRestrictionData sourceData wellFormed {component}
  let hpath : target.incidence.LinePathWellFormed :=
    (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
      wellFormed {component}).linePathWellFormed
  obtain ⟨hfull, one, presentations, bottom_shape, _top_shape⟩ :=
    ActualFourComponentFullCarriers.exists_full_family_and_original_carriers
      sourceData wellFormed component schedule shape
  refine ⟨hfull, one, presentations, ?_, ?_⟩
  · intro d hd i tau epsilon he hsmall upsilon hupsilon
      Cx Cv centers xStar Q continuousQ compactQ support
    exact ActualFullWeightedExternalAmbientNormGain.memLp_integrable_and_abs_associatedIntegral_le
      hd schedule hpath hfull presentations one bottom_shape i target.layers tau he hsmall
      upsilon hupsilon Cx Cv centers xStar Q continuousQ compactQ support
  · intro d hd i j hij hlegal tau epsilon he hsmall upsilon hupsilon
      Cx Cv centers Q continuousQ compactQ support
    exact ActualFullWeightedPairAmbientNormGain.memLp_integrable_and_abs_associatedIntegral_le
      hd schedule hpath hfull presentations one bottom_shape i j hij hlegal target.layers tau
      he hsmall upsilon hupsilon Cx Cv centers Q continuousQ compactQ support

end

end Boltzmann.Molecule.ActualFourComponentWeightedOwnNormGains
