module

public import Boltzmann.Estimates.Prop1217ActualSparseFamilyGainAbsorbed
public import Boltzmann.Estimates.Section10RealScaleSize

/-!
# Actual sparse-family absorption from the original real source scales

The original real recurrence and regular-F source clauses produce the
atom and full-rho logarithmic size bounds. A single positive epsilon
threshold is chosen from dimension, layer count, Gamma and the allocated
gain margin before every molecule, actual prefix, half selector and
cutting. No global size, final family count or integral bound is assumed.
The ceiling inclusion is used only as its proved one-way structural
upper bound; real scales and original rho are retained literally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- Original real-scale regular-F data discharges all size premises of
the uniform actual sparse/far/OWN family absorption. -/
theorem q1217_actual_real_scale_sparse_family_absorption
    (d layers Gamma : ℕ) (dimension : 1 ≤ d)
    (retained margin : ℝ) (positive : 0 < margin) :
    ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero < 1 ∧
      ∀ (scales : RealScaleSequence), scales.dimension = d → scales.layers = layers →
        scales.epsilon ≤ epsilonZero →
        ∀ (ell : PositiveCumulantLayerIndex scales.layers) (M N : LabeledMolecule)
          (source : RealScaleRegularFClauses scales Gamma ell M)
          (trace : ODeletionPrefix M.data N.data)
          (R : N.data.layers.Refinement) (K : LayerSelectionConstants)
          (upper : q1213OriginalHalfUpper N R Gamma K)
          (lower : q1213OriginalHalfLower upper), 2 ≤ K.cSix →
          ∀ (A : AtomSubmolecule N.data) (D : N.data.incidence.SplittingData d),
            D.eps = scales.epsilon →
            ∀ T : (generalCutOutputData N.data N.wellFormed A true).incidence.proposition1217Tally,
              (∑ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)),
                ((q1217ActualSparseFarSplitting N (trace.bounds_eq ▸ source.lowest) A candidate D T lower.rhoThird).numCases : ℝ)) *
                  Real.rpow D.eps ((retained + margin) * (M.definition71Rho : ℝ)) ≤
                    Real.rpow D.eps (retained * (M.definition71Rho : ℝ)) := by
  let atomExponent := (RealScaleSequence.ofParameters d layers 1).sizeExponent
  let rhoExponent := atomExponent + layers + 3
  obtain ⟨epsilonOne, epsilonPositive, epsilonSmall, absorbs⟩ :=
    q1217_actual_half_sparse_family_gain_absorbed atomExponent rhoExponent retained margin positive
  refine ⟨min epsilonOne (Real.exp (-((Gamma : ℝ) + 2))),
    lt_min epsilonPositive (Real.exp_pos _), (min_le_left _ _).trans_lt epsilonSmall, ?_⟩
  intro scales dimensionEq layersEq small ell M N source trace R K upper lower six A D epsilonEq T
  have epsilonSource : D.eps ≤ Real.exp (-((Gamma : ℝ) + 2)) := by
    rw [epsilonEq]
    exact small.trans (min_le_right _ _)
  have logBound : Real.log D.eps ≤ -((Gamma : ℝ) + 2) := by
    have bound := Real.log_le_log D.eps_pos epsilonSource
    rwa [Real.log_exp] at bound
  have logNegative : Real.log D.eps < 0 := by
    have nonnegative := Nat.cast_nonneg (α := ℝ) Gamma
    linarith
  have logLarge : (Gamma : ℝ) + 2 ≤ |Real.log D.eps| := by
    rw [abs_of_neg logNegative]
    linarith
  have sourceDimension : 1 ≤ scales.dimension := by rw [dimensionEq]; exact dimension
  have sourceSmall : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon| := by
    rwa [epsilonEq] at logLarge
  have sameExponent : scales.sizeExponent = atomExponent := by
    simp only [atomExponent, RealScaleSequence.sizeExponent, RealScaleSequence.layerExponent,
      RealScaleSequence.maximalExponent, RealScaleSequence.ofParameters, dimensionEq, layersEq]
  have atoms := realScaleRegularF_atomCount_cast_le_log_pow scales sourceDimension Gamma sourceSmall ell M source
  have rho := realScaleRegularF_rho_cast_le_log_pow scales sourceDimension Gamma sourceSmall ell M source
  rw [← epsilonEq, sameExponent] at atoms
  rw [← epsilonEq, sameExponent, layersEq] at rho
  apply absorbs M N source.toExactRepresentative trace R upper lower six A D T
  · rw [epsilonEq]
    exact small.trans (min_le_left _ _)
  · have nonnegative := Nat.cast_nonneg (α := ℝ) Gamma
    linarith
  · exact atoms
  · exact rho

end Boltzmann.HardSphere
