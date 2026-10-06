module

public import Boltzmann.Estimates.Section14CanonicalZeroInput

/-! # Proposition 14.4: the actual signed zero-tree integral on the original tree quotient -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal
noncomputable section

/-- The actual signed zero-tree integral of a class in the paper's original
Definition 3.3 quotient. The selected representative uses existing
canonical coordinates and the existing zero-tree integral. -/
def section14TreeClassSignedInput {n d : ℕ} (treeClass : Section14DescendantTreeClass n)
    (tau : PositiveLayerWidth) (time : ℝ) (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d) : ℝ :=
  treeClass.out.2.canonicalSignedZeroInput tau time input rootPhase

/-- Under the original physical bounds and input regularity, the class
value equals the actual signed integral of every original representative.
The original isomorphism and integral invariance are proved internally. -/
theorem section14TreeClassSignedInput_mk {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)
    {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
    (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ)
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
    (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤) (rootPhase : PhasePoint d) :
    section14TreeClassSignedInput (Quotient.mk (representativeSetoid (Section14DescendantTree n)) ⟨M, tree⟩)
      tau time input rootPhase = tree.canonicalSignedZeroInput tau time input rootPhase := by
  let q : Section14DescendantTreeClass n := Quotient.mk _ ⟨M, tree⟩
  have equivalent : LabeledMoleculeEquivalent q.out.1 M := Quotient.exact (Quotient.out_eq q)
  obtain ⟨iso⟩ := equivalent
  exact q.out.2.canonicalSignedZeroInput_map tree iso hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time input measurable spatial finite rootPhase

end
end Boltzmann.Molecule
