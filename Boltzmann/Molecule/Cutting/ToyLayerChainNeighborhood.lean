module

public import Boltzmann.Molecule.Cutting.ToyLayerChainInput
public import Boltzmann.Molecule.Cutting.ToyGoodnessNeighborhood

/-!
# An open-cell splitting of the chain's literal equation-(7.8) input

The original chain reader has a strict positive separation margin whenever
epsilon to upsilon is strictly smaller than its proved time/velocity gap.
The resulting cell is an open neighborhood in the original all-edge reader
coordinates. Its preimage and complement partition the same given literal
Q, and the whole selected branch is good. Nonvanishing still depends on
the given density at every actual bottom end.

The geometric cell is open; its intersection with the support of a merely
measurable density need not be open. No positive collision-measure mass,
regular collision state, or goodness of the complementary branch is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

open scoped NNReal

noncomputable section

/-- The complete selected branch of the actual literal input can use an
open neighborhood of the existing reader instead of a singleton. Every
fixed-end and support-wide goodness witness comes from the same original
coordinate-separation theorem. -/
theorem chainGoodnessReader_open_literal_splitting
    (n : ℕ) (hn : 0 < n) (d : ℕ) (hd : 1 ≤ d) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (labels : NormalizedLineLabeling (raw n))
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      (wellFormed n hn) labels epsilon)
    (hsmall : initialLinkFarFactor d epsilon <
      (tau.1 : ℝ) / (2 * ((n : ℝ) + 1)))
    (hbottom : ∀ edge : (raw n).BottomEnd,
      fA 0 ((chainGoodnessReader n tau d hd).1 edge.1) ≠ 0) :
    let Q := definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input (data := moleculeData n)
        (full n) (by exact le_rfl) labels tau fA initialLinks)
    let coordinates := (raw n).toyFullRealAssociatedReaderEquiv (full n) d
    let reader := chainGoodnessReader n tau d hd
    ∃ U : Set (Definition73AllEdgeRealAssociatedVariables d (raw n)),
      IsOpen U ∧ reader ∈ U ∧
      (raw n).ToyAllThirtyThreeGood (layers n) d epsilon U ∧
      MeasurableSet (coordinates ⁻¹' U) ∧
      (coordinates ⁻¹' U).indicator Q + (coordinates ⁻¹' U)ᶜ.indicator Q = Q ∧
      reader ∈ coordinates '' Function.support ((coordinates ⁻¹' U).indicator Q) ∧
      (raw n).ToyAllThirtyThreeGood (layers n) d epsilon
        (coordinates '' Function.support ((coordinates ⁻¹' U).indicator Q)) := by
  obtain ⟨U, hopen, hmem, hgood⟩ := (raw n).toy_exists_open_good_neighborhood
    (linePathWellFormed n hn) (cmolecule n) (parentAcyclic n) (twoTop n)
    (twoBottom n) (layers n) d epsilon (chainGoodnessReader n tau d hd)
    (fun _ _ hne => hsmall.trans_le (chainTimes_separated n tau hne))
    (fun _ _ hne => hsmall.trans_le (chainGoodnessVelocity_separated n tau d hd hne))
  dsimp only
  refine ⟨U, hopen, hmem, hgood, ?_⟩
  apply (raw n).toy_open_good_neighborhood_splitting (full n) (layers n) d epsilon
    _ (chainGoodnessReader n tau d hd) U hopen hmem hgood
  rw [chainGoodnessReader_realLiteralInput_eq_prod n hn d hd epsilon tau labels fA initialLinks]
  simpa only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left, abs_ne_zero]
    using hbottom

end
end Boltzmann.Molecule.ToyLayerChainFixture
