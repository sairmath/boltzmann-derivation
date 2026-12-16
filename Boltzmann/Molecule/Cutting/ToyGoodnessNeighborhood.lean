module

public import Boltzmann.Molecule.Cutting.ToyGoodnessSeparation
public import Boltzmann.Molecule.Cutting.ToyGoodnessSplitting

/-!
# Open neighborhoods with uniform original-coordinate goodness

Strict separation at one all-edge reader extends to an open neighborhood
because the original atom and edge carriers are finite. The existing
separation theorem chooses actual fixed ends and same-atom end pairs before
quantifying over that whole neighborhood. A measurable preimage cell and
its complement give a genuine two-branch decomposition of the supplied Q.
Nonempty selected support uses the value of that same Q at the reader.

Openness here concerns the original reader coordinates. It neither asserts
collision compatibility nor positive mass for a collision-supported measure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

/-- Strict inequalities on the finite original time and velocity readers
give an open neighborhood on which every actual 33 piece is good. -/
theorem toy_exists_open_good_neighborhood (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (hacyclic : M.ParentAcyclic) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (layers : LayerData M) (d : ℕ) (epsilon : ℝ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M)
    (htime : ∀ m n : M.Atom, m ≠ n →
      initialLinkFarFactor d epsilon < |reader.2 m - reader.2 n|)
    (hvelocity : ∀ e f : M.Edge, e ≠ f →
      initialLinkFarFactor d epsilon < dist (reader.1 e).2 (reader.1 f).2) :
    ∃ U : Set (Definition73AllEdgeRealAssociatedVariables d M),
      IsOpen U ∧ reader ∈ U ∧ M.ToyAllThirtyThreeGood layers d epsilon U := by
  let U : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {z | (∀ m n : M.Atom, m ≠ n →
      initialLinkFarFactor d epsilon < |z.2 m - z.2 n|) ∧
      (∀ e f : M.Edge, e ≠ f →
        initialLinkFarFactor d epsilon < dist (z.1 e).2 (z.1 f).2)}
  have hopen : IsOpen U := by
    dsimp only [U]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    apply IsOpen.inter
    · apply isOpen_iInter_of_finite
      intro m
      apply isOpen_iInter_of_finite
      intro n
      apply isOpen_iInter_of_finite
      intro _
      apply isOpen_lt continuous_const
      fun_prop
    · apply isOpen_iInter_of_finite
      intro e
      apply isOpen_iInter_of_finite
      intro f
      apply isOpen_iInter_of_finite
      intro _
      apply isOpen_lt continuous_const
      fun_prop
  have hmem : reader ∈ U := ⟨htime, hvelocity⟩
  refine ⟨U, hopen, hmem, ?_⟩
  exact (M.toy_allThirtyThreeGood_of_separation hpath hC hacyclic htop hbottom
    layers d epsilon U ⟨reader, hmem⟩
    (fun m n hmn z hz => (hz.1 m n hmn).le)
    (fun e f hef z hz => (hz.2 e f hef).le)).2

/-- An open good neighborhood gives an actual measurable two-branch
splitting of the given Q. Its entire selected support is good and contains
the original reader when Q at the inverse reader is nonzero. No assertion
about the complement's goodness is made. -/
theorem toy_open_good_neighborhood_splitting (M : RawIncidence)
    (hfull : M.IsFull) (layers : LayerData M) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M)
    (U : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (hopen : IsOpen U) (hmem : reader ∈ U)
    (hgood : M.ToyAllThirtyThreeGood layers d epsilon U)
    (hQ : Q ((M.toyFullRealAssociatedReaderEquiv hfull d).symm reader) ≠ 0) :
    let coordinates := M.toyFullRealAssociatedReaderEquiv hfull d
    let cell := coordinates ⁻¹' U
    MeasurableSet cell ∧ cell.indicator Q + cellᶜ.indicator Q = Q ∧
      reader ∈ coordinates '' Function.support (cell.indicator Q) ∧
      M.ToyAllThirtyThreeGood layers d epsilon
        (coordinates '' Function.support (cell.indicator Q)) := by
  dsimp only
  refine ⟨hopen.measurableSet.preimage
    (M.toyFullRealAssociatedReaderEquiv hfull d).measurable,
    Set.indicator_self_add_compl _ Q, ?_, ?_⟩
  · refine ⟨(M.toyFullRealAssociatedReaderEquiv hfull d).symm reader, ?_,
      (M.toyFullRealAssociatedReaderEquiv hfull d).apply_symm_apply reader⟩
    rw [Set.support_indicator]
    exact ⟨by simpa using hmem, hQ⟩
  · apply hgood.restrict
    rintro _ ⟨z, hz, rfl⟩
    have hcell : z ∈ (M.toyFullRealAssociatedReaderEquiv hfull d) ⁻¹' U :=
      Set.support_indicator_subset hz
    exact hcell

end
end Boltzmann.Molecule.RawIncidence
