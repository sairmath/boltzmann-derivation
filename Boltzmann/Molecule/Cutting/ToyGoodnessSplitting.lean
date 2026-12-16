module

public import Boltzmann.Molecule.Cutting.ToyGoodness
public import Boltzmann.Molecule.Definition73FixedPhaseFiber

/-!
# Actual singleton/complement splitting on the full real input carrier

For a full molecule, the existing star-edge phase equivalence extends by
the identity on the original real atom-time carrier. A singleton in the
all-edge reader coordinates therefore defines an actual preimage cell in
the original integrated coordinates. The two standard indicator branches
sum to the supplied Q, and the selected branch's whole reader support lies
in that singleton.

No new input, physical-support predicate, or splitting-operation datatype
is introduced. Branch goodness needs no nonvanishing assumption. Nonempty
selected Q-support is characterized separately by the exact value of the
same supplied Q at the inverse reader. No collision-supported contribution,
physical trajectory, or goodness of the complement branch is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

/-- The full-star/all-edge phase equivalence, extended by the literal
identity on real times. The existing nonnegative-time extension is not
redefined; this is its missing real-time product counterpart. -/
def toyFullRealAssociatedReaderEquiv (M : RawIncidence) (hfull : M.IsFull) (d : ℕ) :
    Definition73RealAssociatedVariables d M ≃ᵐ
      Definition73AllEdgeRealAssociatedVariables d M :=
  MeasurableEquiv.prodCongr (definition73FullStarPhaseMeasurableEquiv hfull d)
    (MeasurableEquiv.refl (Definition73RealAtomTimes M))

/-- The forward phase map reads the same original edge through the existing
full-star edge equivalence. -/
theorem toyFullRealAssociatedReaderEquiv_phase (M : RawIncidence) (hfull : M.IsFull)
    (d : ℕ) (z : Definition73RealAssociatedVariables d M) (edge : Definition73StarEdge M) :
    ((M.toyFullRealAssociatedReaderEquiv hfull d) z).1 edge.1 = z.1 edge := by
  exact definition73FullStarPhaseMeasurableEquiv_apply hfull d z.1 edge

/-- Forward transport leaves the original real atom-time tuple unchanged. -/
theorem toyFullRealAssociatedReaderEquiv_time (M : RawIncidence) (hfull : M.IsFull)
    (d : ℕ) (z : Definition73RealAssociatedVariables d M) :
    ((M.toyFullRealAssociatedReaderEquiv hfull d) z).2 = z.2 := rfl

/-- The inverse phase map evaluates at the very same original edge identity. -/
theorem toyFullRealAssociatedReaderEquiv_symm_phase (M : RawIncidence) (hfull : M.IsFull)
    (d : ℕ) (reader : Definition73AllEdgeRealAssociatedVariables d M)
    (edge : Definition73StarEdge M) :
    ((M.toyFullRealAssociatedReaderEquiv hfull d).symm reader).1 edge =
      reader.1 edge.1 := by
  have h := M.toyFullRealAssociatedReaderEquiv_phase hfull d
    ((M.toyFullRealAssociatedReaderEquiv hfull d).symm reader) edge
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact h.symm

/-- Inverse transport also preserves the original real atom-time tuple. -/
theorem toyFullRealAssociatedReaderEquiv_symm_time (M : RawIncidence) (hfull : M.IsFull)
    (d : ℕ) (reader : Definition73AllEdgeRealAssociatedVariables d M) :
    ((M.toyFullRealAssociatedReaderEquiv hfull d).symm reader).2 = reader.2 := rfl

/-- The selected singleton-preimage cell and its complement give an exact
exhaustive two-branch indicator decomposition of the original supplied Q. -/
theorem toy_reader_singleton_indicator_add_compl (M : RawIncidence) (hfull : M.IsFull)
    (d : ℕ) (Q : Definition73RealAssociatedVariables d M → ℝ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M) :
    ((M.toyFullRealAssociatedReaderEquiv hfull d) ⁻¹' {reader}).indicator Q +
      ((M.toyFullRealAssociatedReaderEquiv hfull d) ⁻¹' {reader})ᶜ.indicator Q = Q := by
  exact Set.indicator_self_add_compl _ Q

/-- The whole actual selected-branch support maps into the chosen singleton.
This containment is unconditional, including when that branch is zero. -/
theorem toy_reader_singleton_support_image_subset (M : RawIncidence) (hfull : M.IsFull)
    (d : ℕ) (Q : Definition73RealAssociatedVariables d M → ℝ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M) :
    (M.toyFullRealAssociatedReaderEquiv hfull d) ''
        Function.support (((M.toyFullRealAssociatedReaderEquiv hfull d) ⁻¹' {reader}).indicator Q) ⊆
      {reader} := by
  rintro _ ⟨z, hz, rfl⟩
  have hzCell : z ∈ (M.toyFullRealAssociatedReaderEquiv hfull d) ⁻¹' {reader} :=
    Set.support_indicator_subset hz
  exact hzCell

/-- Nonempty selected Q-support is equivalent to nonvanishing of the same
Q at the actual inverse reader, not merely nonemptiness of the singleton. -/
theorem toy_reader_singleton_support_nonempty_iff (M : RawIncidence) (hfull : M.IsFull)
    (d : ℕ) (Q : Definition73RealAssociatedVariables d M → ℝ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M) :
    (Function.support
      (((M.toyFullRealAssociatedReaderEquiv hfull d) ⁻¹' {reader}).indicator Q)).Nonempty ↔
      Q ((M.toyFullRealAssociatedReaderEquiv hfull d).symm reader) ≠ 0 := by
  rw [Set.support_indicator]
  constructor
  · rintro ⟨z, hzCell, hzQ⟩
    have hzReader : (M.toyFullRealAssociatedReaderEquiv hfull d) z = reader := hzCell
    have hz : z = (M.toyFullRealAssociatedReaderEquiv hfull d).symm reader :=
      (M.toyFullRealAssociatedReaderEquiv hfull d).injective
        (hzReader.trans ((M.toyFullRealAssociatedReaderEquiv hfull d).apply_symm_apply reader).symm)
    have hne : Q z ≠ 0 := hzQ
    rw [hz] at hne
    exact hne
  · intro hne
    refine ⟨(M.toyFullRealAssociatedReaderEquiv hfull d).symm reader, ?_, hne⟩
    simp

/-- The actual preimage of the singleton reader is measurable. -/
theorem toy_reader_singleton_cell_measurable (M : RawIncidence) (hfull : M.IsFull)
    (d : ℕ) (reader : Definition73AllEdgeRealAssociatedVariables d M) :
    MeasurableSet ((M.toyFullRealAssociatedReaderEquiv hfull d) ⁻¹' {reader}) :=
  (measurableSet_singleton reader).preimage (M.toyFullRealAssociatedReaderEquiv hfull d).measurable

/-- A measurable original Q gives two measurable actual indicator branches. -/
theorem toy_reader_singleton_branches_measurable (M : RawIncidence) (hfull : M.IsFull)
    (d : ℕ) (Q : Definition73RealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (reader : Definition73AllEdgeRealAssociatedVariables d M) :
    Measurable (((M.toyFullRealAssociatedReaderEquiv hfull d) ⁻¹' {reader}).indicator Q) ∧
      Measurable (((M.toyFullRealAssociatedReaderEquiv hfull d) ⁻¹' {reader})ᶜ.indicator Q) := by
  have hcell := M.toy_reader_singleton_cell_measurable hfull d reader
  exact ⟨hQ.indicator hcell, hQ.indicator hcell.compl⟩

/-- Singleton goodness restricts to the entire actual selected branch's
reader support. The original fixed witnesses and support-wide alternative
remain those of the singleton certificate. No nonzero-Q premise is used. -/
theorem toy_reader_singleton_branch_good (M : RawIncidence) (hfull : M.IsFull)
    (layers : LayerData M) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M)
    (hgood : M.ToyAllThirtyThreeGood layers d epsilon {reader}) :
    M.ToyAllThirtyThreeGood layers d epsilon
      ((M.toyFullRealAssociatedReaderEquiv hfull d) ''
        Function.support (((M.toyFullRealAssociatedReaderEquiv hfull d) ⁻¹' {reader}).indicator Q)) :=
  hgood.restrict (M.toy_reader_singleton_support_image_subset hfull d Q reader)

end
end Boltzmann.Molecule.RawIncidence
