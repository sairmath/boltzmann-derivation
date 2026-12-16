module

public import Boltzmann.Molecule.Cutting.ToyScheduledGoodness

/-!
# The original literal Q on the constructed scheduled reader

The real integrated-coordinate reader is the existing full-star/all-edge
equivalence. The original strict time domain and zero actual link carrier
reduce the literal equation-(7.8) input to its original bottom-end factors,
including their printed-minus phases and original start times. A genuine
singleton/complement indicator split has all-33 goodness on its entire
selected support. Its nonemptiness is exactly the stated density condition.
No global collision support, trajectory, or complement goodness is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical
open scoped BigOperators

noncomputable section

/-- Exact evaluation of the original real literal input on the constructed
reader. Original bottom times and shifted phases are retained; no all-start-one
or density nonvanishing property is assumed. -/
theorem toy_scheduledReader_realLiteralInput_eq_prod
    (data : MoleculeData) (h : data.WellFormed) (hfull : data.IsFull)
    (hpositive : 1 ≤ data.layers.bounds.ellLo) (hlinks : data.incidence.linkCount = 0)
    (schedule : data.incidence.Definition73AtomLinearization) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d) (epsilon : ℝ)
    (labels : NormalizedLineLabeling data.incidence) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) h labels epsilon) :
    let reader := data.incidence.toyScheduledGoodnessReader data.layers schedule tau d hd
    definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull hpositive labels tau fA initialLinks)
      ((data.incidence.toyFullRealAssociatedReaderEquiv hfull d).symm reader) =
      ∏ edge : data.incidence.BottomEnd,
        |fA (definition73BottomEndStartTime hpositive tau edge)
          (associatedInputQMLiteralEquation78Phase hpositive tau reader.1 edge)| := by
  classical
  let reader := data.incidence.toyScheduledGoodnessReader data.layers schedule tau d hd
  let times := data.layers.toyScheduledLayerTimes schedule tau
  let nnPoint :=
    (definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
      (data := data) (d := d) hfull).symm (reader.1, times)
  have hpoint : (data.incidence.toyFullRealAssociatedReaderEquiv hfull d).symm reader =
      definition73AssociatedTimeCoe d data.incidence nnPoint := rfl
  change definition73RealTimeZeroExtension _
    ((data.incidence.toyFullRealAssociatedReaderEquiv hfull d).symm reader) = _
  rw [hpoint, definition73RealTimeZeroExtension_timeCoe]
  change definition73AllEdgeLiteralEquation78Input hfull hpositive labels tau fA initialLinks
    ((definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
      (data := data) (d := d) hfull) nnPoint) = _
  dsimp only [nnPoint]
  rw [MeasurableEquiv.apply_symm_apply]
  unfold definition73AllEdgeLiteralEquation78Input
  rw [associatedInputQMLiteralEquation78_of_mem hfull hpositive labels tau fA initialLinks _
    (data.layers.toyScheduledLayerTimes_mem_domain schedule tau hpositive h.parentLayersMonotone)]
  have hvalue : initialLinks.value
      (definition73NormalizedBottomEndConfiguration h.lineEndWellFormed labels reader.1) = 1 := by
    obtain ⟨contribution, _, hvalue⟩ := initialLinks.satisfies
      (definition73NormalizedBottomEndConfiguration h.lineEndWellFormed labels reader.1)
    have hempty : data.incidence.linkFinset = ∅ := by
      apply Finset.card_eq_zero.mp
      rw [data.incidence.card_linkFinset, hlinks]
    simpa only [hempty, Finset.prod_empty] using hvalue
  rw [hvalue, one_mul]

/-- A measurable selected branch of the given original literal Q has
whole-support all-33 goodness. The exact branch nonemptiness criterion
uses that same density, reader, epsilon, bottom times and shifted phases. -/
theorem toy_scheduledReader_literalBranch
    (data : MoleculeData) (h : data.WellFormed) (hfull : data.IsFull)
    (hC : data.incidence.IsCMolecule) (hpositive : 1 ≤ data.layers.bounds.ellLo)
    (hlinks : data.incidence.linkCount = 0)
    (schedule : data.incidence.Definition73AtomLinearization) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d) (epsilon : ℝ)
    (labels : NormalizedLineLabeling data.incidence) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) h labels epsilon)
    (hsmall : initialLinkFarFactor d epsilon ≤
      (tau.1 : ℝ) / (data.incidence.atomCount + 1 : ℝ)) :
    let reader := data.incidence.toyScheduledGoodnessReader data.layers schedule tau d hd
    let Q := definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull hpositive labels tau fA initialLinks)
    let coordinates := data.incidence.toyFullRealAssociatedReaderEquiv hfull d
    let cell := coordinates ⁻¹' {reader}
    MeasurableSet cell ∧ cell.indicator Q + cellᶜ.indicator Q = Q ∧
      data.incidence.ToyAllThirtyThreeGood data.layers d epsilon
        (coordinates '' Function.support (cell.indicator Q)) ∧
      ((coordinates '' Function.support (cell.indicator Q)).Nonempty ↔
        ∀ edge : data.incidence.BottomEnd,
          fA (definition73BottomEndStartTime hpositive tau edge)
            (associatedInputQMLiteralEquation78Phase hpositive tau reader.1 edge) ≠ 0) := by
  dsimp only
  refine ⟨data.incidence.toy_reader_singleton_cell_measurable hfull d _,
    Set.indicator_self_add_compl _ _, ?_, ?_⟩
  · apply data.incidence.toy_reader_singleton_branch_good
    exact (data.incidence.toyScheduledGoodnessReader_good h.linePathWellFormed hC
      h.parentAcyclic h.atomsHaveTwoTopPorts h.atomsHaveTwoBottomPorts
      data.layers schedule tau d hd hpositive epsilon hsmall).2
  · rw [Set.image_nonempty, data.incidence.toy_reader_singleton_support_nonempty_iff,
      data.toy_scheduledReader_realLiteralInput_eq_prod h hfull hpositive hlinks
        schedule tau d hd epsilon labels fA initialLinks]
    simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left, abs_ne_zero]

end

end Boltzmann.Molecule.MoleculeData
