module

public import Boltzmann.Molecule.Definition814SelectedBondReindex
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# An independent selected-chain / complement-copy joint measure

On the SAME original bond carrier, the selected variables carry their
genuine residual-Dirac chain in the stable original high-to-low order.
At a supplied selected phase assignment, each complementary variable is
integrated against its literal translated residual Dirac relative to one
supplied selected original bond. These factors define an independent joint
measure before its equality to the original chain is proved.

The selected subset is explicit input here. Its identification with the
actual free output, and its nonemptiness from the genuine cut anchor, are
separate carrier theorems. No selected atom is silently assigned a missing
child. The complement can be empty and the selected subset can be a
singleton. This is VECTOR-ONLY normalization, not the full contact product.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.SelectedBondConditionalMeasure

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} (segment : M.OvSegment)
  (selected : Finset (OriginalBond segment)) (d : ℕ)

abbrev SelectedBond := {bond : OriginalBond segment // bond ∈ selected}
abbrev ComplementBond := {bond : OriginalBond segment // bond ∉ selected}

/-- Literal stable selected-list membership, with no original bond lost. -/
theorem mem_selectedBondList_iff (bond : OriginalBond segment) :
    bond ∈ selectedBondList segment selected ↔ bond ∈ selected := by
  simp only [selectedBondList, List.mem_filter, decide_eq_true_eq,
    mem_originalBondList, true_and]

/-- The selected carrier has precisely its original high-to-low list order. -/
def selectedOrder :
    Fin (selectedBondList segment selected).length ≃ SelectedBond segment selected :=
  (List.Nodup.getEquiv (selectedBondList segment selected)
    ((nodup_originalBondList segment).filter _)).trans
      (Equiv.subtypeEquivRight (mem_selectedBondList_iff segment selected))

/-- Original bond identity of every actual selected-list coordinate. -/
theorem selectedOrder_val
    (index : Fin (selectedBondList segment selected).length) :
    (selectedOrder segment selected index).val =
      (selectedBondList segment selected).get index := rfl

/-- The successor-length chain chart uses the proved actual positive count. -/
def selectedChainOrder (nonempty : selected.Nonempty) :
    Fin ((selectedBondList segment selected).length - 1 + 1) ≃
      SelectedBond segment selected :=
  (Equiv.cast (congrArg Fin (by
    have positive := selectedBondList_length_pos segment selected nonempty
    omega))).trans (selectedOrder segment selected)

/-- Free selected coordinates carry the independently recursive residual
chain, transported through the genuine stable selected-bond enumeration. -/
def selectedChainMeasure (nonempty : selected.Nonempty) :
    Measure (SelectedBond segment selected → PhasePoint d) :=
  definition814ChainMeasureOnCarrier (selectedChainOrder segment selected nonempty)

/-- The selected chain has exactly one native phase-volume root. -/
theorem selectedChainMeasure_eq_diagonal (nonempty : selected.Nonempty) :
    selectedChainMeasure segment selected d nonempty =
      (volume : Measure (PhasePoint d)).map
        (fun root => fun _ : SelectedBond segment selected => root) :=
  definition814ChainMeasureOnCarrier_eq_diagonal _

/-- Each remaining original variable is integrated against its genuine
translated zero-Dirac. The actual selected anchor is retained as input. -/
def complementCopyFiber (anchor : SelectedBond segment selected)
    (free : SelectedBond segment selected → PhasePoint d) :
    Measure (ComplementBond segment selected → PhasePoint d) :=
  Measure.pi (fun _ : ComplementBond segment selected =>
    definition814SerialResidualDirac (free anchor))

private theorem finitePiDirac {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)] (point : ∀ i, X i) :
    Measure.pi (fun i => Measure.dirac (point i)) = Measure.dirac point := by
  apply Measure.pi_eq
  intro sets _
  by_cases allMember : ∀ i, point i ∈ sets i
  · have member : point ∈ Set.pi Set.univ sets := fun i _ => allMember i
    rw [Measure.dirac_apply_of_mem member]
    symm
    apply Finset.prod_eq_one
    intro i _
    exact Measure.dirac_apply_of_mem (allMember i)
  · have notMember : point ∉ Set.pi Set.univ sets := by
      intro member
      exact allMember (fun i => member i (Set.mem_univ i))
    obtain ⟨i, absent⟩ := not_forall.mp allMember
    rw [Measure.dirac_apply, Set.indicator_of_notMem notMember]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Measure.dirac_apply, Set.indicator_of_notMem absent]

/-- Exact unit normalization of the actual complement factors, including
the empty complement with its ordinary empty-product Dirac. -/
theorem complementCopyFiber_eq_dirac (anchor : SelectedBond segment selected)
    (free : SelectedBond segment selected → PhasePoint d) :
    complementCopyFiber segment selected d anchor free =
      Measure.dirac (fun _ : ComplementBond segment selected => free anchor) := by
  unfold complementCopyFiber
  simp_rw [definition814SerialResidualDirac_eq_dirac]
  exact finitePiDirac _

theorem measurable_complementCopyFiber (anchor : SelectedBond segment selected) :
    Measurable (complementCopyFiber segment selected d anchor) := by
  have same : complementCopyFiber segment selected d anchor =
      fun free => Measure.dirac (fun _ : ComplementBond segment selected => free anchor) :=
    funext (complementCopyFiber_eq_dirac segment selected d anchor)
  rw [same]
  exact Measure.measurable_dirac.comp
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply anchor)

/-- The exact literal original subset/complement coordinate equivalence. -/
def bondSplit : (OriginalBond segment → PhasePoint d) ≃ᵐ
    ((SelectedBond segment selected → PhasePoint d) ×
      (ComplementBond segment selected → PhasePoint d)) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ => PhasePoint d) (fun bond => bond ∈ selected)

/-- Retain the entire selected assignment while performing the genuine
complement integrations; the selected marginal is not discarded. -/
def selectedComplementJointFiber (anchor : SelectedBond segment selected)
    (free : SelectedBond segment selected → PhasePoint d) :
    Measure ((SelectedBond segment selected → PhasePoint d) ×
      (ComplementBond segment selected → PhasePoint d)) :=
  (complementCopyFiber segment selected d anchor free).map (fun other => (free, other))

theorem selectedComplementJointFiber_eq_dirac (anchor : SelectedBond segment selected)
    (free : SelectedBond segment selected → PhasePoint d) :
    selectedComplementJointFiber segment selected d anchor free =
      Measure.dirac (free, fun _ : ComplementBond segment selected => free anchor) := by
  rw [selectedComplementJointFiber, complementCopyFiber_eq_dirac,
    Measure.map_dirac' measurable_prodMk_left]

theorem measurable_selectedComplementJointFiber (anchor : SelectedBond segment selected) :
    Measurable (selectedComplementJointFiber segment selected d anchor) := by
  have same : selectedComplementJointFiber segment selected d anchor =
      fun free => Measure.dirac (free, fun _ : ComplementBond segment selected => free anchor) :=
    funext (selectedComplementJointFiber_eq_dirac segment selected d anchor)
  rw [same]
  exact Measure.measurable_dirac.comp
    (measurable_id.prodMk (measurable_pi_iff.mpr fun _ => measurable_pi_apply anchor))

/-- Independent free-chain THEN fixed-copy construction, before any
comparison with the original vector chain or its pushforward. -/
def selectedComplementJointMeasure (nonempty : selected.Nonempty)
    (anchor : SelectedBond segment selected) :
    Measure ((SelectedBond segment selected → PhasePoint d) ×
      (ComplementBond segment selected → PhasePoint d)) :=
  (selectedChainMeasure segment selected d nonempty).bind
    (selectedComplementJointFiber segment selected d anchor)

/-- The SAME joint test has the actual free-outer / complement-inner
integral, without a factorization, finiteness or normalization premise. -/
theorem lintegral_selectedComplementJointMeasure (nonempty : selected.Nonempty)
    (anchor : SelectedBond segment selected)
    {Q : ((SelectedBond segment selected → PhasePoint d) ×
      (ComplementBond segment selected → PhasePoint d)) → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ pair, Q pair ∂selectedComplementJointMeasure segment selected d nonempty anchor =
      ∫⁻ free, ∫⁻ other, Q (free, other)
        ∂complementCopyFiber segment selected d anchor free
        ∂selectedChainMeasure segment selected d nonempty := by
  rw [selectedComplementJointMeasure, Measure.lintegral_bind
    (measurable_selectedComplementJointFiber segment selected d anchor).aemeasurable
    hQ.aemeasurable]
  apply lintegral_congr
  intro free
  exact lintegral_map hQ measurable_prodMk_left

/-- Exact normalized value of the independently constructed joint law,
proved by evaluating BOTH genuine residual families, not from supports. -/
theorem selectedComplementJointMeasure_eq_diagonal (nonempty : selected.Nonempty)
    (anchor : SelectedBond segment selected) :
    selectedComplementJointMeasure segment selected d nonempty anchor =
      (volume : Measure (PhasePoint d)).map
        (fun root => ((fun _ : SelectedBond segment selected => root),
          fun _ : ComplementBond segment selected => root)) := by
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_selectedComplementJointMeasure segment selected d nonempty anchor hQ]
  simp_rw [complementCopyFiber_eq_dirac, lintegral_dirac]
  rw [selectedChainMeasure_eq_diagonal]
  have rootMeasurable : Measurable (fun root : PhasePoint d =>
      fun _ : SelectedBond segment selected => root) :=
    measurable_pi_iff.mpr fun _ => measurable_id
  have jointMeasurable : Measurable (fun free : SelectedBond segment selected → PhasePoint d =>
      (free, fun _ : ComplementBond segment selected => free anchor)) :=
    measurable_id.prodMk (measurable_pi_iff.mpr fun _ => measurable_pi_apply anchor)
  have diagonalMeasurable : Measurable (fun root : PhasePoint d =>
      ((fun _ : SelectedBond segment selected => root),
        fun _ : ComplementBond segment selected => root)) :=
    rootMeasurable.prodMk (measurable_pi_iff.mpr fun _ => measurable_id)
  exact (lintegral_map (μ := (volume : Measure (PhasePoint d)))
    (hQ.comp jointMeasurable) rootMeasurable).trans
      (lintegral_map hQ diagonalMeasurable).symm

/-- The actual original chain split into its literal selected/complement
coordinates equals the independent ordered construction. Any selected
original anchor is permitted; actual free-anchor selection is supplied by
the separate source carrier theorem, not a surrogate count argument. -/
theorem originalChain_map_bondSplit_eq_joint (n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (nonempty : selected.Nonempty) (anchor : SelectedBond segment selected) :
    (definition814ChainMeasureOnCarrier (d := d)
      (chainBondIndexEquiv segment n lengthEq)).map (bondSplit segment selected d) =
        selectedComplementJointMeasure segment selected d nonempty anchor := by
  have rootMeasurable : Measurable (fun root : PhasePoint d =>
      fun _ : OriginalBond segment => root) :=
    measurable_pi_iff.mpr fun _ => measurable_id
  rw [selectedComplementJointMeasure_eq_diagonal,
    chainMeasureOnOriginalBonds_eq_diagonal,
    Measure.map_map (bondSplit segment selected d).measurable rootMeasurable]
  rfl

end
end Boltzmann.Molecule.RawIncidence.OvSegment.SelectedBondConditionalMeasure
