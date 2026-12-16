module

public import Boltzmann.HardSphere.ModifiedDynamicsAEFlow

/-!
# Proposition 4.5(4) from a piecewise Liouville decomposition of the flow

Locked source: arXiv:2408.07818v3, Proposition 4.5(4), equation (4.4),
printed page 35; equation (3.4), printed page 27; Appendix A.

Equation (4.4) states that the E- and T-transport operators preserve the
integral.  Its Appendix-A proof is Liouville's theorem for the modified
hard-sphere flow: off the null exceptional set the flow is, on finitely many
measurable pieces indexed by the collision sequences (finitely many by
Proposition 4.5(5)), the restriction of a volume-preserving bijection of
phase space, namely a composition of free flights and velocity reflections.

This file states that decomposition as `PiecewiseMeasurePreservingFlow` and
proves equation (4.4) from it: the fiber of the flow map above `z` is one
point per piece whose bijection sends `z` back into the piece, plus `z`
itself when `z` is exceptional; the fiber sum is therefore a finite sum of
integrable functions, and its integral is the integral of the input.  The
decomposition itself is the Liouville content of Appendix A and is not
constructed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal ENNReal Classical

noncomputable section

namespace ModifiedDynamicsAERealization

variable {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}

/-- **The Liouville decomposition of Appendix A.**  Off the exceptional set,
the time-`t` flow map is on finitely many disjoint measurable pieces the
restriction of a volume-preserving measurable bijection of phase space. -/
structure PiecewiseMeasurePreservingFlow (realization : ModifiedDynamicsAERealization epsilon Pro)
    (t : ℝ≥0) where
  /-- The index of the pieces (the collision sequences). -/
  Index : Type
  [indexFintype : Fintype Index]
  /-- The pieces. -/
  piece : Index → Set (Boltzmann.Configuration d N)
  piece_measurable : ∀ i, MeasurableSet (piece i)
  piece_disjoint : Pairwise (Function.onFun Disjoint piece)
  piece_subset : ∀ i, piece i ⊆ realization.exceptionalᶜ
  piece_cover : ∀ z0, z0 ∉ realization.exceptional → ∃ i, z0 ∈ piece i
  /-- The volume-preserving bijection realizing the flow on each piece. -/
  map : Index → Boltzmann.Configuration d N ≃ᵐ Boltzmann.Configuration d N
  map_measurePreserving : ∀ i, MeasurePreserving (map i)
  flowMap_eq : ∀ i, ∀ z0 ∈ piece i, realization.flowMap t z0 = map i z0

namespace PiecewiseMeasurePreservingFlow

variable {realization : ModifiedDynamicsAERealization epsilon Pro} {t : ℝ≥0}
  (P : realization.PiecewiseMeasurePreservingFlow t)

attribute [instance] PiecewiseMeasurePreservingFlow.indexFintype

include P in
/-- The exceptional set is measurable: its complement is the finite union of
the pieces. -/
theorem exceptional_measurableSet : MeasurableSet realization.exceptional := by
  have hunion : realization.exceptionalᶜ = ⋃ i, P.piece i := by
    ext z0
    constructor
    · intro h
      obtain ⟨i, hi⟩ := P.piece_cover z0 h
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · intro h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      exact P.piece_subset i hi
  rw [← compl_compl realization.exceptional, hunion]
  exact (MeasurableSet.iUnion P.piece_measurable).compl

/-- The pieces whose bijection sends `z` back into the piece: one preimage of
`z` each. -/
abbrev PieceAt (z : Boltzmann.Configuration d N) :=
  {i : P.Index // (P.map i).symm z ∈ P.piece i}

/-- The exceptional preimage of `z`: `z` itself, when `z` is exceptional. -/
abbrev ExceptionalAt (realization : ModifiedDynamicsAERealization epsilon Pro)
    (z : Boltzmann.Configuration d N) :=
  {_u : Unit // z ∈ realization.exceptional}

theorem flowMap_symm_of_mem {z : Boltzmann.Configuration d N} (i : P.PieceAt z) :
    realization.flowMap t ((P.map i.1).symm z) = z := by
  rw [P.flowMap_eq i.1 _ i.2, MeasurableEquiv.apply_symm_apply]

theorem piece_eq_of_mem {z0 : Boltzmann.Configuration d N} {i j : P.Index}
    (hi : z0 ∈ P.piece i) (hj : z0 ∈ P.piece j) : i = j := by
  by_contra hne
  exact Set.disjoint_left.mp (P.piece_disjoint hne) hi hj

/-- The index of the piece containing a non-exceptional point. -/
def pieceOf {z0 : Boltzmann.Configuration d N} (h : z0 ∉ realization.exceptional) : P.Index :=
  Classical.choose (P.piece_cover z0 h)

theorem mem_pieceOf {z0 : Boltzmann.Configuration d N} (h : z0 ∉ realization.exceptional) :
    z0 ∈ P.piece (P.pieceOf h) :=
  Classical.choose_spec (P.piece_cover z0 h)

/-- **The fiber of the flow map.**  One preimage per piece that sends `z`
back into itself, plus `z` when exceptional. -/
def fiberEquiv (z : Boltzmann.Configuration d N) :
    P.PieceAt z ⊕ ExceptionalAt realization z ≃ realization.Preimage t z where
  toFun
    | Sum.inl i => ⟨(P.map i.1).symm z, P.flowMap_symm_of_mem i⟩
    | Sum.inr u => ⟨z, realization.flowMap_of_mem t u.2⟩
  invFun z0 :=
    if h : z0.1 ∈ realization.exceptional then Sum.inr ⟨(), by
      have := z0.2
      rw [mem_preimageSet_iff, realization.flowMap_of_mem t h] at this
      rw [← this]; exact h⟩
    else Sum.inl ⟨P.pieceOf h, by
      have hz : (P.map (P.pieceOf h)) z0.1 = z := by
        rw [← P.flowMap_eq _ _ (P.mem_pieceOf h)]
        exact z0.2
      have hsymm : (P.map (P.pieceOf h)).symm z = z0.1 :=
        (congrArg (P.map (P.pieceOf h)).symm hz.symm).trans
          (MeasurableEquiv.symm_apply_apply _ _)
      rw [hsymm]
      exact P.mem_pieceOf h⟩
  left_inv := by
    rintro (i | u)
    · have hnot : (P.map i.1).symm z ∉ realization.exceptional :=
        fun hmem => P.piece_subset i.1 i.2 hmem
      simp only [dite_eq_right hnot]
      congr 1
      apply Subtype.ext
      exact P.piece_eq_of_mem (P.mem_pieceOf hnot) i.2
    · simp only [dite_eq_left u.2]
  right_inv := by
    intro z0
    by_cases h : z0.1 ∈ realization.exceptional
    · simp only [dite_eq_left h]
      apply Subtype.ext
      have := z0.2
      rw [mem_preimageSet_iff, realization.flowMap_of_mem t h] at this
      exact this.symm
    · simp only [dite_eq_right h]
      apply Subtype.ext
      show (P.map (P.pieceOf h)).symm z = z0.1
      have hz : (P.map (P.pieceOf h)) z0.1 = z := by
        rw [← P.flowMap_eq _ _ (P.mem_pieceOf h)]
        exact z0.2
      exact (congrArg (P.map (P.pieceOf h)).symm hz.symm).trans
        (MeasurableEquiv.symm_apply_apply _ _)

include P in
/-- The fiber is finite, so every fiber series is summable. -/
theorem fiberSummable {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Boltzmann.Configuration d N → E) : realization.FiberSummable t f := by
  intro z
  haveI : Finite (realization.Preimage t z) :=
    Finite.of_equiv _ (P.fiberEquiv z)
  exact Summable.of_finite

/-- The pointwise value of the fiber sum. -/
def fiberSumFormula (f : Boltzmann.Configuration d N → ℝ)
    (z : Boltzmann.Configuration d N) : ℝ :=
  (∑ i : P.Index, (P.piece i).indicator f ((P.map i).symm z)) +
    realization.exceptional.indicator f z

theorem flowOperator_eq (f : Boltzmann.Configuration d N → ℝ)
    (z : Boltzmann.Configuration d N) :
    realization.flowOperator t f (P.fiberSummable f) z = P.fiberSumFormula f z := by
  rw [flowOperator_eq_tsum, ← (P.fiberEquiv z).tsum_eq, tsum_fintype, Fintype.sum_sum_type]
  unfold fiberSumFormula
  congr 1
  · change (∑ a : P.PieceAt z, f ((P.map a.1).symm z)) = _
    refine (Finset.sum_subtype
      (Finset.univ.filter fun i : P.Index => (P.map i).symm z ∈ P.piece i)
      (by simp) (fun i => f ((P.map i).symm z))).symm.trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Set.indicator_apply]
  · by_cases h : z ∈ realization.exceptional
    · haveI : Unique (ExceptionalAt realization z) :=
        ⟨⟨⟨(), h⟩⟩, fun u => Subtype.ext (Subsingleton.elim _ _)⟩
      rw [Fintype.sum_unique, Set.indicator_of_mem h]
      rfl
    · haveI : IsEmpty (ExceptionalAt realization z) := ⟨fun u => h u.2⟩
      rw [Fintype.sum_empty, Set.indicator_of_notMem h]

/-- Each piece contributes an integrable function with integral `∫_{piece} f`. -/
theorem integrable_pieceTerm {f : Boltzmann.Configuration d N → ℝ} (hf : Integrable f)
    (i : P.Index) :
    Integrable fun z => (P.piece i).indicator f ((P.map i).symm z) :=
  ((P.map_measurePreserving i).symm.integrable_comp_emb (P.map i).symm.measurableEmbedding).mpr
    (hf.indicator (P.piece_measurable i))

theorem integral_pieceTerm {f : Boltzmann.Configuration d N → ℝ} (i : P.Index) :
    (∫ z, (P.piece i).indicator f ((P.map i).symm z)) = ∫ z in P.piece i, f z := by
  rw [← integral_indicator (P.piece_measurable i)]
  exact (P.map_measurePreserving i).symm.integral_comp' ((P.piece i).indicator f)

/-- The exceptional term vanishes almost everywhere. -/
theorem exceptionalTerm_ae_eq_zero (realization : ModifiedDynamicsAERealization epsilon Pro)
    (f : Boltzmann.Configuration d N → ℝ) :
    (fun z => realization.exceptional.indicator f z) =ᵐ[volume] 0 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null] with z hz
  simp [Set.indicator_of_notMem hz]

theorem integrable_fiberSumFormula {f : Boltzmann.Configuration d N → ℝ} (hf : Integrable f) :
    Integrable (P.fiberSumFormula f) := by
  unfold fiberSumFormula
  refine Integrable.add ?_ ?_
  · exact integrable_finsetSum _ fun i _ => P.integrable_pieceTerm hf i
  · exact (integrable_zero _ _ _).congr (exceptionalTerm_ae_eq_zero realization f).symm

/-- The integral over the complement of the exceptional set is the integral. -/
theorem integral_compl_exceptional (realization : ModifiedDynamicsAERealization epsilon Pro)
    (f : Boltzmann.Configuration d N → ℝ) :
    (∫ z in realization.exceptionalᶜ, f z) = ∫ z, f z := by
  rw [Measure.restrict_congr_set (ae_eq_univ.mpr (by
    rw [compl_compl]; exact realization.exceptional_null)), Measure.restrict_univ]

/-- **Equation (4.4).** -/
theorem integral_fiberSumFormula {f : Boltzmann.Configuration d N → ℝ} (hf : Integrable f) :
    (∫ z, P.fiberSumFormula f z) = ∫ z, f z := by
  unfold fiberSumFormula
  rw [integral_add (integrable_finsetSum _ fun i _ => P.integrable_pieceTerm hf i)
      ((integrable_zero _ _ _).congr (exceptionalTerm_ae_eq_zero realization f).symm),
    integral_congr_ae (exceptionalTerm_ae_eq_zero realization f)]
  simp only [Pi.zero_apply, integral_zero, add_zero]
  rw [integral_finsetSum _ fun i _ => P.integrable_pieceTerm hf i]
  simp_rw [P.integral_pieceTerm]
  rw [← integral_biUnion_finset Finset.univ (fun i _ => P.piece_measurable i)
    (fun i _ j _ hij => P.piece_disjoint hij) (fun i _ => hf.integrableOn)]
  have hunion : (⋃ i ∈ (Finset.univ : Finset P.Index), P.piece i) = realization.exceptionalᶜ := by
    ext z0
    simp only [Finset.mem_univ, Set.iUnion_true]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      exact P.piece_subset i hi
    · intro h
      exact Set.mem_iUnion.mpr (P.piece_cover z0 h)
  rw [hunion, integral_compl_exceptional realization f]

include P in
/-- **Proposition 4.5(4) at time `t`** from the Liouville decomposition. -/
theorem l1IntegralWitness {f : Boltzmann.Configuration d N → ℝ} (hf : Integrable f) :
    realization.L1IntegralWitness t f where
  fiberSummable := P.fiberSummable f
  transportedIntegrable := by
    refine (P.integrable_fiberSumFormula hf).congr (Filter.Eventually.of_forall fun z => ?_)
    exact (P.flowOperator_eq f z).symm
  integral_eq := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun z => P.flowOperator_eq f z)]
    exact P.integral_fiberSumFormula hf

end PiecewiseMeasurePreservingFlow

/-- **Proposition 4.5(4).**  A Liouville decomposition at every time gives
preservation of the `L^1` integral. -/
theorem preservesL1Integral_of_piecewise (realization : ModifiedDynamicsAERealization epsilon Pro)
    (P : ∀ t : ℝ≥0, realization.PiecewiseMeasurePreservingFlow t) :
    realization.PreservesL1Integral :=
  fun t _ hf => (P t).l1IntegralWitness hf

end ModifiedDynamicsAERealization

end

end Boltzmann.HardSphere
