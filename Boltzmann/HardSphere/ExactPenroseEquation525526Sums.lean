module

public import Boltzmann.HardSphere.ExactPenroseEquation525526

/-!
# Summation transport for equations (5.25) and (5.26)

The carrier equivalences isolated in `ExactPenroseEquation525526` become the
printed reindexings only after the corresponding summands are shown to agree.
This file states that compatibility explicitly and transports both signed
summability and the resulting `tsum`.

No bijection boundary is constructed here.  In particular, the theorems do
not turn local creation or restriction witnesses into the global uniqueness
claims required by equations (5.25) and (5.26).
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

/-! ## Equation (5.25) -/

/-- Signed summability and exact reindexing along the equation-(5.25)
equivalence.  The compatibility hypothesis is the source-facing obligation
that the summand attached to `(M,F,prec)` depends only on its literal created
molecule `M_F`. -/
theorem definition510Equation525_summable_and_tsum_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary : Definition510Equation525BijectionBoundary
      N ell s parameters s_le_N)
    (sourceTerm : Definition510Equation525SourceIndex
      N ell s parameters s_le_N → ℝ)
    (createdTerm : Definition510Equation525CreatedIndex
      N ell s parameters s_le_N → ℝ)
    (compatible : ∀ source,
      sourceTerm source =
        createdTerm (definition510Equation525Forget source))
    (sourceSummable : Summable sourceTerm) :
    Summable createdTerm ∧
      (∑' source, sourceTerm source) =
        ∑' created, createdTerm created := by
  have compatibleEquiv : ∀ source,
      sourceTerm source = createdTerm (boundary.equiv source) := by
    intro source
    simpa using compatible source
  have composedSummable :
      Summable (createdTerm ∘ boundary.equiv) :=
    sourceSummable.congr compatibleEquiv
  refine ⟨boundary.equiv.summable_iff.mp composedSummable, ?_⟩
  calc
    (∑' source, sourceTerm source) =
        ∑' source, createdTerm (boundary.equiv source) :=
      tsum_congr compatibleEquiv
    _ = ∑' created, createdTerm created :=
      boundary.equiv.tsum_eq createdTerm

/-! ## Equation (5.26) -/

/-- Signed summability and exact reindexing from the created molecule `M_F`
to the literal untagged retained/discarded pair in equation (5.26). -/
theorem definition510Equation526_summable_and_tsum_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {equation525 : Definition510Equation525BijectionBoundary
      N ell s parameters s_le_N}
    (boundary : Definition510Equation526BijectionBoundary
      N ell s parameters s_le_N equation525)
    (createdTerm : Definition510Equation525CreatedIndex
      N ell s parameters s_le_N → ℝ)
    (pairTerm : Definition510Equation526PairIndex
      N ell s parameters → ℝ)
    (compatible : ∀ created,
      createdTerm created = pairTerm (boundary.equiv created))
    (createdSummable : Summable createdTerm) :
    Summable pairTerm ∧
      (∑' created, createdTerm created) =
        ∑' pair, pairTerm pair := by
  have composedSummable : Summable (pairTerm ∘ boundary.equiv) :=
    createdSummable.congr compatible
  refine ⟨boundary.equiv.summable_iff.mp composedSummable, ?_⟩
  calc
    (∑' created, createdTerm created) =
        ∑' created, pairTerm (boundary.equiv created) :=
      tsum_congr compatible
    _ = ∑' pair, pairTerm pair :=
      boundary.equiv.tsum_eq pairTerm

/-! ## The composed reindexing -/

/-- The exact composite carrier equivalence used when the two reindexing
steps are applied consecutively. -/
def definition510Equation525526Equiv
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (equation525 : Definition510Equation525BijectionBoundary
      N ell s parameters s_le_N)
    (equation526 : Definition510Equation526BijectionBoundary
      N ell s parameters s_le_N equation525) :
    Definition510Equation525SourceIndex N ell s parameters s_le_N ≃
      Definition510Equation526PairIndex N ell s parameters :=
  equation525.equiv.trans equation526.equiv

@[simp]
theorem definition510Equation525526Equiv_apply
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (equation525 : Definition510Equation525BijectionBoundary
      N ell s parameters s_le_N)
    (equation526 : Definition510Equation526BijectionBoundary
      N ell s parameters s_le_N equation525)
    (source : Definition510Equation525SourceIndex
      N ell s parameters s_le_N) :
    definition510Equation525526Equiv equation525 equation526 source =
      equation526.equiv (definition510Equation525Forget source) := by
  rfl

/-- The two exact reindexings transport a source summand directly to the
printed pair carrier, while preserving convergence of the signed series. -/
theorem definition510Equation525526_summable_and_tsum_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (equation525 : Definition510Equation525BijectionBoundary
      N ell s parameters s_le_N)
    (equation526 : Definition510Equation526BijectionBoundary
      N ell s parameters s_le_N equation525)
    (sourceTerm : Definition510Equation525SourceIndex
      N ell s parameters s_le_N → ℝ)
    (pairTerm : Definition510Equation526PairIndex
      N ell s parameters → ℝ)
    (compatible : ∀ source,
      sourceTerm source =
        pairTerm (definition510Equation525526Equiv
          equation525 equation526 source))
    (sourceSummable : Summable sourceTerm) :
    Summable pairTerm ∧
      (∑' source, sourceTerm source) =
        ∑' pair, pairTerm pair := by
  let reindex := definition510Equation525526Equiv equation525 equation526
  have composedSummable : Summable (pairTerm ∘ reindex) :=
    sourceSummable.congr compatible
  refine ⟨reindex.summable_iff.mp composedSummable, ?_⟩
  calc
    (∑' source, sourceTerm source) =
        ∑' source, pairTerm (reindex source) :=
      tsum_congr compatible
    _ = ∑' pair, pairTerm pair := reindex.tsum_eq pairTerm

end

end Boltzmann.HardSphere
