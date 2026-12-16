module

public import Boltzmann.Molecule.Definition73GrowingHistorySuffixFactorization
public import Boltzmann.Molecule.Definition73BackwardPrefixJoint
public import Boltzmann.Molecule.Definition73GrowingPrefixForwardJoint

/-!
# Actual backward prefix with its genuine remaining future attached

The source joint measure retains a complete old prefix and the complete
later history produced by its ACTUAL forward suffix. Its SECOND marginal
is proved to be the existing later prefix measure. Nothing identifies its
first marginal with the earlier source: genuine future zero/infinite masses
are not normalized or discarded.

The backward-prefix/future kernel is explicitly the proved backward-prefix
kernel followed by that same forward suffix, retaining both histories.
The full joint identity follows from the proved prefix graph law and a
measurably constructed SAME test integrated over the genuine future fiber.
The actual live state at the split, every original bottom label, every old
ordered output/time and every later output/time remain jointly available.

Source construction, s-finiteness and exact second marginal work for every
real radius and natural dimension. Positive radius/dimension enter only
where the already proved backward-prefix contact reversal is used. There
is no assumed ordinary-volume past law, target joint identity, history
support, missing-future default or Markov normalization. Physical source
acceptance, unrestricted Delta and global cut gluing remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.BackwardPrefixFutureJoint

open Classical MeasureTheory ProbabilityTheory
open GrowingHistorySuffixFactorization GrowingPrefixForwardJoint BackwardPrefixJoint
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

local notation "Lines" => Definition73LinePhaseConfiguration d M

/-- Keep the actual old prefix AND the actual later history obtained by
running its genuine remaining forward steps. -/
def actualPrefixFutureJoint
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount) :
    Measure (Definition73GrowingHistoryPrefix d M start ×
      Definition73GrowingHistoryPrefix d M (start + remaining)) :=
  actualPrefixMeasure schedule hpath presentations epsilon start (by omega) ⊗ₘ
    growingHistorySuffixKernel schedule hpath presentations epsilon start remaining hbound

theorem sFinite_actualPrefixFutureJoint
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount) :
    SFinite (actualPrefixFutureJoint (d := d)
      schedule hpath presentations epsilon start remaining hbound) := by
  letI := sFinite_actualPrefixMeasure (d := d)
    schedule hpath presentations epsilon start (by omega)
  letI := isSFiniteKernel_growingHistorySuffixKernel (d := d)
    schedule hpath presentations epsilon start remaining hbound
  unfold actualPrefixFutureJoint
  infer_instance

/-- Only the SECOND marginal is the actual later prefix law. Future
contact mass can change the first marginal, which is not identified here. -/
theorem actualPrefixFutureJoint_snd
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount) :
    (actualPrefixFutureJoint (d := d)
      schedule hpath presentations epsilon start remaining hbound).snd =
      actualPrefixMeasure schedule hpath presentations epsilon (start + remaining) hbound := by
  letI := sFinite_actualPrefixMeasure (d := d)
    schedule hpath presentations epsilon start (by omega)
  letI := isSFiniteKernel_growingHistorySuffixKernel (d := d)
    schedule hpath presentations epsilon start remaining hbound
  rw [actualPrefixFutureJoint, Measure.snd_compProd]
  unfold actualPrefixMeasure
  rw [Measure.comp_assoc, growingHistoryPrefixKernel_eq_suffix_comp_prefix
    schedule hpath presentations epsilon start remaining hbound]

/-- A zero-length future retains the SAME history twice through the exact
diagonal map. This includes the zero-atom case allowed by the bound. -/
theorem actualPrefixFutureJoint_zero
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start : ℕ) (hbound : start + 0 ≤ M.atomCount) :
    actualPrefixFutureJoint (d := d)
        schedule hpath presentations epsilon start 0 hbound =
      (actualPrefixMeasure schedule hpath presentations epsilon start hbound).map
        (fun history => (history, history)) := by
  letI := sFinite_actualPrefixMeasure (d := d)
    schedule hpath presentations epsilon start hbound
  rw [actualPrefixFutureJoint, growingHistorySuffixKernel_zero, Measure.compProd_id]
  rfl

/-- Explicit backward-prefix/future kernel at the actual split live state.
Both histories are retained; the suffix depends on the complete old prefix. -/
def backwardPrefixFutureKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount) :
    Kernel Lines (Definition73GrowingHistoryPrefix d M start ×
      Definition73GrowingHistoryPrefix d M (start + remaining)) :=
  backwardPrefixKernel schedule hpath presentations epsilon start (by omega) ⊗ₖ
    (growingHistorySuffixKernel schedule hpath presentations epsilon start remaining hbound).comap
      (fun pair : Lines × Definition73GrowingHistoryPrefix d M start => pair.2)
      measurable_snd

theorem isSFiniteKernel_backwardPrefixFutureKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount) :
    IsSFiniteKernel (backwardPrefixFutureKernel (d := d)
      schedule hpath presentations epsilon start remaining hbound) := by
  letI := isSFiniteKernel_backwardPrefixKernel (d := d)
    schedule hpath presentations epsilon start (by omega)
  letI := isSFiniteKernel_growingHistorySuffixKernel (d := d)
    schedule hpath presentations epsilon start remaining hbound
  unfold backwardPrefixFutureKernel
  infer_instance

/-- Exact unnormalized fiber integral for the constructed past/future
kernel. A single test sees both complete histories together. -/
theorem lintegral_backwardPrefixFutureKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount) (live : Lines)
    {Q : Definition73GrowingHistoryPrefix d M start ×
      Definition73GrowingHistoryPrefix d M (start + remaining) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ pair, Q pair ∂backwardPrefixFutureKernel
      schedule hpath presentations epsilon start remaining hbound live) =
      ∫⁻ earlier, ∫⁻ later, Q (earlier, later)
        ∂growingHistorySuffixKernel schedule hpath presentations epsilon start remaining
          hbound earlier
        ∂backwardPrefixKernel schedule hpath presentations epsilon start (by omega) live := by
  letI := isSFiniteKernel_backwardPrefixKernel (d := d)
    schedule hpath presentations epsilon start (by omega)
  letI := isSFiniteKernel_growingHistorySuffixKernel (d := d)
    schedule hpath presentations epsilon start remaining hbound
  unfold backwardPrefixFutureKernel
  exact Kernel.lintegral_compProd _ _ _ hQ

/-- FULL joint law at the actual split, retaining actual live phases and
both complete histories. The needed prefix graph law is invoked as an
established theorem, never supplied as a hypothesis or replaced by a marginal claim. -/
theorem actualPrefixFutureJoint_map_eq_backwardPrefixFutureKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount) :
    (actualPrefixFutureJoint (d := d)
      schedule hpath presentations epsilon start remaining hbound).map
        (fun pair : Definition73GrowingHistoryPrefix d M start ×
            Definition73GrowingHistoryPrefix d M (start + remaining) =>
          (schedule.definition73GrowingLivePhaseReader hpath presentations start (by omega) pair.1,
            pair)) =
      (volume : Measure Lines) ⊗ₘ
        backwardPrefixFutureKernel schedule hpath presentations epsilon start remaining hbound := by
  let hstart : start ≤ M.atomCount := by omega
  let mu := actualPrefixMeasure (d := d) schedule hpath presentations epsilon start hstart
  let suffix := growingHistorySuffixKernel (d := d)
    schedule hpath presentations epsilon start remaining hbound
  let backward := backwardPrefixKernel (d := d)
    schedule hpath presentations epsilon start hstart
  letI : SFinite mu := sFinite_actualPrefixMeasure
    schedule hpath presentations epsilon start hstart
  letI : IsSFiniteKernel suffix := isSFiniteKernel_growingHistorySuffixKernel
    schedule hpath presentations epsilon start remaining hbound
  letI : IsSFiniteKernel backward := isSFiniteKernel_backwardPrefixKernel
    schedule hpath presentations epsilon start hstart
  letI := isSFiniteKernel_backwardPrefixFutureKernel (d := d)
    schedule hpath presentations epsilon start remaining hbound
  letI : SigmaFinite (volume : Measure Lines) := by
    change SigmaFinite (Measure.pi fun _ : M.Line => (volume : Measure (PhasePoint d)))
    exact Measure.pi.sigmaFinite _
  let oldGraph := fun history : Definition73GrowingHistoryPrefix d M start =>
    (schedule.definition73GrowingLivePhaseReader hpath presentations start hstart history, history)
  have hold : Measurable oldGraph :=
    (schedule.measurable_definition73GrowingLivePhaseReader
      hpath presentations start hstart).prodMk measurable_id
  let fullReader := fun pair : Definition73GrowingHistoryPrefix d M start ×
      Definition73GrowingHistoryPrefix d M (start + remaining) =>
    ((oldGraph pair.1).1, pair)
  have hreader : Measurable fullReader :=
    ((measurable_fst.comp hold).comp measurable_fst).prodMk measurable_id
  have hjoint : mu.map oldGraph = (volume : Measure Lines) ⊗ₘ backward :=
    actualPrefixMeasure_joint_eq_backwardPrefixKernel
      schedule hpath presentations hd he start hstart
  apply Measure.ext_of_lintegral _
  intro Q hQ
  let test := fun pair : Lines × Definition73GrowingHistoryPrefix d M start =>
    ∫⁻ later, Q (pair.1, (pair.2, later)) ∂suffix pair.2
  have htest : Measurable test := by
    have hcoordinates : Measurable (fun p :
        (Lines × Definition73GrowingHistoryPrefix d M start) ×
          Definition73GrowingHistoryPrefix d M (start + remaining) =>
        (p.1.1, (p.1.2, p.2))) := by fun_prop
    exact (hQ.comp hcoordinates).lintegral_kernel_prod_right'
      (κ := suffix.comap
        (fun pair : Lines × Definition73GrowingHistoryPrefix d M start => pair.2)
        measurable_snd)
  calc
    _ = ∫⁻ pair, Q (fullReader pair) ∂(mu ⊗ₘ suffix) := lintegral_map hQ hreader
    _ = ∫⁻ earlier, test (oldGraph earlier) ∂mu :=
      Measure.lintegral_compProd (hQ.comp hreader)
    _ = ∫⁻ pair, test pair ∂mu.map oldGraph := (lintegral_map htest hold).symm
    _ = ∫⁻ pair, test pair ∂((volume : Measure Lines) ⊗ₘ backward) := by rw [hjoint]
    _ = ∫⁻ live : Lines, ∫⁻ earlier, ∫⁻ later, Q (live, (earlier, later))
        ∂suffix earlier ∂backward live := Measure.lintegral_compProd htest
    _ = ∫⁻ live : Lines, ∫⁻ pair, Q (live, pair)
        ∂backwardPrefixFutureKernel
          schedule hpath presentations epsilon start remaining hbound live := by
      apply lintegral_congr
      intro live
      exact (lintegral_backwardPrefixFutureKernel
        schedule hpath presentations epsilon start remaining hbound live
        (hQ.comp (measurable_const.prodMk measurable_id))).symm
    _ = _ := (Measure.lintegral_compProd hQ).symm

/-- SAME arbitrary measurable nonnegative test of the split live state and
both complete histories, expressed using the constructed future kernel. -/
theorem lintegral_actualPrefixFutureJoint_eq_backwardPrefixFutureKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount)
    {Q : Lines × (Definition73GrowingHistoryPrefix d M start ×
      Definition73GrowingHistoryPrefix d M (start + remaining)) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ pair, Q
      (schedule.definition73GrowingLivePhaseReader hpath presentations start (by omega) pair.1,
        pair)
      ∂actualPrefixFutureJoint schedule hpath presentations epsilon start remaining hbound) =
      ∫⁻ live : Lines, ∫⁻ pair, Q (live, pair)
        ∂backwardPrefixFutureKernel
          schedule hpath presentations epsilon start remaining hbound live := by
  letI : SigmaFinite (volume : Measure Lines) := by
    change SigmaFinite (Measure.pi fun _ : M.Line => (volume : Measure (PhasePoint d)))
    exact Measure.pi.sigmaFinite _
  letI := isSFiniteKernel_backwardPrefixFutureKernel (d := d)
    schedule hpath presentations epsilon start remaining hbound
  have hreader : Measurable (fun pair : Definition73GrowingHistoryPrefix d M start ×
      Definition73GrowingHistoryPrefix d M (start + remaining) =>
    (schedule.definition73GrowingLivePhaseReader hpath presentations start (by omega) pair.1,
      pair)) :=
    ((schedule.measurable_definition73GrowingLivePhaseReader
      hpath presentations start (by omega)).comp measurable_fst).prodMk measurable_id
  rw [← lintegral_map hQ hreader,
    actualPrefixFutureJoint_map_eq_backwardPrefixFutureKernel
      schedule hpath presentations hd he start remaining hbound,
    Measure.lintegral_compProd hQ]

end

end Boltzmann.Molecule.BackwardPrefixFutureJoint
