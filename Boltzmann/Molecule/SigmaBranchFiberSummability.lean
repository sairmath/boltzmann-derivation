module

public import Boltzmann.Molecule.PartialEquivSourceFiberTransfer
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Absolute summability and exact regrouping of genuine branch fibers

Locked source: arXiv:2408.07818v3, equation (3.4) and Appendix A
(A.1)--(A.2), printed pages 30 and 187. Every branch fiber below is
the literal original-input source fiber of its genuine partial equivalence.
Its individual real series is summable by the already proved singleton
property. The ADDITIONAL hypothesis is summability, across branches, of
the sums of absolute density values; this is not inferred from countability
or from convergence of an aggregate signed sum.

The nonnegative sigma summability theorem then derives absolute and signed
summability on the full sigma, and the exact iterated-series formula.
A supplied genuine equivalence with a literal original-point reader
transfers these facts to a good or raw fiber without changing its density.
Applications must prove that equivalence and the branchwise absolute
summability. No measure, almost-everywhere assertion, dynamical existence,
or integral-preservation hypothesis is introduced by this algebraic module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

variable {α β ι : Type*}

/-- Genuine branchwise absolute summability derives absolute summability
on the entire sigma. Every inner series is separately known summable. -/
theorem summable_abs_sigmaPartialEquivSourceFiber
    (branches : ι → PartialEquiv α β) (f : α → ℝ) (output : β)
    (habs : Summable (fun index =>
      ∑' point : PartialEquivSourceFiber (branches index) output, |f point.1|)) :
    Summable (fun entry : Σ index, PartialEquivSourceFiber (branches index) output =>
      |f entry.2.1|) := by
  apply (summable_sigma_of_nonneg
    (fun entry : Σ index, PartialEquivSourceFiber (branches index) output =>
      abs_nonneg (f entry.2.1))).mpr
  exact ⟨fun index => summable_partialEquivSourceFiber
    (branches index) (fun initial => |f initial|) output, habs⟩

/-- Signed sigma summability follows from its proved absolute
summability, not merely from summability of the signed branch totals. -/
theorem summable_sigmaPartialEquivSourceFiber
    (branches : ι → PartialEquiv α β) (f : α → ℝ) (output : β)
    (habs : Summable (fun index =>
      ∑' point : PartialEquivSourceFiber (branches index) output, |f point.1|)) :
    Summable (fun entry : Σ index, PartialEquivSourceFiber (branches index) output =>
      f entry.2.1) := by
  have normSummable : Summable
      (fun entry : Σ index, PartialEquivSourceFiber (branches index) output =>
        ‖f entry.2.1‖) := by
    simpa only [Real.norm_eq_abs] using
      summable_abs_sigmaPartialEquivSourceFiber branches f output habs
  exact normSummable.of_norm

/-- Exact regrouping of the actually summable sigma into its literal
source-fiber sums, without discarding any original input. -/
theorem tsum_sigmaPartialEquivSourceFiber_eq_iterated
    (branches : ι → PartialEquiv α β) (f : α → ℝ) (output : β)
    (habs : Summable (fun index =>
      ∑' point : PartialEquivSourceFiber (branches index) output, |f point.1|)) :
    (∑' entry : Σ index, PartialEquivSourceFiber (branches index) output, f entry.2.1) =
      ∑' index, ∑' point : PartialEquivSourceFiber (branches index) output, f point.1 :=
  (summable_sigmaPartialEquivSourceFiber branches f output habs).tsum_sigma

/-- An exact point-preserving fiber equivalence transfers the derived
absolute sigma summability to the original density on that fiber. -/
theorem summable_abs_of_equivSigmaPartialEquivSourceFiber
    {γ : Type*} (branches : ι → PartialEquiv α β) (f : α → ℝ) (output : β)
    (equiv : γ ≃ Σ index, PartialEquivSourceFiber (branches index) output)
    (initial : γ → α) (reader : ∀ point, (equiv point).2.1 = initial point)
    (habs : Summable (fun index =>
      ∑' point : PartialEquivSourceFiber (branches index) output, |f point.1|)) :
    Summable (fun point : γ => |f (initial point)|) := by
  have pulled : Summable (fun point : γ => |f (equiv point).2.1|) :=
    equiv.summable_iff.mpr
      (summable_abs_sigmaPartialEquivSourceFiber branches f output habs)
  exact pulled.congr (fun point => congrArg (fun value => |f value|) (reader point))

/-- The signed density on the original fiber is genuinely summable
under the same exact equivalence and proved absolute branch bound. -/
theorem summable_of_equivSigmaPartialEquivSourceFiber
    {γ : Type*} (branches : ι → PartialEquiv α β) (f : α → ℝ) (output : β)
    (equiv : γ ≃ Σ index, PartialEquivSourceFiber (branches index) output)
    (initial : γ → α) (reader : ∀ point, (equiv point).2.1 = initial point)
    (habs : Summable (fun index =>
      ∑' point : PartialEquivSourceFiber (branches index) output, |f point.1|)) :
    Summable (fun point : γ => f (initial point)) := by
  have pulled : Summable (fun point : γ => f (equiv point).2.1) :=
    equiv.summable_iff.mpr
      (summable_sigmaPartialEquivSourceFiber branches f output habs)
  exact pulled.congr (fun point => congrArg f (reader point))

/-- Exact original-fiber density sum equals the genuine iterated branch
sum. The reader, not a cardinality argument, identifies density values. -/
theorem tsum_of_equivSigmaPartialEquivSourceFiber_eq_iterated
    {γ : Type*} (branches : ι → PartialEquiv α β) (f : α → ℝ) (output : β)
    (equiv : γ ≃ Σ index, PartialEquivSourceFiber (branches index) output)
    (initial : γ → α) (reader : ∀ point, (equiv point).2.1 = initial point)
    (habs : Summable (fun index =>
      ∑' point : PartialEquivSourceFiber (branches index) output, |f point.1|)) :
    (∑' point : γ, f (initial point)) =
      ∑' index, ∑' point : PartialEquivSourceFiber (branches index) output, f point.1 := by
  calc
    (∑' point : γ, f (initial point)) = ∑' point : γ, f (equiv point).2.1 :=
      tsum_congr (fun point => congrArg f (reader point).symm)
    _ = ∑' entry : Σ index, PartialEquivSourceFiber (branches index) output, f entry.2.1 :=
      equiv.tsum_eq (fun entry => f entry.2.1)
    _ = ∑' index, ∑' point : PartialEquivSourceFiber (branches index) output, f point.1 :=
      tsum_sigmaPartialEquivSourceFiber_eq_iterated branches f output habs

end

end Boltzmann.Molecule
