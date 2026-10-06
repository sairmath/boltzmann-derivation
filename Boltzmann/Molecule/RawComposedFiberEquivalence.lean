module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Exact original-input fibers of a composition

Locked source: arXiv:2408.07818v3, equation (3.4) and the
composition discussion in Appendix A. The literal preimage of a composed
map is equivalent to the sigma of its two successive literal preimages.
Both directions retain the original input point; the intermediate point
is its actual first image, not an independently chosen representative.

Reindexing by this equivalence preserves real densities and summability.
Regrouping into an iterated series additionally uses absolute summability
on the FULL composed fiber. Every inner absolute series is then derived
summable. There is no countability, measurable-map, AE-flow, semigroup,
or signed-cancellation premise in this algebraic module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

variable {α β γ : Type*}

/-- Exact two-stage decomposition of the literal raw composition fiber.
The inverse forgets only the uniquely determined intermediate image. -/
def rawComposedFiberEquivSigma (first : α → β) (second : β → γ) (output : γ) :
    {initial // second (first initial) = output} ≃
      Σ middle : {middle // second middle = output},
        {initial // first initial = middle.1} where
  toFun initial := ⟨⟨first initial.1, initial.property⟩, ⟨initial.1, rfl⟩⟩
  invFun entry := ⟨entry.2.1, (congrArg second entry.2.property).trans entry.1.property⟩
  left_inv _initial := by
    apply Subtype.ext
    rfl
  right_inv entry := by
    rcases entry with ⟨⟨middle, _reachesOutput⟩, ⟨initial, reachesMiddle⟩⟩
    dsimp at reachesMiddle
    subst middle
    rfl

/-- The intermediate point is the actual first image of the original
input, including when either raw fiber is empty. -/
@[simp]
theorem rawComposedFiberEquivSigma_apply_middle
    (first : α → β) (second : β → γ) (output : γ)
    (initial : {initial // second (first initial) = output}) :
    (rawComposedFiberEquivSigma first second output initial).1.1 = first initial.1 := rfl

/-- The forward equivalence keeps the exact original input point. -/
@[simp]
theorem rawComposedFiberEquivSigma_apply_val
    (first : α → β) (second : β → γ) (output : γ)
    (initial : {initial // second (first initial) = output}) :
    (rawComposedFiberEquivSigma first second output initial).2.1 = initial.1 := rfl

/-- The inverse equivalence also keeps the exact original input point. -/
@[simp]
theorem rawComposedFiberEquivSigma_symm_apply_val
    (first : α → β) (second : β → γ) (output : γ)
    (entry : Σ middle : {middle // second middle = output},
      {initial // first initial = middle.1}) :
    ((rawComposedFiberEquivSigma first second output).symm entry).1 = entry.2.1 := rfl

/-- Any original-input observable, not just a real density, is read
unchanged by the exact composition-fiber equivalence. -/
theorem rawComposedFiberEquivSigma_apply_value {δ : Type*}
    (first : α → β) (second : β → γ) (output : γ) (density : α → δ)
    (initial : {initial // second (first initial) = output}) :
    density (rawComposedFiberEquivSigma first second output initial).2.1 =
      density initial.1 := rfl

/-- Signed summability is invariant under exact fiber reindexing.
This equivalence alone makes no iterated-sum assertion. -/
theorem summable_rawComposedFiber_iff_sigma
    (first : α → β) (second : β → γ) (output : γ) (density : α → ℝ) :
    Summable (fun initial : {initial // second (first initial) = output} => density initial.1) ↔
      Summable (fun entry : Σ middle : {middle // second middle = output},
        {initial // first initial = middle.1} => density entry.2.1) :=
  (rawComposedFiberEquivSigma first second output).summable_iff
    (f := fun entry : Σ middle : {middle // second middle = output},
      {initial // first initial = middle.1} => density entry.2.1)

/-- Absolute summability is invariant under the SAME exact reindexing. -/
theorem summable_abs_rawComposedFiber_iff_sigma
    (first : α → β) (second : β → γ) (output : γ) (density : α → ℝ) :
    Summable (fun initial : {initial // second (first initial) = output} => |density initial.1|) ↔
      Summable (fun entry : Σ middle : {middle // second middle = output},
        {initial // first initial = middle.1} => |density entry.2.1|) :=
  summable_rawComposedFiber_iff_sigma first second output (fun initial => |density initial|)

/-- Full composition-fiber absolute summability is exactly all inner
absolute summability together with summability of their nonnegative totals.
Neither the inner condition nor the absolute outer condition is omitted. -/
theorem summable_abs_rawComposedFiber_iff_iterated
    (first : α → β) (second : β → γ) (output : γ) (density : α → ℝ) :
    Summable (fun initial : {initial // second (first initial) = output} => |density initial.1|) ↔
      (∀ middle : {middle // second middle = output},
        Summable (fun initial : {initial // first initial = middle.1} => |density initial.1|)) ∧
      Summable (fun middle : {middle // second middle = output} =>
        ∑' initial : {initial // first initial = middle.1}, |density initial.1|) :=
  (summable_abs_rawComposedFiber_iff_sigma first second output density).trans
    (summable_sigma_of_nonneg (fun entry :
      Σ middle : {middle // second middle = output},
        {initial // first initial = middle.1} => abs_nonneg (density entry.2.1)))

/-- Literal-series reindexing is unconditional because it uses an actual
equivalence. Regrouping into inner sums is intentionally separate below. -/
theorem tsum_rawComposedFiber_eq_sigma
    (first : α → β) (second : β → γ) (output : γ) (density : α → ℝ) :
    (∑' initial : {initial // second (first initial) = output}, density initial.1) =
      ∑' entry : Σ middle : {middle // second middle = output},
        {initial // first initial = middle.1}, density entry.2.1 :=
  (rawComposedFiberEquivSigma first second output).tsum_eq (fun entry => density entry.2.1)

/-- The actual signed composition-fiber sum equals the actual iterated
fiber sum when the FULL composition density is absolutely summable.
All inner signed series follow from sigma summability, not a new premise. -/
theorem tsum_rawComposedFiber_eq_iterated_of_summable_abs
    (first : α → β) (second : β → γ) (output : γ) (density : α → ℝ)
    (absolute : Summable
      (fun initial : {initial // second (first initial) = output} => |density initial.1|)) :
    (∑' initial : {initial // second (first initial) = output}, density initial.1) =
      ∑' middle : {middle // second middle = output},
        ∑' initial : {initial // first initial = middle.1}, density initial.1 := by
  have sigmaAbsolute :=
    (summable_abs_rawComposedFiber_iff_sigma first second output density).mp absolute
  have sigmaNorm : Summable (fun entry :
      Σ middle : {middle // second middle = output},
        {initial // first initial = middle.1} => ‖density entry.2.1‖) := by
    simpa only [Real.norm_eq_abs] using sigmaAbsolute
  exact (tsum_rawComposedFiber_eq_sigma first second output density).trans
    sigmaNorm.of_norm.tsum_sigma

/-- The same derived regrouping for the nonnegative absolute-density sum;
this is distinct from the absolute value of the signed sum. -/
theorem tsum_abs_rawComposedFiber_eq_iterated_of_summable_abs
    (first : α → β) (second : β → γ) (output : γ) (density : α → ℝ)
    (absolute : Summable
      (fun initial : {initial // second (first initial) = output} => |density initial.1|)) :
    (∑' initial : {initial // second (first initial) = output}, |density initial.1|) =
      ∑' middle : {middle // second middle = output},
        ∑' initial : {initial // first initial = middle.1}, |density initial.1| := by
  exact tsum_rawComposedFiber_eq_iterated_of_summable_abs first second output
    (fun initial => |density initial|) (by simpa only [abs_abs] using absolute)

end

end Boltzmann.Molecule
