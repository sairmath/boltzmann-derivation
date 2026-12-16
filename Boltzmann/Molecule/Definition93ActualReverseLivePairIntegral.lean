module

public import Boltzmann.Molecule.Definition73BackwardPrefixSuccessor

/-!
# Actual reverse live step in native ordered-pair coordinates

Locked arXiv:2408.07818v3, Definition 7.3,
Remark 7.7 and the two-contact expansion in Proposition 9.3(1), printed
pages 78--79. This is the exact local measure reader needed after the
original two-step backward source recursion has been unrolled.

The actual scheduled kind chooses its existing C reverse-contact kernel
or O regular kernel. The native pair draw writes ONLY the two actual
owner lines, retains every spectator, and keeps its signed clock. The
same measurable test of the complete resulting line state is integrated.
No supplied source identity, contact support, probability normalization,
positivity, all-C restriction or replacement of a singular input by volume
is involved. Full mixed-fixed source assembly remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualReverseLivePairIntegral

open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixSuccessor LiveLineJointReversal CollisionJointReversal
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Exact native pair-kernel integral for EVERY current complete line
tuple and the actual scheduled kind. Both original owner lines and all
complementary coordinates are retained by the displayed literal update. -/
theorem lintegral_actualReverseLiveKernel_pair
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ)
    (top : Definition73LinePhaseConfiguration d M)
    {Q : ℝ × Definition73LinePhaseConfiguration d M → ℝ≥0∞} (hQ : Measurable Q) :
    let owners := actualBottomOwnerPair schedule presentations index
    let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
        (ℝ × (PhasePoint d × PhasePoint d)) :=
      fun kind => match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)
    (∫⁻ output, Q output
      ∂actualReverseLiveKernel schedule hpath presentations index epsilon top) =
      ∫⁻ output, Q (output.1,
        Function.update (Function.update top owners.1 output.2.1) owners.2 output.2.2)
        ∂backward (M.atomKind (schedule.atomAt index))
          (actualTopOutputPair schedule presentations index top) := by
  let owners := actualBottomOwnerPair schedule presentations index
  let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    fun kind => match kind with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  change (∫⁻ output, Q output
      ∂actualReverseLiveKernel schedule hpath presentations index epsilon top) =
    ∫⁻ output, Q (output.1,
      Function.update (Function.update top owners.1 output.2.1) owners.2 output.2.2)
      ∂backward (M.atomKind (schedule.atomAt index))
        (actualTopOutputPair schedule presentations index top)
  have reader_measurable : Measurable
      (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
        (output.1,
          Function.update (Function.update top owners.1 output.2.1) owners.2 output.2.2)) := by
    fun_prop
  cases kind : M.atomKind (schedule.atomAt index) with
  | C =>
    rw [actualReverseLiveKernel_of_C schedule hpath presentations index epsilon kind,
      reverseCollisionLiveLineKernel_apply]
    simpa only [backward, kind, actualTopOutputPair, owners] using
      (lintegral_map (μ := reverseContactKernel d epsilon
        (actualTopOutputPair schedule presentations index top)) hQ reader_measurable)
  | O =>
    rw [actualReverseLiveKernel_of_O schedule hpath presentations index epsilon kind,
      forwardLiveLineKernel_apply]
    simpa only [backward, kind, Kernel.comap_apply, actualTopOutputPair, owners] using
      (lintegral_map (μ := definition73RegularContactKernel d .O
        (epsilon, actualTopOutputPair schedule presentations index top)) hQ reader_measurable)

end

end Boltzmann.Molecule.ActualReverseLivePairIntegral
