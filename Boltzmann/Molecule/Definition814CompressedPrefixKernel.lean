module

public import Boltzmann.Molecule.Definition814CompressedPrefixCoordinates
public import Boltzmann.Molecule.Definition814ActualCompressedLocalKernel

/-!
# Independent source recursion on literal unconsumed phase branches

The initial source is the identity on the ORIGINAL bottom carrier. Each
step keeps its earlier compressed coordinates and draws only the next
literal complement/time block. Its law uses the previously decoded causal
incoming pair, not a marginal of a completed source. All untouched C/O
local laws retain their actual radial, flux, clock and possible zero mass.

The changing carriers and measurable structures are defined before this
kernel. No source equivalence is assumed or built into the recursion.
Selected vector copies are the only phase coordinates removed. This file
constructs the source and establishes its exact local fiber formula;
the decoder pushforward comparison is proved separately.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompressedPrefixKernel

open Classical MeasureTheory ProbabilityTheory
open ConsumedMaskScheduleGrouping ConsumedBranchLocalCompression
open CompressedPrefixCoordinates ActualCompressedLocalKernel
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)

/-- A next local complement/time law reading the decoded PRIOR prefix. -/
def compressedStepLocalKernel (index : Fin M.atomCount) (epsilon : ℝ) :
    Kernel
      (CompressedPrefix d schedule hpath presentations selection index.val
        (Nat.le_of_lt index.isLt))
      (CompressedOutput d (branchesAtIndex schedule hpath presentations selection index)) :=
  (compressedLocalKernel schedule hpath presentations selection index epsilon).comap
    (decodeCompressedPrefix schedule hpath presentations selection index.val
      (Nat.le_of_lt index.isLt))
    (measurable_decodeCompressedPrefix schedule hpath presentations selection index.val
      (Nat.le_of_lt index.isLt))

theorem isSFiniteKernel_compressedStepLocalKernel
    (index : Fin M.atomCount) (epsilon : ℝ) :
    IsSFiniteKernel (compressedStepLocalKernel (d := d)
      schedule hpath presentations selection index epsilon) := by
  letI := isSFiniteKernel_compressedLocalKernel (d := d)
    schedule hpath presentations selection index epsilon
  unfold compressedStepLocalKernel
  infer_instance

/-- Keep the complete earlier compressed prefix and append its actual
next complement/time output. No independent history is substituted. -/
def compressedStepKernel (index : Fin M.atomCount) (epsilon : ℝ) :
    Kernel
      (CompressedPrefix d schedule hpath presentations selection index.val
        (Nat.le_of_lt index.isLt))
      (CompressedPrefix d schedule hpath presentations selection (index.val + 1)
        (Nat.succ_le_of_lt index.isLt)) :=
  Kernel.id ×ₖ compressedStepLocalKernel schedule hpath presentations selection index epsilon

theorem isSFiniteKernel_compressedStepKernel (index : Fin M.atomCount) (epsilon : ℝ) :
    IsSFiniteKernel (compressedStepKernel (d := d)
      schedule hpath presentations selection index epsilon) := by
  letI := isSFiniteKernel_compressedStepLocalKernel (d := d)
    schedule hpath presentations selection index epsilon
  unfold compressedStepKernel
  infer_instance

/-- Exact local fiber: retain the supplied earlier compressed coordinates
while drawing the true next compressed local law. -/
theorem compressedStepKernel_apply (index : Fin M.atomCount) (epsilon : ℝ)
    (earlier : CompressedPrefix d schedule hpath presentations selection index.val
      (Nat.le_of_lt index.isLt)) :
    compressedStepKernel (d := d) schedule hpath presentations selection index epsilon earlier =
      (compressedLocalKernel schedule hpath presentations selection index epsilon
        (decodeCompressedPrefix schedule hpath presentations selection index.val
          (Nat.le_of_lt index.isLt) earlier)).map (fun output => (earlier, output)) := by
  letI := isSFiniteKernel_compressedStepLocalKernel (d := d)
    schedule hpath presentations selection index epsilon
  apply Measure.ext_of_lintegral _
  intro test htest
  have hpair : Measurable (fun output : CompressedOutput d
      (branchesAtIndex schedule hpath presentations selection index) => (earlier, output)) :=
    measurable_const.prodMk measurable_id
  rw [compressedStepKernel, Kernel.lintegral_id_prod htest]
  exact (lintegral_map htest hpair).symm

/-- Independent bounded recursion: original bottom identity, followed
causally by the changing-carrier compressed steps. -/
def compressedPrefixKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (epsilon : ℝ) :
    (count : ℕ) → (bound : count ≤ M.atomCount) →
      Kernel (Definition73BottomEndPhaseConfiguration d M)
        (CompressedPrefix d schedule hpath presentations selection count bound)
  | 0, _ => Kernel.id
  | count + 1, bound =>
      compressedStepKernel schedule hpath presentations selection
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩ epsilon ∘ₖ
          compressedPrefixKernel schedule hpath presentations selection epsilon count
            (Nat.le_trans (Nat.le_succ count) bound)

theorem compressedPrefixKernel_zero (epsilon : ℝ) (bound : 0 ≤ M.atomCount) :
    compressedPrefixKernel (d := d)
      schedule hpath presentations selection epsilon 0 bound = Kernel.id := rfl

theorem compressedPrefixKernel_succ (epsilon : ℝ) (count : ℕ)
    (bound : count + 1 ≤ M.atomCount) :
    compressedPrefixKernel (d := d) schedule hpath presentations selection epsilon
        (count + 1) bound =
      compressedStepKernel schedule hpath presentations selection
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩ epsilon ∘ₖ
          compressedPrefixKernel schedule hpath presentations selection epsilon count
            (Nat.le_trans (Nat.le_succ count) bound) := rfl

/-- S-finiteness is established from the actual local laws, before any
product or composition identity is used; unit mass is not asserted. -/
theorem isSFiniteKernel_compressedPrefixKernel (epsilon : ℝ) (count : ℕ)
    (bound : count ≤ M.atomCount) :
    IsSFiniteKernel (compressedPrefixKernel (d := d)
      schedule hpath presentations selection epsilon count bound) := by
  revert bound
  induction count with
  | zero =>
      intro bound
      rw [compressedPrefixKernel_zero]
      infer_instance
  | succ count ih =>
      intro bound
      rw [compressedPrefixKernel_succ]
      letI := ih (Nat.le_trans (Nat.le_succ count) bound)
      letI := isSFiniteKernel_compressedStepKernel (d := d)
        schedule hpath presentations selection
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩ epsilon
      infer_instance

end

end Boltzmann.Molecule.CompressedPrefixKernel
