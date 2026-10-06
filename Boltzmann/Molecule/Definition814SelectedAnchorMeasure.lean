module

public import Boltzmann.Molecule.Definition814DiracCopyChain

/-!
# Proposition 8.14: selected-chain and anchor-star Dirac measures

Locked source: arXiv:2408.07818v3, equation (8.6), printed page 73.

A causal parent schedule constructs genuine residual-Dirac integrations:
the new coordinate is integrated against `delta(child - prefix(parent))`.
Induction proves the resulting fibre has unit Dirac mass at the constant
vector. The selected/anchor specialization first appends the remaining
selected coordinates using the immediately preceding selected coordinate,
and then appends each unselected coordinate using coordinate zero as its
fixed highest-selected anchor. It is NOT defined as the diagonal measure.

The carrier is explicitly selected-first: `r + 1` selected coordinates and
`u` unselected coordinates, a total of `r + u + 1 = (r + 1) + u` coordinates.
The zero values `r = 0` and `u = 0` are included without extra premises.
Original bond enumeration, the selected-index permutation, and the actual
Definition 8.12(3) associated-variable assignment are separate dependencies.
The equality proved here is between normalized measures on this ordered
implementation carrier, not yet a source-carrier cutting-operator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem measurable_parent_snoc_phase (n : ℕ) :
    Measurable (fun pair : (Fin n → PhasePoint d) × PhasePoint d =>
      (Fin.snoc pair.1 pair.2 : Fin (n + 1) → PhasePoint d)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using
      (measurable_snd : Measurable
        (fun pair : (Fin n → PhasePoint d) × PhasePoint d => pair.2))
  · simpa only [Fin.snoc_castSucc, Function.comp_def] using
      ((measurable_pi_apply j).comp measurable_fst : Measurable
        (fun pair : (Fin n → PhasePoint d) × PhasePoint d => pair.1 j))

private theorem measurable_parent_snoc_fixed {n : ℕ}
    (phases : Fin n → PhasePoint d) :
    Measurable (fun child : PhasePoint d =>
      (Fin.snoc phases child : Fin (n + 1) → PhasePoint d)) :=
  (measurable_parent_snoc_phase n).comp
    (measurable_const.prodMk measurable_id)

/-- Append the literal residual Dirac against an arbitrary already present
parent coordinate. The parent cannot refer to the new coordinate. -/
def definition814ParentCopyStepMeasure {n : ℕ} (parent : Fin (n + 1))
    (phases : Fin (n + 1) → PhasePoint d) :
    Measure (Fin (n + 1 + 1) → PhasePoint d) :=
  (definition814SerialResidualDirac (phases parent)).map
    (fun child => Fin.snoc phases child)

/-- Exact normalization of the genuine residual-Dirac extension. -/
theorem definition814ParentCopyStepMeasure_eq_dirac {n : ℕ}
    (parent : Fin (n + 1)) (phases : Fin (n + 1) → PhasePoint d) :
    definition814ParentCopyStepMeasure parent phases =
      Measure.dirac (Fin.snoc phases (phases parent)) := by
  rw [definition814ParentCopyStepMeasure,
    definition814SerialResidualDirac_eq_dirac,
    Measure.map_dirac' (measurable_parent_snoc_fixed phases)]

/-- The parent-dependent true extension fibres form a measurable family. -/
theorem measurable_definition814ParentCopyStepMeasure {n : ℕ}
    (parent : Fin (n + 1)) :
    Measurable (definition814ParentCopyStepMeasure (d := d) parent) := by
  change Measurable (fun phases : Fin (n + 1) → PhasePoint d =>
    definition814ParentCopyStepMeasure parent phases)
  simp_rw [definition814ParentCopyStepMeasure_eq_dirac]
  exact Measure.measurable_dirac.comp
    ((measurable_parent_snoc_phase (n + 1)).comp
      (measurable_id.prodMk (measurable_pi_apply parent)))

/-- An independently constructed finite family of causal residual-Dirac
integrations. At step `n`, `parents n` selects one of the existing `n + 1`
coordinates; the complete prefix is retained. -/
def definition814CausalCopyFiber (d : ℕ)
    (parents : ∀ n : ℕ, Fin (n + 1)) :
    (n : ℕ) → PhasePoint d → Measure (Fin (n + 1) → PhasePoint d)
  | 0, root => Measure.dirac (fun _ : Fin 1 => root)
  | n + 1, root => (definition814CausalCopyFiber d parents n root).bind
      (definition814ParentCopyStepMeasure (parents n))

/-- Exact recursive lower-integral formula, retaining the actual translated
Dirac factor and the selected parent coordinate. -/
theorem lintegral_definition814CausalCopyFiber_succ
    (parents : ∀ n : ℕ, Fin (n + 1)) (n : ℕ) (root : PhasePoint d)
    {Q : (Fin (n + 1 + 1) → PhasePoint d) → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ phases, Q phases ∂definition814CausalCopyFiber d parents (n + 1) root =
      ∫⁻ previous, ∫⁻ child, Q (Fin.snoc previous child)
        ∂definition814SerialResidualDirac (previous (parents n))
        ∂definition814CausalCopyFiber d parents n root := by
  rw [definition814CausalCopyFiber,
    Measure.lintegral_bind
      (measurable_definition814ParentCopyStepMeasure (parents n)).aemeasurable
      hQ.aemeasurable]
  apply lintegral_congr
  intro previous
  exact lintegral_map hQ (measurable_parent_snoc_fixed previous)

/-- Every causal copy fibre is exactly the unit Dirac at the constant
coordinate vector, proved through its independent measure recursion. -/
theorem definition814CausalCopyFiber_eq_dirac
    (parents : ∀ n : ℕ, Fin (n + 1)) (n : ℕ) (root : PhasePoint d) :
    definition814CausalCopyFiber d parents n root =
      Measure.dirac (fun _ : Fin (n + 1) => root) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [definition814CausalCopyFiber, ih,
        Measure.dirac_bind (measurable_definition814ParentCopyStepMeasure (parents n)),
        definition814ParentCopyStepMeasure_eq_dirac]
      congr 1
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]

/-- The whole causal fibre depends measurably on its retained free root. -/
theorem measurable_definition814CausalCopyFiber
    (parents : ∀ n : ℕ, Fin (n + 1)) (n : ℕ) :
    Measurable (definition814CausalCopyFiber d parents n) := by
  change Measurable (fun root : PhasePoint d =>
    definition814CausalCopyFiber d parents n root)
  simp_rw [definition814CausalCopyFiber_eq_dirac]
  exact Measure.measurable_dirac.comp
    (measurable_pi_iff.mpr fun _ => measurable_id)

/-- Exact root-measure normalization for every causal schedule. -/
theorem bind_definition814CausalCopyFiber_eq_diagonal
    (parents : ∀ n : ℕ, Fin (n + 1)) (n : ℕ)
    (rootMeasure : Measure (PhasePoint d)) :
    rootMeasure.bind (definition814CausalCopyFiber d parents n) =
      rootMeasure.map (fun root : PhasePoint d =>
        fun _ : Fin (n + 1) => root) := by
  change rootMeasure.bind (fun root : PhasePoint d =>
    definition814CausalCopyFiber d parents n root) = _
  simp_rw [definition814CausalCopyFiber_eq_dirac]
  exact Measure.bind_dirac_eq_map rootMeasure
    (measurable_pi_iff.mpr fun _ => measurable_id)

/-- The selected-first schedule for (8.6): the first `r` added coordinates
follow the selected chain, and every later coordinate reads anchor zero. -/
def definition814SelectedAnchorParents (r n : ℕ) : Fin (n + 1) :=
  if n < r then Fin.last n else 0

/-- Each additional selected coordinate reads its immediate predecessor. -/
theorem definition814SelectedAnchorParents_of_selected {r n : ℕ}
    (selected : n < r) :
    definition814SelectedAnchorParents r n = Fin.last n := by
  simp only [definition814SelectedAnchorParents, ite_eq_left selected]

/-- Each unselected coordinate reads the same highest-selected anchor. -/
theorem definition814SelectedAnchorParents_of_unselected {r n : ℕ}
    (unselected : r ≤ n) :
    definition814SelectedAnchorParents r n = 0 := by
  simp only [definition814SelectedAnchorParents, ite_eq_right (Nat.not_lt.mpr unselected)]

/-- The independent selected-chain plus anchor-star fibre, on the ordered
selected-first carrier. There are `r + 1` selected and `u` unselected phases. -/
def definition814SelectedAnchorFiber (d r u : ℕ) (root : PhasePoint d) :
    Measure (Fin (r + u + 1) → PhasePoint d) :=
  definition814CausalCopyFiber d (definition814SelectedAnchorParents r) (r + u) root

/-- The first stage has precisely the successive selected-chain factors. -/
theorem lintegral_definition814SelectedChainStep
    (r n : ℕ) (selected : n < r) (root : PhasePoint d)
    {Q : (Fin (n + 1 + 1) → PhasePoint d) → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ phases, Q phases
        ∂definition814CausalCopyFiber d (definition814SelectedAnchorParents r)
          (n + 1) root =
      ∫⁻ previous, ∫⁻ child, Q (Fin.snoc previous child)
        ∂definition814SerialResidualDirac (previous (Fin.last n))
        ∂definition814CausalCopyFiber d (definition814SelectedAnchorParents r)
          n root := by
  rw [lintegral_definition814CausalCopyFiber_succ _ _ _ hQ,
    definition814SelectedAnchorParents_of_selected selected]

/-- After the selected stage, each genuine added factor is the translated
Dirac against coordinate zero, retaining all previous selected/star factors. -/
theorem lintegral_definition814SelectedAnchorFiber_succ
    (r u : ℕ) (root : PhasePoint d)
    {Q : (Fin (r + (u + 1) + 1) → PhasePoint d) → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ phases, Q phases ∂definition814SelectedAnchorFiber d r (u + 1) root =
      ∫⁻ previous, ∫⁻ child, Q (Fin.snoc previous child)
        ∂definition814SerialResidualDirac (previous 0)
        ∂definition814SelectedAnchorFiber d r u root := by
  change (∫⁻ phases, Q phases
      ∂(definition814CausalCopyFiber d (definition814SelectedAnchorParents r)
          (r + u) root).bind
        (definition814ParentCopyStepMeasure
          (definition814SelectedAnchorParents r (r + u)))) =
    ∫⁻ previous, ∫⁻ child, Q (Fin.snoc previous child)
      ∂definition814SerialResidualDirac (previous 0)
      ∂definition814CausalCopyFiber d (definition814SelectedAnchorParents r)
        (r + u) root
  rw [Measure.lintegral_bind
    (measurable_definition814ParentCopyStepMeasure
      (definition814SelectedAnchorParents r (r + u))).aemeasurable
    hQ.aemeasurable]
  apply lintegral_congr
  intro previous
  change (∫⁻ phases, Q phases
      ∂(definition814SerialResidualDirac
          (previous (definition814SelectedAnchorParents r (r + u)))).map
        (fun child => Fin.snoc previous child)) = _
  rw [lintegral_map hQ (measurable_parent_snoc_fixed previous),
    definition814SelectedAnchorParents_of_unselected (Nat.le_add_right r u)]

/-- The independent selected/star fibre equals the original chain fibre on
this SAME ordered implementation carrier. This includes `r = 0` and `u = 0`. -/
theorem definition814SelectedAnchorFiber_eq_copyChain
    (r u : ℕ) (root : PhasePoint d) :
    definition814SelectedAnchorFiber d r u root =
      definition814CopyChainFiber d (r + u) root := by
  rw [definition814SelectedAnchorFiber, definition814CausalCopyFiber_eq_dirac,
    definition814CopyChainFiber_eq_dirac]

/-- The selected/star measure retains one free root integrated against the
original phase-space volume; it is defined by the actual causal fibre bind. -/
def definition814SelectedAnchorMeasure (d r u : ℕ) :
    Measure (Fin (r + u + 1) → PhasePoint d) :=
  (volume : Measure (PhasePoint d)).bind (definition814SelectedAnchorFiber d r u)

/-- Equality of the two independently constructed normalized measures, on
the same selected-first coordinate type. No support-only argument is used. -/
theorem definition814SelectedAnchorMeasure_eq_copyChain (d r u : ℕ) :
    definition814SelectedAnchorMeasure d r u =
      definition814CopyChainMeasure d (r + u) := by
  change (volume : Measure (PhasePoint d)).bind
      (definition814SelectedAnchorFiber d r u) =
    (volume : Measure (PhasePoint d)).bind (definition814CopyChainFiber d (r + u))
  exact congrArg
    (fun fiber : PhasePoint d → Measure (Fin (r + u + 1) → PhasePoint d) =>
      (volume : Measure (PhasePoint d)).bind fiber)
    (funext (definition814SelectedAnchorFiber_eq_copyChain (d := d) r u))

/-- The common diagonal normalization keeps the original root volume. -/
theorem definition814SelectedAnchorMeasure_eq_diagonal (d r u : ℕ) :
    definition814SelectedAnchorMeasure d r u =
      (volume : Measure (PhasePoint d)).map
        (fun root : PhasePoint d => fun _ : Fin (r + u + 1) => root) := by
  rw [definition814SelectedAnchorMeasure_eq_copyChain,
    definition814CopyChainMeasure_eq_diagonal]

/-- The full nonnegative selected/star integral, including infinite values. -/
theorem lintegral_definition814SelectedAnchorMeasure
    (r u : ℕ) {Q : (Fin (r + u + 1) → PhasePoint d) → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ phases, Q phases ∂definition814SelectedAnchorMeasure d r u =
      ∫⁻ root : PhasePoint d, Q (fun _ => root) := by
  rw [definition814SelectedAnchorMeasure_eq_copyChain]
  exact lintegral_definition814CopyChainMeasure (r + u) hQ

/-- No unselected coordinates: the entire selected/star measure is the
ordinary selected-chain measure, including the singleton-root case. -/
theorem definition814SelectedAnchorMeasure_zero_unselected (d r : ℕ) :
    definition814SelectedAnchorMeasure d r 0 =
      definition814CopyChainMeasure d r := by
  simpa only [Nat.add_zero] using
    definition814SelectedAnchorMeasure_eq_copyChain d r 0

end

end Boltzmann.Molecule
