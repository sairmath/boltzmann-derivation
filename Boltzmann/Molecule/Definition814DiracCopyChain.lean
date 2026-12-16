module

public import Boltzmann.Molecule.Definition73LocalVectorDelta
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# Proposition 8.14: the normalized ordered copy-chain measure

Locked source: arXiv:2408.07818v3, equation (8.5), printed page 73,
and the vector Dirac factors in equation (7.4), printed page 64.

This module supplies one finite-chain measure dependency. A chain with `n + 1`
ordered phase coordinates is constructed recursively by integrating the
literal translated residual Dirac `delta(child - parent)` at each new
coordinate. The root is then integrated against its original phase-space
Lebesgue volume. Only afterwards is the resulting measure proved equal to
the diagonal pushforward, with no unspecified diagonal normalization.

`Fin (n + 1)` is an explicitly ordered implementation carrier, not an
asserted equivalence with an original molecule's bond carrier. The latter
transport, the selected-chain/anchor-star measure in (8.6), the actual
Definition 8.12(3) output-edge assignments, remaining local distributions,
and Proposition 8.14 itself are outside this module. No equality of measures
is inferred from equality of supports. Dimension zero is included.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The literal one-branch vector residual is a unit-volume translation on
the original full phase-space Lebesgue volume. -/
theorem measurePreserving_definition814SerialResidual
    (parent : PhasePoint d) :
    MeasurePreserving (fun child : PhasePoint d => child - parent)
      volume volume := by
  have normalization : MeasurePreserving
      (Prod.map (fun x : Position d => x + -parent.1)
        (fun v : Velocity d => v + -parent.2))
      (volume : Measure (PhasePoint d)) volume :=
    (measurePreserving_add_right (volume : Measure (Position d)) (-parent.1)).prod
      (measurePreserving_add_right (volume : Measure (Velocity d)) (-parent.2))
  convert normalization using 1
  funext child
  change (child.1 - parent.1, child.2 - parent.2) =
    (child.1 + -parent.1, child.2 + -parent.2)
  simp only [sub_eq_add_neg]

/-- The actual translated zero-Dirac, before its evaluation is proved. -/
def definition814SerialResidualDirac (parent : PhasePoint d) :
    Measure (PhasePoint d) :=
  (Measure.dirac (0 : PhasePoint d)).comap
    (fun child : PhasePoint d => child - parent)

/-- The literal translated residual Dirac has exactly one unit of mass at
the unchanged parent phase, with no dimensional normalization factor. -/
theorem definition814SerialResidualDirac_eq_dirac
    (parent : PhasePoint d) :
    definition814SerialResidualDirac parent = Measure.dirac parent := by
  let translation : PhasePoint d ≃ᵐ PhasePoint d :=
    MeasurableEquiv.subRight parent
  change (Measure.dirac (0 : PhasePoint d)).comap translation =
    Measure.dirac parent
  rw [← translation.map_symm, Measure.map_dirac' translation.symm.measurable]
  congr 1
  change (0 : PhasePoint d) + parent = parent
  exact zero_add parent

/-- Exact evaluation of one literal residual Dirac on any nonnegative test.
No regular-contact or incoming-flux premise is involved. -/
theorem lintegral_definition814SerialResidualDirac
    (parent : PhasePoint d) (Q : PhasePoint d → ℝ≥0∞) :
    ∫⁻ child, Q child ∂definition814SerialResidualDirac parent = Q parent := by
  rw [definition814SerialResidualDirac_eq_dirac]
  exact lintegral_dirac parent Q

private theorem measurable_snoc_phase (n : ℕ) :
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

private theorem measurable_snoc_phase_fixed {n : ℕ}
    (phases : Fin n → PhasePoint d) :
    Measurable (fun child : PhasePoint d =>
      (Fin.snoc phases child : Fin (n + 1) → PhasePoint d)) :=
  (measurable_snoc_phase n).comp (measurable_const.prodMk measurable_id)

private theorem measurable_snoc_last_phase (n : ℕ) :
    Measurable (fun phases : Fin (n + 1) → PhasePoint d =>
      (Fin.snoc phases (phases (Fin.last n)) : Fin (n + 1 + 1) → PhasePoint d)) :=
  (measurable_snoc_phase (n + 1)).comp
    (measurable_id.prodMk (measurable_pi_apply (Fin.last n)))

/-- One genuine residual-Dirac integration appends a new phase coordinate
to the complete ordered prefix. Its parent is the prefix's last coordinate. -/
def definition814CopyChainStepMeasure {n : ℕ}
    (phases : Fin (n + 1) → PhasePoint d) :
    Measure (Fin (n + 1 + 1) → PhasePoint d) :=
  (definition814SerialResidualDirac (phases (Fin.last n))).map
    (fun child => Fin.snoc phases child)

/-- The independently defined one-step measure evaluates to the literal
prefix with a copy of its last phase appended. -/
theorem definition814CopyChainStepMeasure_eq_dirac {n : ℕ}
    (phases : Fin (n + 1) → PhasePoint d) :
    definition814CopyChainStepMeasure phases =
      Measure.dirac (Fin.snoc phases (phases (Fin.last n))) := by
  rw [definition814CopyChainStepMeasure,
    definition814SerialResidualDirac_eq_dirac,
    Measure.map_dirac' (measurable_snoc_phase_fixed phases)]

/-- The true step-fibre family is measurable, as required by the recursion's
measure bind. -/
theorem measurable_definition814CopyChainStepMeasure (n : ℕ) :
    Measurable (definition814CopyChainStepMeasure
      (d := d) (n := n)) := by
  change Measurable (fun phases : Fin (n + 1) → PhasePoint d =>
    definition814CopyChainStepMeasure phases)
  simp_rw [definition814CopyChainStepMeasure_eq_dirac]
  exact Measure.measurable_dirac.comp (measurable_snoc_last_phase n)

/-- Successive literal phase-difference Diracs, retaining all ordered
coordinates. `n` is the number of copy constraints, not the number of edges.
The recursion is defined through its residual-Dirac step measures, not by a
diagonal pushforward. -/
def definition814CopyChainFiber (d : ℕ) :
    (n : ℕ) → PhasePoint d → Measure (Fin (n + 1) → PhasePoint d)
  | 0, root => Measure.dirac (fun _ : Fin 1 => root)
  | n + 1, root => (definition814CopyChainFiber d n root).bind
      (definition814CopyChainStepMeasure (d := d) (n := n))

/-- Exact recursive integration formula: the new factor is the translated
zero-Dirac on the new coordinate minus the preceding coordinate. -/
theorem lintegral_definition814CopyChainFiber_succ
    (n : ℕ) (root : PhasePoint d)
    {Q : (Fin (n + 1 + 1) → PhasePoint d) → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ phases, Q phases ∂definition814CopyChainFiber d (n + 1) root =
      ∫⁻ previous, ∫⁻ child, Q (Fin.snoc previous child)
        ∂definition814SerialResidualDirac (previous (Fin.last n))
        ∂definition814CopyChainFiber d n root := by
  rw [definition814CopyChainFiber,
    Measure.lintegral_bind
      (measurable_definition814CopyChainStepMeasure n).aemeasurable
      hQ.aemeasurable]
  apply lintegral_congr
  intro previous
  exact lintegral_map hQ (measurable_snoc_phase_fixed previous)

/-- Every finite chain fibre has exactly the Dirac mass at the constant
vector with the given root, proved by the actual measure recursion. -/
theorem definition814CopyChainFiber_eq_dirac
    (n : ℕ) (root : PhasePoint d) :
    definition814CopyChainFiber d n root =
      Measure.dirac (fun _ : Fin (n + 1) => root) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [definition814CopyChainFiber, ih,
        Measure.dirac_bind (measurable_definition814CopyChainStepMeasure n),
        definition814CopyChainStepMeasure_eq_dirac]
      congr 1
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]

/-- Measurability of the complete, independently constructed finite chain
as a function of its retained free root. -/
theorem measurable_definition814CopyChainFiber (n : ℕ) :
    Measurable (definition814CopyChainFiber d n) := by
  change Measurable (fun root : PhasePoint d =>
    definition814CopyChainFiber d n root)
  simp_rw [definition814CopyChainFiber_eq_dirac]
  exact Measure.measurable_dirac.comp
    (measurable_pi_iff.mpr fun _ => measurable_id)

/-- Nonnegative integration of the complete fibre evaluates on the same
constant ordered vector, without a finiteness or regularity assumption. -/
theorem lintegral_definition814CopyChainFiber
    (n : ℕ) (root : PhasePoint d)
    (Q : (Fin (n + 1) → PhasePoint d) → ℝ≥0∞) :
    ∫⁻ phases, Q phases ∂definition814CopyChainFiber d n root =
      Q (fun _ => root) := by
  rw [definition814CopyChainFiber_eq_dirac]
  exact lintegral_dirac _ Q

/-- Binding a retained root measure to the independently constructed chain
gives its exact diagonal pushforward. This is a proved equality of measures,
not an equality of supports. -/
theorem bind_definition814CopyChainFiber_eq_diagonal
    (n : ℕ) (rootMeasure : Measure (PhasePoint d)) :
    rootMeasure.bind (definition814CopyChainFiber d n) =
      rootMeasure.map (fun root : PhasePoint d =>
        fun _ : Fin (n + 1) => root) := by
  change rootMeasure.bind (fun root : PhasePoint d =>
    definition814CopyChainFiber d n root) = _
  simp_rw [definition814CopyChainFiber_eq_dirac]
  exact Measure.bind_dirac_eq_map rootMeasure
    (measurable_pi_iff.mpr fun _ => measurable_id)

/-- The full ordered chain measure integrates one original free root phase
against its original phase-space Lebesgue volume, and then the literal chain
of residual-Dirac fibres. -/
def definition814CopyChainMeasure (d n : ℕ) :
    Measure (Fin (n + 1) → PhasePoint d) :=
  (volume : Measure (PhasePoint d)).bind (definition814CopyChainFiber d n)

/-- Exact normalized diagonal measure corresponding to the ordered chain.
This is the pushforward of phase-space volume, not an unnormalized intrinsic
measure on the diagonal subspace. -/
theorem definition814CopyChainMeasure_eq_diagonal (d n : ℕ) :
    definition814CopyChainMeasure d n =
      (volume : Measure (PhasePoint d)).map
        (fun root : PhasePoint d => fun _ : Fin (n + 1) => root) := by
  unfold definition814CopyChainMeasure
  exact bind_definition814CopyChainFiber_eq_diagonal
    (d := d) (n := n) (rootMeasure := (volume : Measure (PhasePoint d)))

/-- The normalized ordered-chain integral for every nonnegative measurable
test, including infinite integrals. -/
theorem lintegral_definition814CopyChainMeasure
    (n : ℕ) {Q : (Fin (n + 1) → PhasePoint d) → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ phases, Q phases ∂definition814CopyChainMeasure d n =
      ∫⁻ root : PhasePoint d, Q (fun _ => root) := by
  rw [definition814CopyChainMeasure_eq_diagonal]
  exact lintegral_map hQ (measurable_pi_iff.mpr fun _ => measurable_id)

end

end Boltzmann.Molecule
