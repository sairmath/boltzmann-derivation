module

public import Boltzmann.Molecule.ActualProjectedClockDomain
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The actual one-retained-atom projected clock as a real domain

For omitted = univ.erase atom, the retained finite-Pi carrier has exactly
the original atom. Its evaluation is a measurable equivalence preserving
Lebesgue volume with scalar one. Pulling the existing projectedDomain back
through its inverse gives the precise real time domain: a full original
clock must exist, with every original layer and parent inequality, and
its selected coordinate equals the displayed time.

This is the actual clock domain for the singleton O angular consumer.
No omitted clocks are fixed, no independent layer interval replaces the
projection, and no source, positivity-of-mass or integrability premise is
introduced. Original layers and the positive real width tau are unchanged.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingletonProjectedClock

open Classical MeasureTheory Set
open ActualProjectedClockDomain

noncomputable section

private abbrev retainedAtomUnique (M : RawIncidence) (atom : M.Atom) :
    Unique ↥((Finset.univ : Finset M.Atom) \ Finset.univ.erase atom) where
  default := ⟨atom, by simp⟩
  uniq retained := by
    apply Subtype.ext
    have singleton : (Finset.univ : Finset M.Atom) \ Finset.univ.erase atom = {atom} :=
      Finset.sdiff_erase_self (Finset.mem_univ atom)
    have member : retained.val ∈ ({atom} : Finset M.Atom) :=
      singleton ▸ retained.property
    exact Finset.mem_singleton.mp member

/-- Evaluation at the actual retained original atom; the inverse is the
single retained coordinate with the given real value. -/
def retainedClockEquiv (M : RawIncidence) (atom : M.Atom) :
    (↥((Finset.univ : Finset M.Atom) \ Finset.univ.erase atom) → ℝ) ≃ᵐ ℝ where
  toFun times := times (retainedAtomUnique M atom).default
  invFun time := fun _ => time
  left_inv times := by
    funext retained
    exact congrArg times ((retainedAtomUnique M atom).uniq retained).symm
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply _
  measurable_invFun := by
    apply measurable_pi_lambda
    intro _retained
    exact measurable_id

/-- The scalar clock is literally the selected original coordinate. -/
theorem retainedClockEquiv_apply (M : RawIncidence) (atom : M.Atom)
    (times : ↥((Finset.univ : Finset M.Atom) \ Finset.univ.erase atom) → ℝ) :
    retainedClockEquiv M atom times = times ⟨atom, by simp⟩ := rfl

/-- The actual singleton Pi clock and the real clock have the same volume,
without a scaling factor or a supplied measure correspondence. -/
theorem measurePreserving_retainedClockEquiv (M : RawIncidence) (atom : M.Atom) :
    MeasurePreserving (retainedClockEquiv M atom) volume volume := by
  letI : Fintype ↥((Finset.univ : Finset M.Atom) \ Finset.univ.erase atom) := inferInstance
  letI : Unique ↥((Finset.univ : Finset M.Atom) \ Finset.univ.erase atom) :=
    retainedAtomUnique M atom
  exact volume_preserving_piUnique
    (fun _ : ↥((Finset.univ : Finset M.Atom) \ Finset.univ.erase atom) => ℝ)

/-- The original projected domain, expressed on the actual selected real
time. Its omitted coordinates remain existential rather than fixed. -/
def singletonProjectedDomain {M : RawIncidence}
    (layers : LayerData M) (tau : PositiveLayerWidth) (atom : M.Atom) : Set ℝ :=
  (retainedClockEquiv M atom).symm ⁻¹'
    projectedDomain layers tau (Finset.univ.erase atom)

/-- Exact membership uses a full original (7.5) clock with all its original
strict layer windows and parent inequalities, not a one-layer box. -/
theorem mem_singletonProjectedDomain_iff {M : RawIncidence}
    (layers : LayerData M) (tau : PositiveLayerWidth) (atom : M.Atom) (time : ℝ) :
    time ∈ singletonProjectedDomain layers tau atom ↔
      ∃ times : Definition73RealAtomTimes M,
        times ∈ definition73RealAssociatedTimeDomain layers tau ∧ times atom = time := by
  change (fun _ : ↥((Finset.univ : Finset M.Atom) \ Finset.univ.erase atom) => time) ∈
    projectedDomain layers tau (Finset.univ.erase atom) ↔ _
  rw [mem_projectedDomain_iff]
  constructor
  · rintro ⟨times, windows, parents, restriction⟩
    exact ⟨times, ⟨windows, parents⟩, restriction (retainedAtomUnique M atom).default⟩
  · rintro ⟨times, original, selected⟩
    refine ⟨times, original.1, original.2, ?_⟩
    intro retained
    have same : retained.val = atom :=
      congrArg Subtype.val ((retainedAtomUnique M atom).uniq retained)
    change times retained.val = time
    rw [same]
    exact selected

/-- Measurability follows from the already proved actual projected domain,
not a general assertion about measurable images. -/
theorem measurableSet_singletonProjectedDomain {M : RawIncidence}
    (layers : LayerData M) (tau : PositiveLayerWidth) (atom : M.Atom) :
    MeasurableSet (singletonProjectedDomain layers tau atom) :=
  (measurableSet_projectedDomain layers tau (Finset.univ.erase atom)).preimage
    (retainedClockEquiv M atom).symm.measurable

/-- The exact projected-clock volume consumed by P9.8 is unchanged when
the singleton angular consumer integrates its original signed time. -/
theorem volume_singletonProjectedDomain {M : RawIncidence}
    (layers : LayerData M) (tau : PositiveLayerWidth) (atom : M.Atom) :
    volume (singletonProjectedDomain layers tau atom) =
      volume (projectedDomain layers tau (Finset.univ.erase atom)) :=
  (measurePreserving_retainedClockEquiv M atom).symm.measure_preimage
    (measurableSet_projectedDomain layers tau (Finset.univ.erase atom)).nullMeasurableSet

end

end Boltzmann.Molecule.ActualSingletonProjectedClock
