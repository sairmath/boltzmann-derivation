module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateWord
public import Boltzmann.Molecule.ActualProjectedClockDomain
public import Boltzmann.Molecule.Section14TerminalWitnessReadback

/-!
# The projected clock test of a single-atom cut tree (node B5)

Locked arXiv:2408.07818v3, Proposition 9.8 ((9.84)--(9.85)) and Section 9.2
Part 3 ((9.66), the normal `{3}` clocks integrated last against the projected
time domain), Section 14.3 Point 5.

For a cut tree whose terminals have one atom each, the terminals are the
atoms (`originalAtomEquiv`). The clock test of `block_clock_fold_le` reads the
retained (normal `{3}`) terminal clocks and is the indicator of a measurable
set of retained clock vectors indexed by the original atoms (`clockMask`):

* it is measurable and reads only the retained clocks;
* its integral over the retained clocks is the volume of the set
  (`clockMask_volume`), e.g. the projected domain of Proposition 9.8;
* at the clocks read back from an original state it is the indicator at the
  original clock vector (`clockMask_original`).

The constructions are those of `Section14NormalNearProjectedClockWord`
(private there), made generic in the atom type and the set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical MeasureTheory
open Boltzmann.Molecule ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualCutTreeRegularContact
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

section Atoms

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
  (one : ∀ terminal, (terminalData tree terminal).incidence.atomCount = 1)

/-- The sole atom of a one-atom terminal. -/
def soleAtom (terminal : TerminalComponent tree) : (terminalData tree terminal).incidence.Atom :=
  (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
    (Fin.cast (one terminal).symm (0 : Fin 1))

theorem eq_soleAtom (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom) :
    atom = soleAtom tree one terminal := by
  let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
  apply schedule.indexOf_injective
  apply Fin.ext
  have first := (schedule.indexOf atom).isLt
  have second := (schedule.indexOf (soleAtom tree one terminal)).isLt
  have single := one terminal
  omega

/-- The terminals of a one-atom cut tree are its original atoms. -/
def originalAtomEquiv : TerminalComponent tree ≃ data.incidence.Atom := by
  letI : ∀ terminal : TerminalComponent tree, Unique (terminalData tree terminal).incidence.Atom :=
    fun terminal => { default := soleAtom tree one terminal, uniq := eq_soleAtom tree one terminal }
  exact (Equiv.sigmaUnique (TerminalComponent tree)
    (fun terminal => (terminalData tree terminal).incidence.Atom)).symm.trans (terminalAtomSigmaEquiv tree)

theorem originalAtomEquiv_apply (terminal : TerminalComponent tree) :
    originalAtomEquiv tree one terminal = terminalAtomSigmaEquiv tree ⟨terminal, soleAtom tree one terminal⟩ :=
  rfl

end Atoms

section Mask

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

/-- The clock test: the indicator of a set of retained clock vectors indexed by
the original atoms, read through an equivalence. -/
def clockMask (e : I ≃ A) (two : Finset I)
    (domain : Set (↥((Finset.univ : Finset A) \ two.image e) → ℝ)) (clocks : I → ℝ) : ℝ≥0∞ :=
  domain.indicator (fun _ => 1) (fun atom => clocks (e.symm atom.val))

theorem retained_member (e : I ≃ A) (two : Finset I) (atom : ↥((Finset.univ : Finset A) \ two.image e)) :
    e.symm atom.val ∈ ((Finset.univ : Finset I) \ two) := by
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro member
  exact (Finset.mem_sdiff.mp atom.property).2
    (Finset.mem_image.mpr ⟨e.symm atom.val, member, e.apply_symm_apply atom.val⟩)

omit [Fintype I] [DecidableEq I] in
theorem measurable_clockMask (e : I ≃ A) (two : Finset I)
    {domain : Set (↥((Finset.univ : Finset A) \ two.image e) → ℝ)} (measurableDomain : MeasurableSet domain) :
    Measurable (clockMask e two domain) := by
  apply (measurable_const.indicator measurableDomain).comp
  exact measurable_pi_iff.mpr fun atom => measurable_pi_apply _

theorem depends_clockMask (e : I ≃ A) (two : Finset I)
    (domain : Set (↥((Finset.univ : Finset A) \ two.image e) → ℝ)) :
    DependsOn (clockMask e two domain)
      (((Finset.univ : Finset I) \ two : Finset I) : Set I) := by
  intro first second same
  unfold clockMask
  congr 1
  funext atom
  exact same _ (retained_member e two atom)

/-- The retained terminals are the retained atoms. -/
def retainedEquiv (e : I ≃ A) (two : Finset I) :
    ↥((Finset.univ : Finset I) \ two) ≃ ↥((Finset.univ : Finset A) \ two.image e) :=
  e.subtypeEquiv (fun i => by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, e.injective.mem_finset_image])

/-- **The integral of the clock test over the retained clocks is the volume of
the set.** -/
theorem clockMask_volume (e : I ≃ A) (two : Finset I)
    {domain : Set (↥((Finset.univ : Finset A) \ two.image e) → ℝ)} (measurableDomain : MeasurableSet domain)
    (base : I → ℝ) :
    (∫⁻ times : ↥((Finset.univ : Finset I) \ two) → ℝ,
      clockMask e two domain (Function.updateFinset base ((Finset.univ : Finset I) \ two) times) ∂volume) =
        volume domain := by
  let three := (Finset.univ : Finset I) \ two
  let kept := (Finset.univ : Finset A) \ two.image e
  let chart := MeasurableEquiv.piCongrLeft (fun _ : ↥kept => ℝ) (retainedEquiv e two)
  have preserving := volume_measurePreserving_piCongrLeft (fun _ : ↥kept => ℝ) (retainedEquiv e two)
  calc
    _ = ∫⁻ times : ↥three → ℝ, domain.indicator (fun _ => (1 : ℝ≥0∞)) (chart times) ∂volume := by
      apply lintegral_congr
      intro times
      unfold clockMask
      congr 1
      funext atom
      change (Function.updateFinset base three times) (e.symm atom.val) = chart times atom
      rw [Function.updateFinset, dite_eq_left (retained_member e two atom)]
      obtain ⟨i, equality⟩ := (retainedEquiv e two).surjective atom
      subst atom
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      change times ⟨e.symm (e i.val), _⟩ = times i
      congr 1
      exact Subtype.ext (e.symm_apply_apply i.val)
    _ = ∫⁻ times : ↥kept → ℝ, domain.indicator (fun _ => (1 : ℝ≥0∞)) times ∂volume :=
      preserving.lintegral_comp (measurable_const.indicator measurableDomain)
    _ = _ := lintegral_indicator_one measurableDomain

/-- The marginal of the clock test over the retained clocks is the volume of
the set. -/
theorem lmarginal_clockMask (e : I ≃ A) (two : Finset I)
    {domain : Set (↥((Finset.univ : Finset A) \ two.image e) → ℝ)} (measurableDomain : MeasurableSet domain)
    (clocks : I → ℝ) :
    lmarginal (fun _ : I => (volume : Measure ℝ)) ((Finset.univ : Finset I) \ two)
      (clockMask e two domain) clocks = volume domain := by
  rw [lmarginal]
  have pi : Measure.pi (fun _ : ↥((Finset.univ : Finset I) \ two) => (volume : Measure ℝ)) =
      (volume : Measure (↥((Finset.univ : Finset I) \ two) → ℝ)) := rfl
  rw [pi]
  exact clockMask_volume e two measurableDomain clocks

end Mask

section Original

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
  (one : ∀ terminal, (terminalData tree terminal).incidence.atomCount = 1)

/-- **At the clocks read back from an original state the clock test is the
indicator at the original clock vector.** -/
theorem clockMask_original (two : Finset (TerminalComponent tree))
    (domain : Set (↥((Finset.univ : Finset data.incidence.Atom) \ two.image (originalAtomEquiv tree one)) → ℝ))
    (d : ℕ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    clockMask (originalAtomEquiv tree one) two domain
        (fun terminal => (Section14CausalNearEnvelope.originalRead tree d terminal state).2
          (soleAtom tree one terminal)) =
      domain.indicator (fun _ => (1 : ℝ≥0∞)) (fun atom => state.2 atom.val) := by
  unfold clockMask
  congr 1
  funext atom
  have readback := Section14TerminalWitnessReadback.terminal_clock tree d
    (definition73RestrictFixedPhase d data.incidence state.1)
    (definition73RestrictStarPhase d data.incidence state.1, state.2)
    ((originalAtomEquiv tree one).symm atom.val)
    (soleAtom tree one ((originalAtomEquiv tree one).symm atom.val))
  change _ = state.2 (terminalAtomSigmaEquiv tree
    ⟨(originalAtomEquiv tree one).symm atom.val,
      soleAtom tree one ((originalAtomEquiv tree one).symm atom.val)⟩) at readback
  rw [← originalAtomEquiv_apply, (originalAtomEquiv tree one).apply_symm_apply] at readback
  exact readback

end Original

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
