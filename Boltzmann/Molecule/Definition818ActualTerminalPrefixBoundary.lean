module

public import Boltzmann.Molecule.Definition818ActualTerminalBoundaryMeasurability

/-!
# Actual terminal fixed parameters descend measurably to the earlier prefix

Formalization of the copied-parameter dependency in Definition 8.16
and Remark 8.17, locked arXiv:2408.07818v3, printed page 74.

The prefix contains exactly the actual terminal components of strictly
smaller existing rank. A zero-filled extension is used ONLY to construct
a measurable representative of the already proved causal boundary map.
The exact readback and arbitrary-extension theorem show that the boundary
does not depend on this auxiliary choice. No future physical state is
sampled, no fixed value is replaced, and no source or measure law is assumed.
This is prefix descent, not a global flattened integration theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalPrefixBoundary

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalBoundaryCausality ActualTerminalBoundaryMeasurability

noncomputable section

/-- The literal earlier-rank coordinate subtype, with each actual
terminal's own associated carrier, including atom-free components. -/
abbrev TerminalPrefixInputs {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) (terminal : TerminalComponent tree) :=
  (earlier : {part : TerminalComponent tree //
    terminalEquivFin tree part < terminalEquivFin tree terminal}) →
      Definition73RealAssociatedVariables d (terminalData tree earlier.val).incidence

/-- Restrict a complete actual terminal tuple without changing any
retained coordinate or selecting a different component enumeration. -/
def terminalPrefixRestrict {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) (terminal : TerminalComponent tree)
    (inputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence) :
    TerminalPrefixInputs tree d terminal :=
  fun earlier => inputs earlier.val

/-- Prefix restriction is measurable on the exact dependent carriers. -/
theorem measurable_terminalPrefixRestrict
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) (terminal : TerminalComponent tree) :
    Measurable (terminalPrefixRestrict tree d terminal) := by
  apply Measurable.of_eval
  intro earlier
  exact measurable_pi_apply earlier.val

/-- Auxiliary extension only: off-prefix zeros are proof coordinates,
not a physical sample, a boundary value, or an input to a new measure law. -/
def terminalPrefixExtend {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) (terminal : TerminalComponent tree)
    (earlierInputs : TerminalPrefixInputs tree d terminal) :
    (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence :=
  fun part => if before : terminalEquivFin tree part < terminalEquivFin tree terminal
    then earlierInputs ⟨part, before⟩ else 0

/-- The auxiliary extension retains every supplied earlier coordinate. -/
theorem terminalPrefixExtend_apply_before
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) (terminal : TerminalComponent tree)
    (earlierInputs : TerminalPrefixInputs tree d terminal) (earlier : TerminalComponent tree)
    (before : terminalEquivFin tree earlier < terminalEquivFin tree terminal) :
    terminalPrefixExtend tree d terminal earlierInputs earlier = earlierInputs ⟨earlier, before⟩ := by
  simp only [terminalPrefixExtend, dite_eq_left before]

/-- No actual prefix coordinate is lost by extending and restricting. -/
theorem terminalPrefixRestrict_extend
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) (terminal : TerminalComponent tree)
    (earlierInputs : TerminalPrefixInputs tree d terminal) :
    terminalPrefixRestrict tree d terminal (terminalPrefixExtend tree d terminal earlierInputs) =
      earlierInputs := by
  funext earlier
  exact terminalPrefixExtend_apply_before tree d terminal earlierInputs earlier.val earlier.property

/-- The proof extension is measurable, including an empty earlier prefix. -/
theorem measurable_terminalPrefixExtend
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) (terminal : TerminalComponent tree) :
    Measurable (terminalPrefixExtend tree d terminal) := by
  apply Measurable.of_eval
  intro part
  by_cases before : terminalEquivFin tree part < terminalEquivFin tree terminal
  · simpa only [terminalPrefixExtend, dite_eq_left before] using
      (measurable_pi_apply (⟨part, before⟩ : {earlier : TerminalComponent tree //
        terminalEquivFin tree earlier < terminalEquivFin tree terminal}) :
        Measurable (fun earlierInputs : TerminalPrefixInputs tree d terminal =>
          earlierInputs ⟨part, before⟩))
  · simpa only [terminalPrefixExtend, dite_eq_right before] using
      (measurable_const : Measurable (fun _ : TerminalPrefixInputs tree d terminal =>
        (0 : Definition73RealAssociatedVariables d (terminalData tree part).incidence)))

/-- The already constructed actual fixed tuple, now a function only of
the original supplied fixed tuple and the literal strictly earlier prefix. -/
def terminalPrefixFixedParameters
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) (terminal : TerminalComponent tree)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (earlierInputs : TerminalPrefixInputs tree d terminal) :
    Definition73FixedPhaseConfiguration d (terminalData tree terminal).incidence :=
  terminalFixedParameters tree d originalFixed
    (terminalPrefixExtend tree d terminal earlierInputs) terminal

/-- Joint measurable descent is proved, not imposed as a kernel premise. -/
theorem measurable_terminalPrefixFixedParameters
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) (terminal : TerminalComponent tree) :
    Measurable (fun input : Definition73FixedPhaseConfiguration d data.incidence ×
        TerminalPrefixInputs tree d terminal =>
      terminalPrefixFixedParameters tree d terminal input.1 input.2) :=
  (measurable_terminalFixedParameters_apply tree d terminal).comp
    (measurable_fst.prodMk
      ((measurable_terminalPrefixExtend tree d terminal).comp measurable_snd))

/-- At EVERY full actual input, the prefix reader gives precisely the
existing causal fixed tuple; there is no almost-everywhere qualification. -/
theorem terminalPrefixFixedParameters_restrict
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) (terminal : TerminalComponent tree)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence) :
    terminalPrefixFixedParameters tree d terminal originalFixed
        (terminalPrefixRestrict tree d terminal inputs) =
      terminalFixedParameters tree d originalFixed inputs terminal := by
  refine terminalFixedParameters_eq_of_prefix tree d originalFixed _ inputs terminal ?_
  intro earlier before
  exact terminalPrefixExtend_apply_before tree d terminal
    (terminalPrefixRestrict tree d terminal inputs) earlier before

/-- ANY full extension with the same actual earlier coordinates yields
the same fixed tuple. The auxiliary zero values have no effect on it. -/
theorem terminalPrefixFixedParameters_eq_of_extension
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) (terminal : TerminalComponent tree)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (earlierInputs : TerminalPrefixInputs tree d terminal)
    (extension : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    (agrees : terminalPrefixRestrict tree d terminal extension = earlierInputs) :
    terminalPrefixFixedParameters tree d terminal originalFixed earlierInputs =
      terminalFixedParameters tree d originalFixed extension terminal := by
  rw [← agrees]
  exact terminalPrefixFixedParameters_restrict tree d terminal originalFixed extension

end

end Boltzmann.Molecule.ActualTerminalPrefixBoundary
