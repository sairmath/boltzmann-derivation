module

public import Boltzmann.Molecule.Definition818ActualTerminalPrefixBoundary
public import Boltzmann.Molecule.Definition818ActualTerminalLocalLaws

/-!
# Actual terminal laws on their causal prefix

The local operators of Definition 8.16 / (8.7) read their fixed parameters
from precisely the strictly earlier actual terminal coordinates. This
construction uses the proved measurable prefix reader and each terminal's
own normalized profile law. No caller-supplied alignment or measurability
premise is introduced. The external original fixed tuple is preserved.

The full-configuration version only restricts to that exact prefix; its
fiber is proved equal to the existing actual terminal law at the original
causal boundary. It does not sample future coordinates, assert terminal
independence, normalize total mass, or identify profiles with singular Delta.
Ordinary-profile construction; this alone is not global ordered execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalPrefixKernel

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalBoundaryCausality ActualTerminalPrefixBoundary
open ActualTerminalLocalLaws FixedProfileFluxKernel
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wellFormed : data.WellFormed}
  (tree : CutTree data wellFormed) (d : ℕ)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (epsilon : ℝ)
  (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
  (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
  (terminal : TerminalComponent tree)

/-- The actual local law, supplied only with the original fixed tuple and
the literal strictly earlier component inputs. -/
def terminalPrefixKernel :
    Kernel (Definition73FixedPhaseConfiguration d data.incidence ×
      TerminalPrefixInputs tree d terminal)
      (Definition73RealAssociatedVariables d (terminalData tree terminal).incidence) :=
  (terminalLocalKernel tree d presentations epsilon profiles finiteProfiles terminal).comap
    (fun input => terminalPrefixFixedParameters tree d terminal input.1 input.2)
    (measurable_terminalPrefixFixedParameters tree d terminal)

/-- S-finiteness is inherited from the proved actual local law, not a new
assumption on a dependent chain or its prefix. -/
theorem isSFiniteKernel_terminalPrefixKernel :
    IsSFiniteKernel (terminalPrefixKernel tree d presentations epsilon profiles
      finiteProfiles terminal) := by
  letI := isSFiniteKernel_terminalLocalKernel tree d presentations epsilon profiles
    finiteProfiles terminal
  unfold terminalPrefixKernel
  infer_instance

/-- The exact fiber keeps the same complete terminal fixed tuple. -/
theorem terminalPrefixKernel_apply
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (earlierInputs : TerminalPrefixInputs tree d terminal) :
    terminalPrefixKernel tree d presentations epsilon profiles finiteProfiles terminal
        (originalFixed, earlierInputs) =
      terminalLocalKernel tree d presentations epsilon profiles finiteProfiles terminal
        (terminalPrefixFixedParameters tree d terminal originalFixed earlierInputs) := rfl

/-- The same prefix law viewed on the entire execution accumulator.
Restriction, not integration or marginalization, discards future inputs. -/
def terminalConfigurationKernel :
    Kernel (Definition73FixedPhaseConfiguration d data.incidence ×
      ((part : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree part).incidence))
      (Definition73RealAssociatedVariables d (terminalData tree terminal).incidence) :=
  (terminalPrefixKernel tree d presentations epsilon profiles finiteProfiles terminal).comap
    (fun input => (input.1, terminalPrefixRestrict tree d terminal input.2))
    (measurable_fst.prodMk
      ((measurable_terminalPrefixRestrict tree d terminal).comp measurable_snd))

/-- No total-mass-one hypothesis is used for the configuration law. -/
theorem isSFiniteKernel_terminalConfigurationKernel :
    IsSFiniteKernel (terminalConfigurationKernel tree d presentations epsilon profiles
      finiteProfiles terminal) := by
  letI := isSFiniteKernel_terminalPrefixKernel tree d presentations epsilon profiles
    finiteProfiles terminal
  unfold terminalConfigurationKernel
  infer_instance

/-- At EVERY complete configuration the law is the independently
normalized terminal law at precisely the original causal fixed tuple. -/
theorem terminalConfigurationKernel_apply
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence) :
    terminalConfigurationKernel tree d presentations epsilon profiles finiteProfiles terminal
        (originalFixed, inputs) =
      terminalLocalKernel tree d presentations epsilon profiles finiteProfiles terminal
        (terminalFixedParameters tree d originalFixed inputs terminal) := by
  change terminalLocalKernel tree d presentations epsilon profiles finiteProfiles terminal
      (terminalPrefixFixedParameters tree d terminal originalFixed
        (terminalPrefixRestrict tree d terminal inputs)) = _
  rw [terminalPrefixFixedParameters_restrict]

/-- Equality of the actual earlier prefix gives equality of measures,
with no almost-everywhere restriction and no ambient-to-singular transfer. -/
theorem terminalConfigurationKernel_eq_of_prefix
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (left right : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    (agrees : ∀ earlier, terminalEquivFin tree earlier < terminalEquivFin tree terminal →
      left earlier = right earlier) :
    terminalConfigurationKernel tree d presentations epsilon profiles finiteProfiles terminal
        (originalFixed, left) =
      terminalConfigurationKernel tree d presentations epsilon profiles finiteProfiles terminal
        (originalFixed, right) := by
  rw [terminalConfigurationKernel_apply, terminalConfigurationKernel_apply,
    terminalFixedParameters_eq_of_prefix tree d originalFixed left right terminal agrees]

/-- The whole local test has the genuine normalized ordinary density
formula at the causal prefix, without assuming a new source law. -/
theorem lintegral_terminalPrefixKernel
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (earlierInputs : TerminalPrefixInputs tree d terminal)
    (Q : Definition73RealAssociatedVariables d (terminalData tree terminal).incidence → ℝ≥0∞)
    (measurableQ : Measurable Q) :
    (∫⁻ input, Q input ∂terminalPrefixKernel tree d presentations epsilon profiles
      finiteProfiles terminal (originalFixed, earlierInputs)) =
      ENNReal.ofReal
          (definition73AssociatedEpsilonFactor d (terminalData tree terminal).incidence epsilon) *
        ∫⁻ input, Q input *
          fixedProfileFluxDensity (terminalPresentations tree presentations terminal) epsilon
            (terminalProfiles tree d profiles terminal)
            (terminalPrefixFixedParameters tree d terminal originalFixed earlierInputs) input
          ∂definition73RealAssociatedLebesgueVolume d (terminalData tree terminal).incidence := by
  rw [terminalPrefixKernel_apply]
  exact lintegral_terminalLocalKernel tree d presentations epsilon profiles measurableProfiles
    finiteProfiles terminal _ Q measurableQ

/-- The resulting continuation is jointly measurable in the original
fixed tuple and execution accumulator, with the whole joint test retained. -/
theorem measurable_lintegral_terminalConfigurationKernel
    (Q : (Definition73FixedPhaseConfiguration d data.incidence ×
      ((part : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree part).incidence)) ×
      Definition73RealAssociatedVariables d (terminalData tree terminal).incidence → ℝ≥0∞)
    (measurableQ : Measurable Q) :
    Measurable (fun state => ∫⁻ input, Q (state, input)
      ∂terminalConfigurationKernel tree d presentations epsilon profiles
        finiteProfiles terminal state) := by
  letI := isSFiniteKernel_terminalConfigurationKernel tree d presentations epsilon profiles
    finiteProfiles terminal
  exact measurableQ.lintegral_kernel_prod_right'

end

end Boltzmann.Molecule.ActualTerminalPrefixKernel
