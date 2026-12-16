module

public import Boltzmann.Molecule.Definition814TerminalNativeCutMeasure

/-!
# Actual regular-source joint law after a terminal all-C cut

The genuine scheduled regular joint source is mapped to its literal fixed
top tuple and BOTH complete actual cut outputs. Its law is native fixed-top
volume composed with the independently constructed output kernel, not a
source-image definition. The SAME arbitrary joint test is retained.

Positive dimension and radius enter only through the established original
regular-source backward assembly. Original fixed ends are explicitly top
ends; the actual selection is one terminal atom and all original atoms are
C. No fullness, finite-mass, support or cut-measure premise is introduced.
This does not identify unrestricted Delta or general Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Boltzmann.Molecule.TerminalRegularJointCut

open Classical MeasureTheory ProbabilityTheory
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutOutputKernelComposition
open TerminalCutSchedule TerminalCutTopCoordinates
open RetainedFixedTopDisintegration TerminalNativeCutKernel TerminalNativeCutMeasure
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {d : ℕ}
variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)

local notation "M" => data.incidence
local notation "chosen" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed chosen true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed chosen false)
local notation "SF" => Definition73AllEdgeRealAssociatedVariables d (Free)
local notation "SR" => Definition73AllEdgeRealAssociatedVariables d (Fixed)
local notation "J" => generalCutJointOutputState (d := d) data wellFormed chosen
local notation "R" => generalCutOriginalState (d := d)
  wellFormed.linePathWellFormed wellFormed.parentAcyclic chosen

include allC

/-- The complete fixed-label/output joint observable, evaluated on the
actual original regular source, has the independent native cut formula. -/
theorem lintegral_regularJoint_terminalNativeCut
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {Q : FixedTopPhase d M × (SF × SR) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q (fixedTopReader state, J (R state))
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ fixed, ∫⁻ outputs, Q (fixed, outputs)
        ∂terminalNativeCutKernel data wellFormed schedule last hlast fixedAreTop
          presentations epsilon fixed
        ∂(volume : Measure (FixedTopPhase d M)) := by
  have hreader : Measurable (J ∘ R) :=
    (measurable_generalCutJointOutputState data wellFormed chosen).comp
      (measurable_generalCutOriginalState wellFormed.linePathWellFormed
        wellFormed.parentAcyclic chosen d)
  have htest : Measurable (fun pair : FixedTopPhase d M ×
      Definition73AllEdgeRealAssociatedVariables d M => Q (pair.1, J (R pair.2))) :=
    hQ.comp (measurable_fst.prodMk (hreader.comp measurable_snd))
  refine (lintegral_joint_retainedFixedTop_test schedule wellFormed.linePathWellFormed
    presentations hd hepsilon htest).trans ?_
  apply lintegral_congr
  intro fixed
  have hfixed : Measurable (fun outputs : SF × SR => Q (fixed, outputs)) :=
    hQ.comp (measurable_prodMk_left (x := fixed))
  exact (lintegral_map hfixed hreader).symm.trans
    (lintegral_retainedFixedTop_terminalNativeCut data wellFormed schedule last hlast
      fixedAreTop presentations allC epsilon fixed hfixed)

/-- Original-source pushforward to the exact retained fixed-top and actual
cut-output carrier. The right side was constructed independently. -/
theorem regularJoint_map_terminalNativeCut_eq_compProd
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).map
      (fun state => (fixedTopReader state, J (R state))) =
      (volume : Measure (FixedTopPhase d M)) ⊗ₘ
        terminalNativeCutKernel data wellFormed schedule last hlast fixedAreTop
          presentations epsilon := by
  letI := isSFiniteKernel_terminalNativeCutKernel (d := d)
    data wellFormed schedule last hlast fixedAreTop presentations epsilon
  have hreader : Measurable (J ∘ R) :=
    (measurable_generalCutJointOutputState data wellFormed chosen).comp
      (measurable_generalCutOriginalState wellFormed.linePathWellFormed
        wellFormed.parentAcyclic chosen d)
  have hjoint : Measurable (fun state => (fixedTopReader state, J (R state))) :=
    measurable_fixedTopReader.prodMk hreader
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_map hQ hjoint, Measure.lintegral_compProd hQ]
  exact lintegral_regularJoint_terminalNativeCut data wellFormed schedule last hlast
    allC fixedAreTop presentations hd hepsilon hQ

end

end Boltzmann.Molecule.TerminalRegularJointCut
