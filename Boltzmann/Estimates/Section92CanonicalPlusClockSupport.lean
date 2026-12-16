module

public import Boltzmann.Estimates.Section92CanonicalNormalCOriginalObservable
public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Molecule.Definition73Equation78PlusInput

/-!
# Original PLUS clock support before the canonical C estimate

The full PLUS time indicator supplies support; support is not a new
assumption on Q. The literal corrected gain stays outside that same input
once. The qualified leaf uses its actual originalCell, on the original
real variables, with both links contexts unchanged.

At a C cut of this same original source, recovery reads the signed child
clock at its original site. Thus its complete original input, and its
qualified leaf restriction, retain the strict ORIGINAL layer window at
every current free value and every child state. No source-AE assertion is
restricted to a fixed fiber, and no unrelated native kernel is chosen.
These support producers do not provide the weighted amplitude, the later
word's mark/refinement dispatch, or the whole integral rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92CanonicalPlusClockSupport

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open MoleculeData.GeneralCutComponents GeneralCutRawStateRecovery
open scoped ENNReal

noncomputable section

/-- Nonzero complete corrected PLUS input supplies its original strict
physical clock domain, including every original atom. -/
theorem original_plus_gain_nn_time_domain
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (full : data.IsFull) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (epsilon : ℝ) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (gain : InitialGainSet data)
    (state : Definition73RealAssociatedVariables d data.incidence)
    (nonzero : ENNReal.ofReal (gain.factor d epsilon) * ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullProofPlusMagnitudeInput full lowest labels tau fA initialLinks)
        state) ≠ 0) :
    state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
  by_contra outside
  apply nonzero
  rw [definition73RealTimeZeroExtension_equation78Plus_eq_bottomWeight,
    ite_eq_right outside, ENNReal.ofReal_zero, mul_zero]

/-- Both qualified families and every actual leaf retain the SAME original
time-domain indicator. Neither leaf eligibility nor support is assumed. -/
theorem qualified_leaf_nn_time_domain
    {original : InitialGainMolecule} {family : Proposition97Qualified.Family}
    {d : ℕ} {epsilon : ℝ}
    (input : Proposition97Qualified.QualifiedSourceInput original family d epsilon)
    (word : Proposition97Qualified.Word original d)
    (leaf : Proposition97Qualified.Leaf word)
    (state : Definition73RealAssociatedVariables d original.molecule.data.incidence)
    (nonzero : (Proposition97Qualified.originalCell input word leaf).indicator
      (fun value => ENNReal.ofReal (input.originalPlusQ value)) state ≠ 0) :
    state.2 ∈ definition73RealAssociatedTimeDomain original.molecule.data.layers
      input.tau := by
  by_contra outside
  have zero : input.originalPlusQ state = 0 := by
    unfold Proposition97Qualified.QualifiedSourceInput.originalPlusQ
    rw [ite_eq_right outside, mul_zero]
  apply nonzero
  by_cases inside : state ∈ Proposition97Qualified.originalCell input word leaf
  · rw [Set.indicator_of_mem inside, zero, ENNReal.ofReal_zero]
  · exact Set.indicator_of_notMem inside _

/-- The canonical C child's signed atom clock lies in the original site's
strict physical layer window wherever the original complete PLUS Q lives. -/
theorem canonical_original_plus_gain_clock_window
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (epsilon : ℝ) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (gain : InitialGainSet data)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf (Finset.univ.erase site) true).incidence)
    (child : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf (Finset.univ.erase site) false).incidence)
    (atom : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Atom)
    (nonzero : ENNReal.ofReal (gain.factor d epsilon) * ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullProofPlusMagnitudeInput full lowest labels tau fA initialLinks)
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm
          (recoverOriginalCutPair data wf (Finset.univ.erase site) d (state, child)))) ≠ 0) :
    child.2 atom ∈ Set.Ioo
      ((((data.layers.atomLayer site).1 : ℝ) - 1) * (tau.1 : ℝ))
      (((data.layers.atomLayer site).1 : ℝ) * (tau.1 : ℝ)) := by
  have domain := original_plus_gain_nn_time_domain data wf full lowest labels tau
    epsilon fA initialLinks gain _ nonzero
  have window := domain.1 site
  change _ < (recoverOriginalCutPair data wf (Finset.univ.erase site) d
    (state, child)).2 site ∧
    (recoverOriginalCutPair data wf (Finset.univ.erase site) d
      (state, child)).2 site < _ at window
  rw [Section92CanonicalNormalCOriginalObservable.recovered_original_site_time
    data wf site d state child atom] at window
  exact window

/-- The real qualified leaf indicator supplies the same C child's strict
ORIGINAL clock window for both regular and error links contexts. -/
theorem canonical_qualified_leaf_clock_window
    {original : InitialGainMolecule} {family : Proposition97Qualified.Family}
    {d : ℕ} {epsilon : ℝ}
    (input : Proposition97Qualified.QualifiedSourceInput original family d epsilon)
    (word : Proposition97Qualified.Word original d)
    (leaf : Proposition97Qualified.Leaf word)
    (site : original.molecule.data.incidence.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData original.molecule.data original.molecule.wellFormed
        (Finset.univ.erase site) true).incidence)
    (child : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData original.molecule.data original.molecule.wellFormed
        (Finset.univ.erase site) false).incidence)
    (atom : (generalCutOutputData original.molecule.data original.molecule.wellFormed
      (Finset.univ.erase site) false).incidence.Atom)
    (nonzero : (Proposition97Qualified.originalCell input word leaf).indicator
      (fun value => ENNReal.ofReal (input.originalPlusQ value))
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm
          (recoverOriginalCutPair original.molecule.data original.molecule.wellFormed
            (Finset.univ.erase site) d (state, child))) ≠ 0) :
    child.2 atom ∈ Set.Ioo
      ((((original.molecule.data.layers.atomLayer site).1 : ℝ) - 1) * (input.tau.1 : ℝ))
      (((original.molecule.data.layers.atomLayer site).1 : ℝ) * (input.tau.1 : ℝ)) := by
  have domain := qualified_leaf_nn_time_domain input word leaf _ nonzero
  have window := domain.1 site
  change _ < (recoverOriginalCutPair original.molecule.data original.molecule.wellFormed
    (Finset.univ.erase site) d (state, child)).2 site ∧
    (recoverOriginalCutPair original.molecule.data original.molecule.wellFormed
      (Finset.univ.erase site) d (state, child)).2 site < _ at window
  rw [Section92CanonicalNormalCOriginalObservable.recovered_original_site_time
    original.molecule.data original.molecule.wellFormed site d state child atom] at window
  exact window

end

end Boltzmann.Estimates.Section92CanonicalPlusClockSupport
