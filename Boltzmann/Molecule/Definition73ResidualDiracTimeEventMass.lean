module

public import Boltzmann.Molecule.Definition73ResidualDiracTimeRestriction
public import Boltzmann.Molecule.Definition73RegularExtensionMeasurability

/-!
# Exact residual-Dirac mass of an all-atom time event

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67, especially the whole associated domain (7.5) and
the conditional integration in (7.10). The event defined here is literal
existence of a complete regular-contact state with the supplied actual
bottom phases and with its complete real atom-time tuple in a given set.
It is not defined by a kernel mass and does not contain a chosen schedule.

The actual independent residual-Dirac measure assigns the time event
exactly one or zero according to this existential condition, at every
bottom tuple. The proof uses the established pointwise raw-boundary
pushforward and its actual Dirac-or-zero classification. The inverse
history chart preserves every time coordinate. Measurability reuses the
proved measurable regular-extension set, not an unjustified projection
of a measurable subset and not an inference from an aggregate identity.

The source specialization is the entire real associated domain: strict
layer bounds and parent inequalities, without an extra total order. The
positive-lowest-layer requirement for its positive-time interpretation
remains the existing explicit source-carrier lemma. These measure laws
need no positive epsilon or dimension assumption, preserve all bottom
ends including empty ends and the empty atom case, and do not identify
regular extensions with physical trajectories or the molecule indicator.
No normalization, endpoint deletion or grazing-null assertion is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Literal same-bottom complete regular extensions whose original
all-atom real-time tuple lies in the supplied time event. -/
def definition73RegularTimeExtensionBottomSet
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (timeSet : Set (Definition73RealAtomTimes M)) :
    Set (Definition73BottomEndPhaseConfiguration d M) :=
  {bottom | ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
    definition73BottomEndPhaseRestriction state.1 = bottom ∧
      (∀ atom : M.Atom,
        state ∈ (presentations atom).definition73RegularContactStateSet epsilon) ∧
      state.2 ∈ timeSet}

namespace RawIncidence.Definition73AtomLinearization

/-- The actual existential bottom event is measurable for every measurable
set of literal all-atom times, using the proved raw regular-extension law. -/
theorem measurableSet_definition73RegularTimeExtensionBottomSet
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (timeSet : Set (Definition73RealAtomTimes M)) (htimeSet : MeasurableSet timeSet) :
    MeasurableSet (definition73RegularTimeExtensionBottomSet
      (d := d) presentations epsilon timeSet) :=
  schedule.measurableSet_definition73RegularExtensionBottomSet
    hpath presentations epsilon (Prod.snd ⁻¹' timeSet) (htimeSet.preimage measurable_snd)

/-- For every actual bottom tuple, the independent residual-Dirac time
event has exactly the indicator mass of the defined regular extension event. -/
theorem definition73FixedBottomResidualDiracMeasure_apply_time_eq_indicator
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (timeSet : Set (Definition73RealAtomTimes M)) (htimeSet : MeasurableSet timeSet)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom
        ((fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
          fun atom ↦ (outputs atom).2) ⁻¹' timeSet) =
      if bottom ∈ definition73RegularTimeExtensionBottomSet presentations epsilon timeSet
      then 1 else 0 := by
  have hstates : MeasurableSet
      ((Prod.snd : Definition73AllEdgeRealAssociatedVariables d M →
        Definition73RealAtomTimes M) ⁻¹' timeSet) := htimeSet.preimage measurable_snd
  have hdecode : Measurable
      (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (bottom, outputs)) :=
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable.comp
      (measurable_const.prodMk measurable_id)
  have hmass := congrArg
    (fun measure : Measure (Definition73AllEdgeRealAssociatedVariables d M) ↦
      measure (Prod.snd ⁻¹' timeSet))
    (schedule.definition73FixedBottomResidualDiracMeasure_map_state_eq_rawBottomBoundary
      hpath presentations epsilon bottom)
  rw [Measure.map_apply hdecode hstates] at hmass
  change definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom
      ((fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
        fun atom ↦ (outputs atom).2) ⁻¹' timeSet) =
    schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom
      (Prod.snd ⁻¹' timeSet) at hmass
  rw [hmass]
  by_cases hevent : bottom ∈
      definition73RegularTimeExtensionBottomSet presentations epsilon timeSet
  · rw [ite_eq_left hevent]
    obtain ⟨state, hbottom, hregular, htime⟩ := hevent
    rw [schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
      hpath presentations epsilon bottom state hbottom hregular]
    exact Measure.dirac_apply_of_mem htime
  · rw [ite_eq_right hevent]
    by_cases hextension : ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
        definition73BottomEndPhaseRestriction state.1 = bottom ∧
          ∀ atom : M.Atom,
            state ∈ (presentations atom).definition73RegularContactStateSet epsilon
    · obtain ⟨state, hbottom, hregular⟩ := hextension
      have hnot : state ∉ (Prod.snd ⁻¹' timeSet :
          Set (Definition73AllEdgeRealAssociatedVariables d M)) := by
        intro htime
        exact hevent ⟨state, hbottom, hregular, htime⟩
      rw [schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        hpath presentations epsilon bottom state hbottom hregular,
        Measure.dirac_apply' state hstates, Set.indicator_of_notMem hnot]
    · exact congrArg
        (fun measure : Measure (Definition73AllEdgeRealAssociatedVariables d M) ↦
          measure (Prod.snd ⁻¹' timeSet))
        (schedule.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
          hpath presentations epsilon bottom hextension)

/-- The same pointwise indicator identity for the whole original real D,
with its strict layer bounds and partial parent ordering retained literally. -/
theorem definition73FixedBottomResidualDiracMeasure_apply_realAssociated_eq_indicator
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom
        ((fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
          fun atom ↦ (outputs atom).2) ⁻¹' definition73RealAssociatedTimeDomain layers tau) =
      if bottom ∈ definition73RegularTimeExtensionBottomSet presentations epsilon
        (definition73RealAssociatedTimeDomain layers tau) then 1 else 0 :=
  schedule.definition73FixedBottomResidualDiracMeasure_apply_time_eq_indicator
    hpath presentations epsilon (definition73RealAssociatedTimeDomain layers tau)
    (measurableSet_definition73RealAssociatedTimeDomain layers tau) bottom

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
