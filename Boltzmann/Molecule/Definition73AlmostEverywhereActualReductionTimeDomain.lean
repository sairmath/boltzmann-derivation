module

public import Boltzmann.Molecule.Definition73AlmostEverywhereActualReductionRegularity
public import Boltzmann.Molecule.Definition73BottomWholeDomainTimeInjectivity
public import Boltzmann.Molecule.Definition73RegularLayerEndpointAvoidance
public import Boltzmann.Molecule.AssociatedReductionClockOrigin

/-!
# Actual general reductions have strict whole-domain, distinct event times almost everywhere

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8,
Definition 7.3, equation (7.5), Remark 7.4(3), Proposition 7.5 and
Remark 7.6, printed pages 27--28 and 64--67. An actual associated
reduction has the original CLOSED absolute layer bands and the original
strict child-before-parent inequalities, for both C- and O-atoms.

At almost every original bottom, every actual reduction is already proved
regular. The genuine ordinary-bottom endpoint-avoidance theorem therefore
turns these closed bands into the WHOLE original strict real domain D.
The proved bottomwise whole-domain regular-state theorem then gives
injectivity of the entire original atom-time tuple. No chronological
sector, endpoint-avoidance or time-injectivity hypothesis is supplied.

The positive layer width is FIXED BEFORE the AE quantifier: its layer
endpoints determine the exceptional set. All particle counts, trajectories
and actual reductions at this fixed width are quantified AFTER the same
AE statement. All original bottom ends, including empty ends, remain in
ordinary volume; its two existing finite enumerations are explicitly
identified without changing the measure.

No C-only, fullness, chosen physical particle labels or extra positive
lowest-layer hypothesis is added. Every actual reduction retains all its
own physical source conditions. This neither constructs a reduction nor
identifies the molecule-prescribed flow or its input parameter, proves a
physical mass identity, changes the printed input sign, or concludes
Proposition 7.5. No ambient time-null set is pulled through a Dirac fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {data : MoleculeData} {d : ℕ}

/-- For a FIXED positive width, almost every original bottom simultaneously
forces whole strict real-domain membership and injective original times for
EVERY actual general C/O associated reduction with that literal bottom. -/
theorem ae_definition73BottomEndPhase_actualReduction_mem_realAssociatedTimeDomain_and_injective
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d data.incidence ∂volume,
      ∀ (N : ℕ) (gamma : RawTrajectory d N)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        definition73BottomEndPhaseRestriction r.absoluteClockEdgePhase = bottom →
          r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
            Function.Injective r.absoluteClockAtomTimes := by
  have bottomVolume :
      (letI : Fintype data.incidence.BottomEnd := Fintype.ofFinite data.incidence.BottomEnd
       (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence))) =
        (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) := by
    have same : Fintype.ofFinite data.incidence.BottomEnd =
        Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
    exact congrArg (fun enumeration : Fintype data.incidence.BottomEnd ↦
      (show Measure (Definition73BottomEndPhaseConfiguration d data.incidence) from
      @volume (Definition73BottomEndPhaseConfiguration d data.incidence)
        (@MeasureSpace.pi data.incidence.BottomEnd enumeration (fun _ ↦ PhasePoint d)
          (fun _ ↦ inferInstance)))) same
  have endpoints := schedule.ae_regularContact_realAssociatedTimeDomain_iff_closedLayers
    (d := d) hpath presentations epsilon data.layers tau
  rw [bottomVolume] at endpoints
  filter_upwards
    [schedule.ae_definition73BottomEndPhase_actualReduction_regularContact
      hpath presentations hd he,
     endpoints,
     schedule.ae_definition73BottomEndPhase_regular_wholeDomain_time_injective
      hpath presentations hd he data.layers tau] with bottom actualRegular strictLayers noTies
  intro N gamma r boundary
  have regular := actualRegular N gamma tau.1 r boundary
  have inDomain :
      r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain data.layers tau := by
    apply (strictLayers (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)
      boundary regular).mpr
    refine ⟨?_, ?_⟩
    · intro atom
      have band := r.absoluteClockAtomTimes_mem_closed_layerBand atom
      change (((data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) ≤
          r.absoluteClockAtomTimes atom ∧
        r.absoluteClockAtomTimes atom ≤ ((data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)
        at band
      exact band
    · intro parent child relation
      exact r.absoluteClockAtomTimes_lt_of_parent relation
  exact ⟨inDomain, noTies (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)
    boundary regular inDomain⟩

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
