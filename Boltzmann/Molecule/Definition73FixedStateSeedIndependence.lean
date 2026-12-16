module

public import Boltzmann.Molecule.Definition73ScheduledSeedIndependence
public import Boltzmann.Molecule.Definition73ScheduledFixedRawBridge
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.Measure.Map

/-!
# Definition 7.3: seed independence on the actual fixed-state carrier

Locked source: arXiv:2408.07818v3, Definition 7.3, Remark 7.4 and the
full-molecule construction in Proposition 7.5, printed pages 64--67.

The fixed-state forgetful map is exactly the measurable subtype inclusion
on phases times the identity on all atom times. Its pushforward on measures
is therefore injective. The existing fixed-to-raw scheduled-kernel bridge
and actual raw seed-independence theorem consequently identify the complete
final-state measures on the original fixed-state carrier itself.

The general theorem retains the existing condition that both actual top
edges of every atom are integrated. Fullness supplies this condition for
the full-molecule application. Neither theorem discards a compatible-output
restriction without this bridge. The supplied fixed phase block `zFixed`
and all bottom-end phases, including empty ends, remain explicit. There is
no Markov, finite-mass, chronology, schedule-independence, global associated
measure, or complete Definition 7.3/Proposition 7.5 conclusion here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory

noncomputable section

/-- Forgetting the fixed-agreement proof changes no actual phase or time
coordinate and is a measurable embedding, not merely a measurable map. -/
theorem measurableEmbedding_definition73ForgetFixedPhaseTimeState
    {d : ℕ} {M : RawIncidence}
    {zFixed : Definition73FixedPhaseConfiguration d M} :
    MeasurableEmbedding
      (definition73ForgetFixedPhaseTimeState
        (d := d) (M := M) (zFixed := zFixed)) := by
  have hfixed : MeasurableSet
      {phases : Definition73AllEdgePhaseConfiguration d M |
        Definition73AgreesWithFixed d M zFixed phases} := by
    simp only [Definition73AgreesWithFixed, Set.ofPred_forall]
    exact MeasurableSet.iInter fun edge ↦
      measurableSet_eq_fun (measurable_pi_apply edge.1) measurable_const
  change MeasurableEmbedding
    (Prod.map
      (Subtype.val : Definition73FixedPhaseFiber d M zFixed →
        Definition73AllEdgePhaseConfiguration d M)
      (id : Definition73RealAtomTimes M → Definition73RealAtomTimes M))
  exact (MeasurableEmbedding.subtype_coe hfixed).prodMap MeasurableEmbedding.id

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

/-- Under the existing actual integrated-top condition, the complete
scheduled fixed-state measure depends only on its initial bottom phases.
The conclusion is equality on the original fixed-state carrier with the
same supplied `zFixed`, not equality only after forgetting coordinates. -/
theorem definition73ScheduledFixedStateKernel_apply_eq_of_bottomEndAgreement_of_topEdgesIntegrated
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hintegrated : ∀ atom, (presentations atom).Definition73TopEdgesIntegrated)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    {first second : Definition73FixedPhaseTimeState d M zFixed}
    (hbottom : ∀ bottom : M.BottomEnd,
      first.1.1 bottom.1 = second.1.1 bottom.1) :
    definition73ScheduledFixedStateKernel presentations hpath schedule
        epsilon zFixed first =
      definition73ScheduledFixedStateKernel presentations hpath schedule
        epsilon zFixed second := by
  apply (measurableEmbedding_definition73ForgetFixedPhaseTimeState
    (d := d) (M := M) (zFixed := zFixed)).map_injective
  have hforget : ∀ state : Definition73FixedPhaseTimeState d M zFixed,
      (definition73ScheduledFixedStateKernel presentations hpath schedule
        epsilon zFixed state).map definition73ForgetFixedPhaseTimeState =
      definition73ForwardKernelComposition
        ((List.ofFn schedule.atomAt).map fun atom ↦
          (presentations atom).definition73RawAtomStateKernel epsilon)
        (definition73ForgetFixedPhaseTimeState state) := by
    intro state
    have h := congrArg
      (fun kernel : Kernel (Definition73FixedPhaseTimeState d M zFixed)
          (Definition73AllEdgeRealAssociatedVariables d M) ↦ kernel state)
      (RawIncidence.definition73ScheduledFixedStateKernel_map_forget_eq_raw_of_topEdgesIntegrated
        presentations hpath schedule hintegrated epsilon zFixed)
    simpa only [Kernel.map_apply _ measurable_definition73ForgetFixedPhaseTimeState,
      Kernel.comap_apply] using h
  rw [hforget first, hforget second]
  exact schedule.definition73RawScheduledKernel_apply_eq_of_bottomEndAgreement
    hpath presentations epsilon hbottom

/-- Fullness supplies the exact compatibility-to-raw bridge at every atom,
so arbitrary initial nonbottom phases and atom times do not change the
complete fixed-state measure. No fixed-end parameter is erased. -/
theorem definition73ScheduledFixedStateKernel_apply_eq_of_bottomEndAgreement_of_full
    (schedule : M.Definition73AtomLinearization)
    (hfull : M.IsFull) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    {first second : Definition73FixedPhaseTimeState d M zFixed}
    (hbottom : ∀ bottom : M.BottomEnd,
      first.1.1 bottom.1 = second.1.1 bottom.1) :
    definition73ScheduledFixedStateKernel presentations hpath schedule
        epsilon zFixed first =
      definition73ScheduledFixedStateKernel presentations hpath schedule
        epsilon zFixed second :=
  schedule.definition73ScheduledFixedStateKernel_apply_eq_of_bottomEndAgreement_of_topEdgesIntegrated
    hpath presentations
    (fun atom ↦ (presentations atom).topEdgesIntegrated_of_full hfull)
    epsilon zFixed hbottom

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
