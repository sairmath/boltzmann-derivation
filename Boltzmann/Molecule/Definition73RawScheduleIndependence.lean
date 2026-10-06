module

public import Boltzmann.Molecule.Definition73ScheduledContactSupport
public import Boltzmann.Molecule.Definition73RegularStateFixedPoint
public import Boltzmann.Molecule.Definition73RawBottomBoundaryKernel

/-!
# Schedule independence of the actual regular raw bottom-boundary kernel

Locked source: arXiv:2408.07818v3, Definition 7.3, Remark 7.4 and the
descendant-first construction used in Proposition 7.5, printed pages 64--67.

Fix the actual branch-presentation family, diameter and all bottom phases.
If a complete state satisfies every atom's literal regular-contact equations
and has that bottom boundary, it is fixed as a Dirac measure by the actual
local kernels and their actual forward composition. The proved arbitrary-seed
independence therefore identifies each scheduled bottom fiber with this
Dirac measure. Its mass is obtained from the actual fixed-point law, never
from support alone.

If no such state exists, the actual bottom support and the actual all-atom
contact support force the boundary fiber to be the zero measure. Both
alternatives concern the same set of complete states, which is independent
of the chosen atom linearization. Thus two actual schedules define exactly
the same raw bottom kernel; their full raw-state kernels agree through the
already proved bottom-reader factorization.

All actual bottom ends, including empty ends, are retained. The argument
works for all real diameters, all dimensions and an empty atom schedule.
It does not compare different presentation families, impose chronological
windows, exclude grazing for actual trajectories, or identify the complete
paper Delta or the physical indicator. The fixed family and original atom
kinds, ordered readers, shared edges, and real-time coordinates are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

/-- An actual complete regular-contact state determines the entire raw
bottom fiber as its Dirac measure. Exact mass comes from the actual
fixed-point theorem, together with the proved bottom-seed independence. -/
theorem definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hbottom : definition73BottomEndPhaseRestriction state.1 = bottom)
    (hregular : ∀ atom : M.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom =
      Measure.dirac state := by
  rw [schedule.definition73RawBottomBoundaryKernel_apply_eq_of_bottomEndAgreement
    hpath presentations epsilon bottom state (fun edge ↦ congrFun hbottom edge)]
  exact definition73ForwardRawAtomStateKernel_eq_dirac_of_regularContact
    (List.ofFn schedule.atomAt) presentations epsilon state (fun atom _ ↦ hregular atom)

/-- If the fixed bottom boundary has no complete regular-contact extension,
the actual raw boundary measure is zero: its two proved support properties
would otherwise produce such an extension almost everywhere. No nonzero
mass or physical-realization hypothesis is introduced. -/
theorem definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (habsent : ¬ ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom : M.Atom,
          state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom = 0 := by
  have hfalse :
      ∀ᵐ state ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom,
        False := by
    filter_upwards
      [schedule.definition73RawBottomBoundaryKernel_ae_bottomEndPhase
        hpath presentations epsilon bottom,
       schedule.ae_definition73RawBottomBoundaryKernel_contact
        hpath presentations epsilon bottom] with state hbottom hregular
    exact habsent ⟨state, hbottom, hregular⟩
  exact ae_eq_bot.mp (Filter.eventually_false_iff_eq_bot.mp hfalse)

/-- For one literal presentation family, the actual regular raw bottom
kernel does not depend on the chosen descendant-first atom linearization.
Both schedules are evaluated on the same complete contact locus; the
nonempty case uses actual fixed Dirac fibers and the empty case uses zero. -/
theorem definition73RawBottomBoundaryKernel_eq_of_schedule
    (first second : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    first.definition73RawBottomBoundaryKernel (d := d) presentations epsilon =
      second.definition73RawBottomBoundaryKernel presentations epsilon := by
  apply Kernel.ext
  intro bottom
  by_cases hexists : ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom : M.Atom,
          state ∈ (presentations atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, hbottom, hregular⟩ := hexists
    rw [first.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
      hpath presentations epsilon bottom state hbottom hregular,
      second.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        hpath presentations epsilon bottom state hbottom hregular]
  · rw [first.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
      hpath presentations epsilon bottom hexists,
      second.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
        hpath presentations epsilon bottom hexists]

/-- The actual complete raw state kernels also agree for two schedules,
through their exact factorization by the same literal bottom-phase reader.
All unprocessed seeds are eliminated by the existing proved bridge, not by
an assumed equality of intermediate states or local kernels. -/
theorem definition73RawScheduledKernel_eq_of_schedule
    (first second : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    definition73ForwardKernelComposition
        ((List.ofFn first.atomAt).map fun atom ↦
          (presentations atom).definition73RawAtomStateKernel (d := d) epsilon) =
      definition73ForwardKernelComposition
        ((List.ofFn second.atomAt).map fun atom ↦
          (presentations atom).definition73RawAtomStateKernel epsilon) := by
  rw [← first.definition73RawBottomBoundaryKernel_comap_eq_raw
    hpath presentations epsilon,
    ← second.definition73RawBottomBoundaryKernel_comap_eq_raw
      hpath presentations epsilon,
    first.definition73RawBottomBoundaryKernel_eq_of_schedule
      second hpath presentations epsilon]

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
