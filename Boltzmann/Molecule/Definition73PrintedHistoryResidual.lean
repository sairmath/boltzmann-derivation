module

public import Boltzmann.Molecule.Definition73CausalHistoryIncoming
public import Boltzmann.Molecule.Definition73PrintedPhaseRadiusCoordinates

/-!
# Literal printed residuals on the shared atom-output history

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.4),
and Proposition 7.5's descendant-first local construction, printed pages
64--67. The global map retains every actual bottom phase and replaces each
actual atom's output pair and time by its exact printed vector residuals
and actual incoming separation radius. Incoming phases are read from the
same inverse-chart all-edge state, not from independent atom-local copies.

On the exact all-atom strict incoming stratum this map is injective. The
proof derives equality of each earlier output by strong induction on the
actual schedule. Equal bottom phases and those derived earlier outputs
give equal current incoming phases through the proved causal reader bridge;
local strict radial injectivity then recovers the full current output and
time. No prefix-equality or global-injectivity premise is supplied.

The final real residual coordinate is radius, not time or radius minus
epsilon. The strict stratum imposes no contact-radius or vector-zero equation.
There is no global Jacobian, volume identity, distribution product, grazing
nullity, physical realization, or Delta identification in this module.
Every real diameter, dimension, empty bottom end and empty-atom case remains.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem measurable_printedHistoryIncoming
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (atom : M.Atom) :
    Measurable (fun history : Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d) ↦
      (presentations atom).incomingPhasePair
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history).1) :=
  (presentations atom).measurable_incomingPhasePair.comp
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable.fst

/-- Retain the actual bottom block and take the exact printed local vector
residual and actual separation radius at every original atom. -/
def definition73PrintedHistoryResidual
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
    Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → ((PhasePoint d × PhasePoint d) × ℝ)) :=
  (history.1, fun atom ↦ definition73PrintedPhaseRadiusCoordinates (M.atomKind atom) epsilon
    ((presentations atom).incomingPhasePair
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history).1)
    (history.2 atom))

private theorem measurable_printedLocalComposite
    {X : Type*} [MeasurableSpace X]
    (kind : AtomKind) (epsilon : ℝ)
    (incoming : X → PhasePoint d × PhasePoint d)
    (output : X → Definition73LocalPhaseTimeOutput d)
    (hincoming : Measurable incoming) (houtput : Measurable output) :
    Measurable (fun history ↦
      definition73PrintedPhaseRadiusCoordinates kind epsilon (incoming history) (output history)) := by
  have hpair := hincoming.prodMk houtput
  have hresult :=
    (measurable_definition73PrintedPhaseRadiusCoordinates (d := d) kind epsilon).comp hpair
  exact hresult

/-- The global printed-coordinate map is measurable with the incoming
shared-edge readers still varying jointly with the original history. -/
theorem measurable_definition73PrintedHistoryResidual
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Measurable (definition73PrintedHistoryResidual (d := d) hpath presentations epsilon) := by
  have hlocal (atom : M.Atom) : Measurable
      (fun history : Definition73BottomEndPhaseConfiguration d M ×
          (M.Atom → Definition73LocalPhaseTimeOutput d) ↦
        definition73PrintedPhaseRadiusCoordinates (M.atomKind atom) epsilon
          ((presentations atom).incomingPhasePair
            ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history).1)
          (history.2 atom)) := by
    have houtput : Measurable (fun history : Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d) ↦ history.2 atom) :=
      (measurable_pi_apply atom).comp measurable_snd
    exact measurable_printedLocalComposite (M.atomKind atom) epsilon _ _
      (measurable_printedHistoryIncoming hpath presentations atom) houtput
  exact measurable_fst.prodMk (measurable_pi_lambda _ hlocal)

/-- The exact strict incoming-time condition at every actual atom, using
its decoded shared-edge incoming phases and its original stored time. -/
def definition73PrintedHistoryStrictStratum
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    Set (Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :=
  {history | ∀ atom : M.Atom,
    let incoming := (presentations atom).incomingPhasePair
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history).1
    (history.2 atom).2 ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)}

/-- The all-atom strict stratum is a genuine measurable set, not an assumed
regularity package or a physical exceptional-set assertion. -/
theorem measurableSet_definition73PrintedHistoryStrictStratum
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    MeasurableSet (definition73PrintedHistoryStrictStratum (d := d) hpath presentations) := by
  unfold definition73PrintedHistoryStrictStratum
  simp only [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro atom
  have hincoming := measurable_printedHistoryIncoming (d := d) hpath presentations atom
  have htime : Measurable (fun history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) ↦ (history.2 atom).2) :=
    ((measurable_pi_apply atom).comp measurable_snd).snd
  have hposition := hincoming.fst.fst.sub hincoming.snd.fst
  have hvelocity := hincoming.fst.snd.sub hincoming.snd.snd
  have hseparation := hposition.add (htime.smul hvelocity)
  exact measurableSet_lt (hvelocity.inner (𝕜 := ℝ) hseparation) measurable_const

/-- Actual triangular injectivity on the exact strict incoming stratum.
The original schedule derives all earlier-output equalities; none is added
as an assumption. Local radius equality recovers time before vector inversion. -/
theorem injOn_definition73PrintedHistoryResidual
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Set.InjOn (definition73PrintedHistoryResidual (d := d) hpath presentations epsilon)
      (definition73PrintedHistoryStrictStratum hpath presentations) := by
  intro first hfirst second hsecond heq
  have hbottom := congrArg Prod.fst heq
  change first.1 = second.1 at hbottom
  have houtputs : ∀ count : ℕ, ∀ hcount : count < M.atomCount,
      first.2 (schedule.atomAt ⟨count, hcount⟩) =
        second.2 (schedule.atomAt ⟨count, hcount⟩) := by
    intro count
    induction count using Nat.strong_induction_on with
    | h count ih =>
      intro hcount
      let index : Fin M.atomCount := ⟨count, hcount⟩
      have hprefix : schedule.definition73CausalHistoryPrefixProjection index first =
          schedule.definition73CausalHistoryPrefixProjection index second := by
        apply Prod.ext
        · exact hbottom
        · funext earlier
          exact congrArg Prod.fst
            (ih earlier.val earlier.isLt (Nat.lt_trans earlier.isLt hcount))
      have hincoming :
          (presentations (schedule.atomAt index)).incomingPhasePair
              ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm first).1 =
            (presentations (schedule.atomAt index)).incomingPhasePair
              ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm second).1 := by
        rw [schedule.incomingPhasePair_historyEquiv_symm_eq_causalPrefix
            hpath presentations index first,
          schedule.incomingPhasePair_historyEquiv_symm_eq_causalPrefix
            hpath presentations index second, hprefix]
      have hlocal := congrFun (congrArg Prod.snd heq) (schedule.atomAt index)
      change definition73PrintedPhaseRadiusCoordinates (M.atomKind (schedule.atomAt index))
          epsilon
          ((presentations (schedule.atomAt index)).incomingPhasePair
            ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm first).1)
          (first.2 (schedule.atomAt index)) =
        definition73PrintedPhaseRadiusCoordinates (M.atomKind (schedule.atomAt index)) epsilon
          ((presentations (schedule.atomAt index)).incomingPhasePair
            ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm second).1)
          (second.2 (schedule.atomAt index)) at hlocal
      rw [← hincoming] at hlocal
      apply injOn_definition73PrintedPhaseRadiusCoordinates
        (M.atomKind (schedule.atomAt index)) epsilon
        ((presentations (schedule.atomAt index)).incomingPhasePair
          ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm first).1)
        (hfirst (schedule.atomAt index)) ?_ hlocal
      change (second.2 (schedule.atomAt index)).2 ∈ definition73IncomingTimes
        (((presentations (schedule.atomAt index)).incomingPhasePair
          ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm first).1).1.1 -
          ((presentations (schedule.atomAt index)).incomingPhasePair
            ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm first).1).2.1)
        (((presentations (schedule.atomAt index)).incomingPhasePair
          ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm first).1).1.2 -
          ((presentations (schedule.atomAt index)).incomingPhasePair
            ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm first).1).2.2)
      rw [hincoming]
      exact hsecond (schedule.atomAt index)
  apply Prod.ext hbottom
  funext atom
  simpa only [schedule.atomAt_indexOf] using
    houtputs (schedule.indexOf atom).val (schedule.indexOf atom).isLt

end

end Boltzmann.Molecule
