module

public import Boltzmann.Molecule.Definition73PrintedHistoryResidual
public import Boltzmann.Molecule.Definition73PrintedLocalDifferentiability
public import Boltzmann.Molecule.Definition73HistoryLinearCoordinates

/-!
# Regularity of the actual global printed-history map

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.4),
and the local coordinate integrations in Proposition 7.5, printed pages
64--67. The existing global residual map is continuous on its full actual
history carrier. Its exact all-atom strict incoming stratum is open, and
the same map is differentiable at every history in that stratum.

Incoming phases vary with the full shared history through the proved
linear inverse-chart readers. In particular, the vector-residual chain
rule uses jointly varying incoming phases, outgoing phases and time; it
does not freeze the current incoming phases. The actual separation is
nonzero because of the strict incoming inequality, so its norm is
differentiable there. No contact-radius equation is used for that argument.

The only finite-instance choice used by the normed calculus is derived
locally for the literal bottom-end subtype. Every original bottom end,
including empty ends, all atom outputs and all real times are retained.
There is no schedule, positive diameter, positive dimension, regularity
certificate, Jacobian value, measure identity, physical nullity, existence,
or global Delta assumption or conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set
open scoped InnerProductSpace

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem continuous_printedHistoryLocalComposite
    {X : Type*} [TopologicalSpace X]
    (kind : AtomKind) (epsilon : ℝ)
    (incoming : X → PhasePoint d × PhasePoint d)
    (output : X → Definition73LocalPhaseTimeOutput d)
    (hincoming : Continuous incoming) (houtput : Continuous output) :
    Continuous (fun history ↦
      definition73PrintedPhaseRadiusCoordinates kind epsilon (incoming history) (output history)) := by
  have hpair := hincoming.prodMk houtput
  have hresult :=
    (continuous_definition73PrintedPhaseRadiusCoordinates (d := d) kind epsilon).comp hpair
  exact hresult

private theorem differentiableAt_printedHistoryLocalComposite
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (kind : AtomKind) (epsilon : ℝ)
    (incoming : X → PhasePoint d × PhasePoint d)
    (output : X → Definition73LocalPhaseTimeOutput d) (history : X)
    (hincoming : DifferentiableAt ℝ incoming history)
    (houtput : DifferentiableAt ℝ output history)
    (hstrict : (output history).2 ∈ definition73IncomingTimes
      ((incoming history).1.1 - (incoming history).2.1)
      ((incoming history).1.2 - (incoming history).2.2)) :
    DifferentiableAt ℝ (fun original ↦
      definition73PrintedPhaseRadiusCoordinates kind epsilon (incoming original) (output original))
      history := by
  have hinput := (houtput.snd.prodMk hincoming).prodMk houtput.fst
  have hvector := ((differentiable_definition73PrintedVectorResidual kind epsilon) _).comp
    history hinput
  have hposition := hincoming.fst.fst.sub hincoming.snd.fst
  have hvelocity := hincoming.fst.snd.sub hincoming.snd.snd
  have hseparation := hposition.add (houtput.snd.smul hvelocity)
  have hnonzero : (incoming history).1.1 - (incoming history).2.1 +
      (output history).2 • ((incoming history).1.2 - (incoming history).2.2) ≠ 0 := by
    intro hzero
    simp [definition73IncomingTimes, hzero] at hstrict
  exact hvector.prodMk (hseparation.norm ℝ hnonzero)

/-- The genuine global printed residual and radius map is continuous in
every actual bottom, output and time coordinate, including off the stratum. -/
theorem continuous_definition73PrintedHistoryResidual
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Continuous (definition73PrintedHistoryResidual (d := d) hpath presentations epsilon) := by
  have hlocal (atom : M.Atom) : Continuous
      (fun history : Definition73BottomEndPhaseConfiguration d M ×
          (M.Atom → Definition73LocalPhaseTimeOutput d) ↦
        definition73PrintedPhaseRadiusCoordinates (M.atomKind atom) epsilon
          ((presentations atom).incomingPhasePair
            ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history).1)
          (history.2 atom)) := by
    have houtput : Continuous (fun history : Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d) ↦ history.2 atom) :=
      (continuous_apply atom).comp continuous_snd
    exact continuous_printedHistoryLocalComposite (M.atomKind atom) epsilon _ _
      (continuous_definition73HistoryIncoming hpath presentations atom) houtput
  exact continuous_fst.prodMk (continuous_pi hlocal)

/-- The actual all-atom strict incoming stratum is open: it is the finite
intersection of the literal strict inner-product inequalities. -/
theorem isOpen_definition73PrintedHistoryStrictStratum
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    IsOpen (definition73PrintedHistoryStrictStratum (d := d) hpath presentations) := by
  unfold definition73PrintedHistoryStrictStratum
  simp only [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro atom
  have hincoming := continuous_definition73HistoryIncoming (d := d) hpath presentations atom
  have htime : Continuous (fun history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) ↦ (history.2 atom).2) :=
    ((continuous_apply atom).comp continuous_snd).snd
  have hposition := hincoming.fst.fst.sub hincoming.snd.fst
  have hvelocity := hincoming.fst.snd.sub hincoming.snd.snd
  have hseparation := hposition.add (htime.smul hvelocity)
  exact isOpen_lt (hvelocity.inner (𝕜 := ℝ) hseparation) continuous_const

/-- At every actual strict history, the global map is differentiable with
the incoming phases still varying through the original shared-edge readers. -/
theorem differentiableAt_definition73PrintedHistoryResidual
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d))
    (hstrict : history ∈ definition73PrintedHistoryStrictStratum hpath presentations) :
    DifferentiableAt ℝ (definition73PrintedHistoryResidual hpath presentations epsilon)
      history := by
  letI : Fintype M.BottomEnd := Fintype.ofFinite M.BottomEnd
  have hlocal (atom : M.Atom) : DifferentiableAt ℝ
      (fun original : Definition73BottomEndPhaseConfiguration d M ×
          (M.Atom → Definition73LocalPhaseTimeOutput d) ↦
        definition73PrintedPhaseRadiusCoordinates (M.atomKind atom) epsilon
          ((presentations atom).incomingPhasePair
            ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm original).1)
          (original.2 atom)) history := by
    have houtput : DifferentiableAt ℝ
        (fun original : Definition73BottomEndPhaseConfiguration d M ×
            (M.Atom → Definition73LocalPhaseTimeOutput d) ↦ original.2 atom) history := by
      fun_prop
    exact differentiableAt_printedHistoryLocalComposite (M.atomKind atom) epsilon _ _ history
      (differentiable_definition73HistoryIncoming hpath presentations atom history)
      houtput (hstrict atom)
  exact differentiableAt_fst.prodMk (differentiableAt_pi.mpr hlocal)

/-- In particular, the actual global map is differentiable on the entire
existing strict stratum. No assertion of nonsmoothness elsewhere is made. -/
theorem differentiableOn_definition73PrintedHistoryResidual
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    DifferentiableOn ℝ (definition73PrintedHistoryResidual (d := d) hpath presentations epsilon)
      (definition73PrintedHistoryStrictStratum hpath presentations) := by
  intro history hstrict
  exact (differentiableAt_definition73PrintedHistoryResidual
    hpath presentations epsilon history hstrict).differentiableWithinAt

end

end Boltzmann.Molecule
