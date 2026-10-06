module

public import Boltzmann.Estimates.ActualOverlapVelocitySupport
public import Boltzmann.Estimates.SingletonVelocityCoordinates
public import Boltzmann.Molecule.ActualSingletonProjectedClock
public import Boltzmann.Molecule.ActualAngularVelocityClockRestriction

/-!
# The actual singleton O angular integral on its velocity and clock image

One actual whole-{3} O presentation and one P9.9 velocity image are chosen
before the original source test. The same selected original atom supplies
the exact projection of the original strict clock domain. Both indicators
are transported together through the complete anchored O observation law.
The caller supplies only Q's original velocity and strict-time cutoffs,
not velocity-image or projected-clock support, nor a measure identity.

The scalar-one velocity and clock identifications retain precisely the
P9.9 volume bound and P9.8 projected-domain volume. All original fixed and
signed-clock coordinates, empty components, epsilon power, printed flux,
and the full dependent backward/future continuation remain. This does not
estimate that continuation, identify an independent remaining operator,
or claim the full mixed/multiple-component (9.74).

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingletonOProjectedAngularImage

open Classical MeasureTheory ProbabilityTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact ActualTerminalLocalLaws ActualOverlapVelocitySupport
open SingletonVelocityCoordinates ActualSingletonProjectedClock
open ActualAngularVelocityClockRestriction
open RegularJointBackwardAssembly IntermediateRegularSource FixedTopLiveLineSurface
open BackwardPrefixJoint BackwardPrefixSuccessor GrowingHistorySuffixFactorization
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal InnerProductSpace ProbabilityTheory BigOperators

noncomputable section

/-- The original-source singleton O integral is restricted to its genuine
velocity image and original projected clock domain. Both support premises
of the observation helper are discharged internally on the same source.
The geometry, lifted presentation and velocity set are chosen before Q. -/
theorem exists_singleton_O_projected_angular_image
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (three : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (allO : ∀ a : (terminalData tree terminal).incidence.Atom,
      (terminalData tree terminal).incidence.atomKind a = .O)
    (d : ℕ) (hd : 0 < d) (Cv L : ℝ)
    (large : 3 ≤ L) (threshold : (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ L)
    (shapes : ∀ other : TerminalComponent tree, other ≠ terminal →
      (terminalData tree other).incidence.PieceIsElementary Finset.univ Finset.univ ∨
        (terminalData tree other).incidence.atomCount = 0)
    (X : ↥data.incidence.endEdges → ℝ) (radiusOne : ∀ e, 1 ≤ X e)
    (tau : PositiveLayerWidth)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ (atom : (terminalData tree terminal).incidence.Atom)
      (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom)
      (side : Side)
      (H : Definition73FixedEdge (terminalData tree terminal).incidence)
      (F : Definition73StarEdge (terminalData tree terminal).incidence)
      (chosen : data.incidence.Definition73AtomBranchPresentationFamily)
      (V : Set (Velocity d)),
      (terminalData tree terminal).incidence.atomCount = 1 ∧
      (∀ edge : (terminalData tree terminal).incidence.Edge,
        edge ∈ (terminalData tree terminal).incidence.fixedEndEdges ↔ edge = H.val) ∧
      (H.val = (if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0) ∧
        F.val = (if side = .bottom then p.bottomEdgeAtSlot 1 else p.topEdgeAtSlot 1)) ∧
      (terminalData tree terminal).incidence.edgeForm F.val = .nonemptyEnd .free ∧
      (terminalData tree terminal).incidence.atomKind atom = .O ∧
      Direct (terminalPresentations tree chosen terminal atom) p ∧
      MeasurableSet V ∧
      volume V ≤ ENNReal.ofReal
        (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ data.incidence.atomCount *
          L ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
            ((Finset.univ \ ({terminal} : Finset (TerminalComponent tree))).card : ℝ)) *
          ∏ e : ↥data.incidence.endEdges, X e ^ d) ∧
      let original := terminalAtomSigmaEquiv tree (Sigma.mk terminal atom)
      let T := singletonProjectedDomain data.layers tau original
      MeasurableSet T ∧
      volume T = volume (ActualProjectedClockDomain.projectedDomain data.layers tau
        (Finset.univ.erase original)) ∧
      let index := schedule.indexOf original
      let count := Fin.val index
      let start := count + 1
      let hstart := Nat.succ_le_of_lt (Fin.isLt index)
      let remaining := data.incidence.atomCount - start
      let owners := actualBottomOwnerPair schedule chosen index
      let distinct := actualBottomOwnerPair_distinct schedule wf.linePathWellFormed chosen index
      let D := (terminalSuffixHistoryEquiv (d := d) (M := data.incidence) start hstart).trans
        (terminalStateMeasurableEquiv schedule wf.linePathWellFormed chosen)
      ∀ (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
        Measurable Q →
        (∀ source, Q source ≠ 0 →
          (∀ e : ↥data.incidence.endEdges, ‖(source.1 e.val).2‖ ≤ X e) ∧
          (∀ other : TerminalComponent tree, other ≠ terminal →
            ∀ edge : (terminalData tree other).incidence.Edge,
              ‖((terminalState tree d
                (definition73RestrictFixedPhase d data.incidence source.1)
                (definition73RestrictStarPhase d data.incidence source.1, source.2)
                other).1 edge).2‖ ≤ L ^ Cv)) →
        (∀ source, Q source ≠ 0 →
          source.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) →
        (∫⁻ source, Q source
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∫⁻ spectators : Spectators d (Prod.snd owners) (Prod.fst owners),
          ∫⁻ anchor : PhasePoint d, ∫⁻ velocity : Velocity d in V,
            ENNReal.ofReal (epsilon ^ (d - 1)) *
              ∫⁻ time : ℝ in T, ∫⁻ omega : HardSphere.CollisionNormal d,
                let partner : PhasePoint d :=
                  (anchor.1 + time • (anchor.2 - velocity) -
                    epsilon • (omega : Velocity d), velocity)
                ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
                  ∫⁻ past : Definition73GrowingHistoryPrefix d data.incidence count,
                    ∫⁻ future : Definition73GrowingHistoryPrefix d data.incidence (start + remaining),
                      Q (D future)
                      ∂growingHistorySuffixKernel schedule wf.linePathWellFormed chosen epsilon
                        start remaining (by have := Fin.isLt index; omega)
                        (definition73GrowingHistoryAppend count (past, ((anchor, partner), time)))
                    ∂backwardPrefixKernel schedule wf.linePathWellFormed chosen epsilon count
                      (Nat.le_of_lt (Fin.isLt index))
                      (topState (Prod.snd owners) (Prod.fst owners) (Ne.symm distinct)
                        anchor spectators partner)
                ∂HardSphere.collisionSphereMeasure d := by
  have selectedThree : ∀ t ∈ ({terminal} : Finset (TerminalComponent tree)),
      (terminalData tree t).incidence.PieceIsThree Finset.univ Finset.univ := by
    intro t ht
    rcases Finset.mem_singleton.mp ht with rfl
    exact three
  have selectedO : ∀ t : ↥({terminal} : Finset (TerminalComponent tree)),
      ∀ a : (terminalData tree t.val).incidence.Atom,
        (terminalData tree t.val).incidence.atomKind a = .O := by
    rintro ⟨t, ht⟩
    rcases Finset.mem_singleton.mp ht with rfl
    exact allO
  obtain ⟨atoms, ps, sides, Hs, Fs, one, fixed, slots, free, _injectF, images⟩ :=
    exists_scheduledSource_velocity_image tree {terminal} selectedThree selectedO
  let selected : ↥({terminal} : Finset (TerminalComponent tree)) :=
    ⟨terminal, Finset.mem_singleton_self terminal⟩
  let original := terminalAtomSigmaEquiv tree (Sigma.mk terminal (atoms selected))
  let T := singletonProjectedDomain data.layers tau original
  have measurableT : MeasurableSet T :=
    measurableSet_singletonProjectedDomain data.layers tau original
  let reference : Velocity d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have unit : ∀ _t : ↥({terminal} : Finset (TerminalComponent tree)), ‖reference‖ = 1 := by
    intro _t
    simp only [reference, PiLp.norm_single, Real.norm_eq_abs, abs_one]
  obtain ⟨Y, measurableY, volumeY, sourceSupport⟩ :=
    images d (fun _ => reference) unit Cv L large threshold
      (fun other outside => shapes other (by simpa only [Finset.mem_singleton] using outside))
      X radiusOne
  let outputName : Fin d × ↥({terminal} : Finset (TerminalComponent tree)) ≃
      Fin (d * ({terminal} : Finset (TerminalComponent tree)).card) :=
    (Fintype.equivFin (Fin d × ↥({terminal} : Finset (TerminalComponent tree)))).trans
      (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
  let velocityMap : Velocity d →
      EuclideanSpace ℝ (Fin (d * ({terminal} : Finset (TerminalComponent tree)).card)) :=
    fun v => WithLp.toLp 2 (fun i => v (outputName.symm i).1)
  let V : Set (Velocity d) := velocityMap ⁻¹' Y
  obtain ⟨measurableV, volumeV⟩ :=
    measurableSet_and_volume_singletonVelocity_preimage tree terminal d outputName Y measurableY
  obtain ⟨chosen, direct, angular⟩ :=
    exists_angular_partner_clock_restriction tree schedule presentations terminal (atoms selected)
      (ps selected) (allO (atoms selected)) (sides selected) (Fs selected)
      (slots selected).2 hd hepsilon
  refine ⟨atoms selected, ps selected, sides selected, Hs selected, Fs selected, chosen, V,
    one selected, fixed selected, slots selected, free selected, allO (atoms selected),
    direct, measurableV, volumeV.trans_le volumeY, ?_⟩
  dsimp only
  refine ⟨measurableT, volume_singletonProjectedDomain data.layers tau original, ?_⟩
  intro Q hQ cutoff timeSupport
  have supported := (sourceSupport schedule presentations epsilon Q hQ
    (fun source nonzero => ⟨(cutoff source nonzero).1,
      fun other outside => (cutoff source nonzero).2 other
        (by simpa only [Finset.mem_singleton] using outside)⟩)).1
  apply angular V measurableV T measurableT Q hQ
  filter_upwards [supported] with source support
  intro nonzero
  refine ⟨?_, ?_⟩
  · change velocityMap
      ((terminalState tree d
        (definition73RestrictFixedPhase d data.incidence source.1)
        (definition73RestrictStarPhase d data.incidence source.1, source.2)
        terminal).1 (Fs selected).val).2 ∈ Y
    have read : selectedFVelocity tree {terminal} d Fs source = velocityMap
        ((terminalState tree d
          (definition73RestrictFixedPhase d data.incidence source.1)
          (definition73RestrictStarPhase d data.incidence source.1, source.2)
          terminal).1 (Fs selected).val).2 := by
      rw [selectedFVelocity_eq_terminal tree {terminal} d Fs source]
      apply congrArg (WithLp.toLp 2)
      funext i
      have selected_eq : (outputName.symm i).2 = selected :=
        Subtype.ext (Finset.mem_singleton.mp (outputName.symm i).2.property)
      change
        ((terminalState tree d
          (definition73RestrictFixedPhase d data.incidence source.1)
          (definition73RestrictStarPhase d data.incidence source.1, source.2)
          (outputName.symm i).2.val).1 (Fs (outputName.symm i).2).val).2
            (outputName.symm i).1 = _
      rw [selected_eq]
    rw [← read]
    exact support nonzero
  · exact (mem_singletonProjectedDomain_iff data.layers tau original (source.2 original)).mpr
      ⟨source.2, timeSupport source nonzero, rfl⟩

end

end Boltzmann.Molecule.ActualSingletonOProjectedAngularImage
