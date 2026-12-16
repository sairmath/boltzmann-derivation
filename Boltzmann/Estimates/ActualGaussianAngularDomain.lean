module

public import Boltzmann.Molecule.ActualAngularDomainMajorant
public import Boltzmann.Estimates.ActualSourceSelectedFluxGaussian
public import Boltzmann.Estimates.ActualSingletonOProjectedAngularImage
public import Boltzmann.Molecule.ActualThreeOriginalAtomReadback
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# The actual singleton O Gaussian majorant on its velocity and clock domain

The actual whole-{3} geometry and P9.9 image are chosen first. One lifted
presentation then supplies both the complete angular formula and the OWN
source Gaussian bound. The same B retains every original projected-clock
estimate. Source contact/readback, actual image support, and the original
full-time cutoff internally discharge the angular helper's two AE premises.

No equality between independently selected families is asserted. Velocity
and time indicators are inserted before removing the existing selected flux;
there is no unweighted-angular AE inference, flux division, future-mass
normalization or replacement of the original projected time domain.
The P9.9 L threshold is retained, not inferred from the P9.8 epsilon0.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualGaussianAngularDomain

open Classical MeasureTheory ProbabilityTheory Set Section10
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact ActualTerminalLocalLaws ActualThreeOriginalAtomReadback
open ActualAngularDomainMajorant ActualSourceSelectedFluxGaussian
open ActualOverlapVelocitySupport SingletonVelocityCoordinates ActualSingletonProjectedClock
open RegularJointBackwardAssembly IntermediateRegularSource FixedTopLiveLineSurface
open BackwardPrefixJoint BackwardPrefixSuccessor GrowingHistorySuffixFactorization
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal InnerProductSpace ProbabilityTheory BigOperators

noncomputable section

private theorem measurable_bottom_gaussian
    {M : RawIncidence} {d : ℕ} (rate : ℝ) :
    Measurable (fun source : Definition73AllEdgeRealAssociatedVariables d M =>
      ENNReal.ofReal (Real.exp (rate *
        ∑ edge ∈ M.bottomEndEdges, ‖(source.1 edge).2‖ ^ 2))) := by
  have energy : Measurable
      (fun source : Definition73AllEdgeRealAssociatedVariables d M =>
        ∑ edge ∈ M.bottomEndEdges, ‖(source.1 edge).2‖ ^ 2) := by
    apply Finset.measurable_sum
    intro edge _member
    fun_prop
  exact ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_const.mul energy))

/-- One actual singleton O application combines the original Gaussian
estimate with its genuine velocity image and full-clock projection. All
geometry, the lifted family, V, and the SAME B precede Q. No source, energy,
image-support, or presentation-alignment certificate is supplied. -/
theorem original_real_scale_gaussian_angular_domain_bound
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (tau : PositiveLayerWidth) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (Gamma : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d) + 1) + 1 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := min (Real.exp (-((Gamma : ℝ) + 2)))
      (Real.exp (-max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (tau.1 : ℝ)⁻¹)))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (scales : RealScaleSequence), scales.dimension = d → scales.layers = layers →
        0 < scales.epsilon → scales.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule),
          M.data.layers.bounds.ellLo = 1 → M.data.layers.bounds.ellHi = ell.1 →
          (∀ layer : AtomLayer M.data.layers.bounds,
            ((M.data.layers.linesCrossingAt layer).card : ℝ) ≤ scales.A layer.1) →
          (∀ (layer : AtomLayer M.data.layers.bounds)
            (component : M.data.ExactLayerComponent layer),
            (M.data.exactLayerComponentClusterNumber layer component : ℝ) <
              scales.Lambda layer.1) →
          (∀ (layer : AtomLayer M.data.layers.bounds)
            (cluster : M.data.ExactLayerCluster layer),
            (M.data.exactLayerClusterParticleNumber layer cluster : ℝ) ≤
              scales.Lambda layer.1) →
          (∀ (layer : AtomLayer M.data.layers.bounds)
            (cluster : M.data.ExactLayerCluster layer),
            M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
              (Gamma : ℤ)) →
          M.data.ExactDefinition320ClauseC M.wellFormed →
          ∀ (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
            (gamma : ℝ), |Real.log scales.epsilon|⁻¹ ≤ gamma → gamma ≤ 1 →
            ∀ (tree : CutTree M.data M.wellFormed)
              (schedule : M.data.incidence.Definition73AtomLinearization)
              (terminal : TerminalComponent tree),
              (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ →
              (∀ a : (terminalData tree terminal).incidence.Atom,
                (terminalData tree terminal).incidence.atomKind a = .O) →
              ∀ (L : ℝ), 3 ≤ L → (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ L →
                (∀ other : TerminalComponent tree, other ≠ terminal →
                  (terminalData tree other).incidence.PieceIsElementary Finset.univ Finset.univ ∨
                    (terminalData tree other).incidence.atomCount = 0) →
                ∀ (X : ↥M.data.incidence.endEdges → ℝ), (∀ e, 1 ≤ X e) →
                  ∃ (atom : (terminalData tree terminal).incidence.Atom)
                    (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom)
                    (side : Side)
                    (H : Definition73FixedEdge (terminalData tree terminal).incidence)
                    (F : Definition73StarEdge (terminalData tree terminal).incidence)
                    (chosen : M.data.incidence.Definition73AtomBranchPresentationFamily)
                    (V : Set (Velocity d)) (B : ℝ),
                    (terminalData tree terminal).incidence.atomCount = 1 ∧
                    (∀ edge : (terminalData tree terminal).incidence.Edge,
                      edge ∈ (terminalData tree terminal).incidence.fixedEndEdges ↔ edge = H.val) ∧
                    (H.val = (if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0) ∧
                      F.val = (if side = .bottom then p.bottomEdgeAtSlot 1 else p.topEdgeAtSlot 1)) ∧
                    (terminalData tree terminal).incidence.edgeForm F.val = .nonemptyEnd .free ∧
                    (terminalData tree terminal).incidence.atomKind atom = .O ∧
                    Direct (terminalPresentations tree chosen terminal atom) p ∧
                    1 ≤ B ∧ MeasurableSet V ∧
                    volume V ≤ ENNReal.ofReal
                      (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ M.data.incidence.atomCount *
                        L ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                          ((Finset.univ \ ({terminal} : Finset (TerminalComponent tree))).card : ℝ)) *
                        ∏ e : ↥M.data.incidence.endEdges, X e ^ d) ∧
                    (∀ omitted : Finset M.data.incidence.Atom,
                      ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
                        M.data.layers tau omitted) ≤
                        ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ)) ^
                          M.data.incidence.atomCount * |Real.log scales.epsilon| ^
                            (Cstar * ((M.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
                    let original := terminalAtomSigmaEquiv tree (Sigma.mk terminal atom)
                    let T := singletonProjectedDomain M.data.layers tau original
                    MeasurableSet T ∧
                    volume T = volume (ActualProjectedClockDomain.projectedDomain
                      M.data.layers tau (Finset.univ.erase original)) ∧
                    let index := schedule.indexOf original
                    let count := Fin.val index
                    let start := count + 1
                    let hstart := Nat.succ_le_of_lt (Fin.isLt index)
                    let remaining := M.data.incidence.atomCount - start
                    let owners := actualBottomOwnerPair schedule chosen index
                    let distinct := actualBottomOwnerPair_distinct schedule
                      M.wellFormed.linePathWellFormed chosen index
                    let D := (terminalSuffixHistoryEquiv
                      (d := d) (M := M.data.incidence) start hstart).trans
                      (terminalStateMeasurableEquiv schedule M.wellFormed.linePathWellFormed chosen)
                    ∀ (Q : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ≥0∞),
                      Measurable Q →
                      (∀ source, Q source ≠ 0 → ∀ edge : M.data.incidence.Edge,
                        ‖(source.1 edge).2‖ ≤ |Real.log scales.epsilon| ^ Cv) →
                      (∀ source, Q source ≠ 0 →
                        (∀ e : ↥M.data.incidence.endEdges, ‖(source.1 e.val).2‖ ≤ X e) ∧
                        (∀ other : TerminalComponent tree, other ≠ terminal →
                          ∀ edge : (terminalData tree other).incidence.Edge,
                            ‖((terminalState tree d
                              (definition73RestrictFixedPhase d M.data.incidence source.1)
                              (definition73RestrictStarPhase d M.data.incidence source.1, source.2)
                              other).1 edge).2‖ ≤ L ^ Cv)) →
                      (∀ source, Q source ≠ 0 →
                        source.2 ∈ definition73RealAssociatedTimeDomain M.data.layers tau) →
                      (∫⁻ source, Q source * ENNReal.ofReal (Real.exp (-2 * gamma *
                          ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(source.1 edge).2‖ ^ 2))
                        ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon) ≤
                      ∫⁻ spectators : Spectators d (Prod.snd owners) (Prod.fst owners),
                        ∫⁻ anchor : PhasePoint d, ∫⁻ velocity : Velocity d in V,
                          ENNReal.ofReal (scales.epsilon ^ (d - 1)) *
                            ∫⁻ time : ℝ in T, ∫⁻ omega : HardSphere.CollisionNormal d,
                              let partner : PhasePoint d :=
                                (anchor.1 + time • (anchor.2 - velocity) -
                                  scales.epsilon • (omega : Velocity d), velocity)
                              ∫⁻ past : Definition73GrowingHistoryPrefix d M.data.incidence count,
                                ∫⁻ future : Definition73GrowingHistoryPrefix d M.data.incidence
                                    (start + remaining),
                                  ENNReal.ofReal B * Q (D future) *
                                    ENNReal.ofReal (Real.exp (-gamma *
                                      ∑ edge ∈ M.data.incidence.bottomEndEdges,
                                        ‖((D future).1 edge).2‖ ^ 2))
                                  ∂growingHistorySuffixKernel schedule M.wellFormed.linePathWellFormed
                                    chosen scales.epsilon start remaining
                                    (by have := Fin.isLt index; omega)
                                    (definition73GrowingHistoryAppend count
                                      (past, ((anchor, partner), time)))
                                ∂backwardPrefixKernel schedule M.wellFormed.linePathWellFormed
                                  chosen scales.epsilon count (Nat.le_of_lt (Fin.isLt index))
                                  (topState (Prod.snd owners) (Prod.fst owners) (Ne.symm distinct)
                                    anchor spectators partner)
                              ∂HardSphere.collisionSphereMeasure d := by
  have prefactors := original_real_scale_selected_flux_gaussian
    d layers Gamma dimension tau Cv
  dsimp only at prefactors ⊢
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, prefactors⟩ := prefactors
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro scales dimensionEq layersEq positive small ell M lowest highest crossings
    componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
    gammaLower gammaUpper tree schedule terminal three allO L large threshold shapes X radiusOne
  have hd : 0 < d := by omega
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
  let T := singletonProjectedDomain M.data.layers tau original
  have measurableT : MeasurableSet T :=
    measurableSet_singletonProjectedDomain M.data.layers tau original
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
    exists_angular_domain_majorant_of_source_flux_bound tree schedule presentations terminal
      (atoms selected) (ps selected) (allO (atoms selected)) (sides selected) (Fs selected)
      (slots selected).2 hd positive
  obtain ⟨B, bOne, fluxBound, clockBound⟩ :=
    prefactors scales dimensionEq layersEq positive small ell M lowest highest
      crossings componentClusters clusterParticles clusterRecollisions clauseC
      chosen gamma gammaLower gammaUpper
  refine ⟨atoms selected, ps selected, sides selected, Hs selected, Fs selected, chosen, V, B,
    one selected, fixed selected, slots selected, free selected, allO (atoms selected),
    direct, bOne, measurableV, volumeV.trans_le volumeY, clockBound, ?_⟩
  refine ⟨measurableT, volume_singletonProjectedDomain M.data.layers tau original, ?_⟩
  dsimp only at angular ⊢
  intro Q hQ globalCutoff imageCutoff timeSupport
  let energy : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ :=
    fun source => ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(source.1 edge).2‖ ^ 2
  let weighted : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ≥0∞ :=
    fun source => Q source * ENNReal.ofReal (Real.exp (-2 * gamma * energy source))
  let upper : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ≥0∞ :=
    fun source => ENNReal.ofReal B * Q source *
      ENNReal.ofReal (Real.exp (-gamma * energy source))
  have hweighted : Measurable weighted := hQ.mul (measurable_bottom_gaussian (-2 * gamma))
  have hupper : Measurable upper :=
    (measurable_const.mul hQ).mul (measurable_bottom_gaussian (-gamma))
  apply angular V measurableV T measurableT weighted upper hweighted hupper
  · have sameSource := schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
      (d := d) schedule M.wellFormed.linePathWellFormed presentations chosen scales.epsilon
    rw [sameSource]
    filter_upwards [fluxBound schedule,
      ae_scheduledRegularJointMeasure_terminal_atom_readback tree d schedule chosen scales.epsilon]
      with source bound read
    by_cases nonzero : Q source = 0
    · simp only [weighted, upper, nonzero, zero_mul, mul_zero, le_refl]
    · have single := bound (globalCutoff source nonzero)
        ({original} : Finset M.data.incidence.Atom)
      simp only [Finset.prod_singleton] at single
      have incoming : (ps selected).incomingPhasePair
          (terminalState tree d (definition73RestrictFixedPhase d M.data.incidence source.1)
            (definition73RestrictStarPhase d M.data.incidence source.1, source.2) terminal).1 =
          (chosen original).incomingPhasePair source.1 :=
        (incomingPhasePair_eq_of_direct direct _).symm.trans (read terminal (atoms selected)).2.2.1
      have clock := (read terminal (atoms selected)).2.1
      dsimp only [weighted, upper]
      rw [clock, incoming]
      have scaled := mul_le_mul_right single (Q source)
      rw [mul_left_comm (Q source), ← mul_assoc (Q source) (ENNReal.ofReal B),
        mul_comm (Q source) (ENNReal.ofReal B)] at scaled
      exact scaled
  · have supported := (sourceSupport schedule presentations scales.epsilon Q hQ
      (fun source nonzero => ⟨(imageCutoff source nonzero).1,
        fun other outside => (imageCutoff source nonzero).2 other
          (by simpa only [Finset.mem_singleton] using outside)⟩)).1
    filter_upwards [supported] with source support
    intro nonzero
    have qNonzero : Q source ≠ 0 := by
      intro zero
      exact nonzero (by simp only [weighted, zero, zero_mul])
    refine ⟨?_, ?_⟩
    · change velocityMap
        ((terminalState tree d
          (definition73RestrictFixedPhase d M.data.incidence source.1)
          (definition73RestrictStarPhase d M.data.incidence source.1, source.2)
          terminal).1 (Fs selected).val).2 ∈ Y
      have read : selectedFVelocity tree {terminal} d Fs source = velocityMap
          ((terminalState tree d
            (definition73RestrictFixedPhase d M.data.incidence source.1)
            (definition73RestrictStarPhase d M.data.incidence source.1, source.2)
            terminal).1 (Fs selected).val).2 := by
        rw [selectedFVelocity_eq_terminal tree {terminal} d Fs source]
        apply congrArg (WithLp.toLp 2)
        funext i
        have selected_eq : (outputName.symm i).2 = selected :=
          Subtype.ext (Finset.mem_singleton.mp (outputName.symm i).2.property)
        change
          ((terminalState tree d
            (definition73RestrictFixedPhase d M.data.incidence source.1)
            (definition73RestrictStarPhase d M.data.incidence source.1, source.2)
            (outputName.symm i).2.val).1 (Fs (outputName.symm i).2).val).2
              (outputName.symm i).1 = _
        rw [selected_eq]
      rw [← read]
      exact support qNonzero
    · exact (mem_singletonProjectedDomain_iff M.data.layers tau original (source.2 original)).mpr
        ⟨source.2, timeSupport source qNonzero, rfl⟩

end

end Boltzmann.Molecule.ActualGaussianAngularDomain
