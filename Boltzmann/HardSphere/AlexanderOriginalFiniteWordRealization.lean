module

public import Boltzmann.HardSphere.AlexanderOriginalChronologyBlockRealization
public import Boltzmann.HardSphere.AlexanderOriginalLocalTimeTranslation
public import Boltzmann.HardSphere.AlexanderOriginalLocalGluing

/-!
# Genuine finite chronological concatenation with free endpoint germs

The auxiliary realization predicate records actual local original laws,
literal endpoint phases, and the true two-sided free-flight germs at those
endpoints. Concatenation translates the second real clock, proves overlap
germ equality from the matching endpoint phase, and verifies the laws of
the displayed piecewise path using genuine local realization transport.
Zero durations are retained; the join value remains on the incoming side.

The aggregate nonempty-word theorem assumes only the actual recursive
geometric word domain and positive diameter. It constructs every primitive
realization and concatenates them. No realization certificate is assumed
for that aggregate theorem, and the empty word's unrestricted domain is
not declared physically realizable.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

/-- Actual finite-window realization data, expressed existentially rather
than as an assumed global trajectory. The endpoint germs are genuine
neighborhood equalities on the unchanged real clock. -/
def OriginalFiniteWindowRealization {d N : ℕ} (ε : ℝ) (T : ℝ≥0)
    (Z W : Boltzmann.Configuration d N) : Prop :=
  ∃ (Γ : ℝ → Boltzmann.Configuration d N) (a b : ℝ),
    a < 0 ∧ (T : ℝ) < b ∧
    OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b ∧
    Γ 0 = Z ∧ Γ (T : ℝ) = W ∧
    Γ =ᶠ[𝓝 (0 : ℝ)] (fun s => configurationFreeTransport s Z) ∧
    Γ =ᶠ[𝓝 (T : ℝ)] (fun s => configurationFreeTransport (s - (T : ℝ)) W)

private theorem glue_eventuallyEq_first_of_le
    {d N : ℕ} {Γ Δ : ℝ → Boltzmann.Configuration d N} {cut t : ℝ}
    (same : Γ =ᶠ[𝓝 cut] Δ) (before : t ≤ cut) :
    originalRealPathGlue Γ Δ cut =ᶠ[𝓝 t] Γ := by
  rcases eq_or_lt_of_le before with rfl | before
  · filter_upwards [same] with s hs
    unfold originalRealPathGlue
    split_ifs
    · rfl
    · exact hs.symm
  · filter_upwards [Iio_mem_nhds before] with s hs
    exact ite_eq_left hs.le

private theorem glue_eventuallyEq_second_of_le
    {d N : ℕ} {Γ Δ : ℝ → Boltzmann.Configuration d N} {cut t : ℝ}
    (same : Γ =ᶠ[𝓝 cut] Δ) (after : cut ≤ t) :
    originalRealPathGlue Γ Δ cut =ᶠ[𝓝 t] Δ := by
  rcases eq_or_lt_of_le after with rfl | after
  · filter_upwards [same] with s hs
    unfold originalRealPathGlue
    split_ifs
    · exact hs
    · rfl
  · filter_upwards [Ioi_mem_nhds after] with s hs
    exact ite_eq_right (not_le.mpr hs)

/-- Concatenate two actual local physical realizations with the same
intermediate phase. Their free germs prove the real overlap equality;
the literal piecewise path is then proved original around the complete
closed combined horizon. Both zero-duration cases remain included. -/
theorem OriginalFiniteWindowRealization.concat
    {d N : ℕ} {ε : ℝ} {S T : ℝ≥0} {Z W V : Boltzmann.Configuration d N}
    (first : OriginalFiniteWindowRealization ε S Z W)
    (second : OriginalFiniteWindowRealization ε T W V) :
    OriginalFiniteWindowRealization ε (S + T) Z V := by
  obtain ⟨Γ, a, b, ha, hSb, firstOriginal, firstInitial, _firstTerminal,
    firstInitialGerm, firstTerminalGerm⟩ := first
  obtain ⟨Δ, c, e, hc, hTe, secondOriginal, _secondInitial, secondTerminal,
    secondInitialGerm, secondTerminalGerm⟩ := second
  let shifted : ℝ → Boltzmann.Configuration d N := fun s => Δ (-(S : ℝ) + s)
  have shiftAtCut : Tendsto (fun s : ℝ => -(S : ℝ) + s)
      (𝓝 (S : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [neg_add_cancel] using
      (show ContinuousAt (fun s : ℝ => -(S : ℝ) + s) (S : ℝ) by fun_prop).tendsto
  have shiftedInitial : shifted =ᶠ[𝓝 (S : ℝ)]
      (fun s => configurationFreeTransport (s - (S : ℝ)) W) := by
    simpa only [shifted, Function.comp_def, neg_add_eq_sub] using
      secondInitialGerm.comp_tendsto shiftAtCut
  have sameAtCut : Γ =ᶠ[𝓝 (S : ℝ)] shifted :=
    firstTerminalGerm.trans shiftedInitial.symm
  let glued := originalRealPathGlue Γ shifted (S : ℝ)
  have shiftedOriginal : OriginalHardSphereTrajectoryOnOpenInterval ε shifted
      (c + (S : ℝ)) (e + (S : ℝ)) := by
    simpa only [sub_neg_eq_add] using secondOriginal.translateTime (-(S : ℝ))
  have intervalNonempty : a < e + (S : ℝ) := by
    linarith only [ha, hc, hTe, S.property, T.property]
  have combinedOriginal : OriginalHardSphereTrajectoryOnOpenInterval ε glued
      a (e + (S : ℝ)) := by
    apply originalOnOpenInterval_of_local_realizations intervalNonempty
    intro t ht
    rcases le_total t (S : ℝ) with before | after
    · refine ⟨a, b, Γ, ⟨ht.1, before.trans_lt hSb⟩, firstOriginal, ?_⟩
      exact glue_eventuallyEq_first_of_le sameAtCut before
    · refine ⟨c + (S : ℝ), e + (S : ℝ), shifted, ⟨?_, ht.2⟩,
        shiftedOriginal, ?_⟩
      · linarith only [hc, after]
      · exact glue_eventuallyEq_second_of_le sameAtCut after
  have initialAgreement : glued =ᶠ[𝓝 (0 : ℝ)] Γ :=
    glue_eventuallyEq_first_of_le sameAtCut S.property
  have finalAgreement : glued =ᶠ[𝓝 ((S + T : ℝ≥0) : ℝ)] shifted := by
    apply glue_eventuallyEq_second_of_le sameAtCut
    change (S : ℝ) ≤ (S : ℝ) + (T : ℝ)
    exact le_add_of_nonneg_right T.property
  have shiftAtFinal : Tendsto (fun s : ℝ => -(S : ℝ) + s)
      (𝓝 ((S + T : ℝ≥0) : ℝ)) (𝓝 (T : ℝ)) := by
    simpa only [NNReal.coe_add, neg_add_cancel_left] using
      (show ContinuousAt (fun s : ℝ => -(S : ℝ) + s)
        ((S + T : ℝ≥0) : ℝ) by fun_prop).tendsto
  have shiftedTerminal : shifted =ᶠ[𝓝 ((S + T : ℝ≥0) : ℝ)]
      (fun s => configurationFreeTransport (s - ((S + T : ℝ≥0) : ℝ)) V) := by
    have transport := secondTerminalGerm.comp_tendsto shiftAtFinal
    filter_upwards [transport] with s hs
    have source : Δ (-(S : ℝ) + s) =
        configurationFreeTransport (-(S : ℝ) + s - (T : ℝ)) V := hs
    change Δ (-(S : ℝ) + s) =
      configurationFreeTransport (s - ((S + T : ℝ≥0) : ℝ)) V
    rw [source]
    congr 1
    simp only [NNReal.coe_add]
    ring
  refine ⟨glued, a, e + (S : ℝ), ha, ?_, combinedOriginal, ?_, ?_,
    initialAgreement.trans firstInitialGerm, finalAgreement.trans shiftedTerminal⟩
  · change (S : ℝ) + (T : ℝ) < e + (S : ℝ)
    linarith only [hTe]
  · exact initialAgreement.eq_of_nhds.trans firstInitial
  · have elapsed : -(S : ℝ) + ((S + T : ℝ≥0) : ℝ) = (T : ℝ) := by
      simp only [NNReal.coe_add, neg_add_cancel_left]
    exact finalAgreement.eq_of_nhds.trans (by
      change Δ (-(S : ℝ) + ((S + T : ℝ≥0) : ℝ)) = V
      rw [elapsed]
      exact secondTerminal)

/-- A genuine primitive block constructs the finite-window realization
predicate; the predicate is not supplied as a source premise. -/
theorem OriginalChronologyBlock.finiteWindowRealization
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (block : OriginalChronologyBlock N)
    {Z : Boltzmann.Configuration d N} (member : Z ∈ block.domain ε) :
    OriginalFiniteWindowRealization ε block.duration Z (block.endpoint ε Z) :=
  block.exists_localRealization hε member

/-- Every nonempty word in its actual recursive geometric domain has a
constructed literal local original trajectory around the entire closed
sum-duration window, with the exact recursively composed endpoint and
both free endpoint germs. No global original or word-realization premise
is assumed. Nonemptiness prevents misreading the unrestricted empty-word
domain as a physically admissible zero-horizon carrier. -/
theorem originalChronologyWord_finiteWindowRealization
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (word : List (OriginalChronologyBlock N))
    (nonempty : word ≠ []) {Z : Boltzmann.Configuration d N}
    (member : Z ∈ originalChronologyWordDomain ε word) :
    OriginalFiniteWindowRealization ε (originalChronologyWordDuration word) Z
      (originalChronologyWordEndpoint ε word Z) := by
  induction word generalizing Z with
  | nil => exact False.elim (nonempty rfl)
  | cons block tail ih =>
      have first := block.finiteWindowRealization hε member.1
      by_cases tailEmpty : tail = []
      · subst tail
        simpa only [originalChronologyWordDuration, originalChronologyWordEndpoint,
          add_zero, id_eq] using first
      · exact first.concat (ih tailEmpty member.2)

end Boltzmann.HardSphere
