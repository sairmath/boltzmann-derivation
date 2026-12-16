module

public import Boltzmann.HardSphere.AlexanderQuotientConull
public import Boltzmann.HardSphere.AlexanderOriginalRealTimeVolume

/-!
# Actual physical volume transport through the ordinary representative carrier

The map on the actual ordinary subtype is the existing all-real-time
physical core action, with the same stationary complement convention as
the existing ambient representative. Its underlying configuration is
exactly that ambient map, not merely an almost-everywhere chosen version.
Ordinary membership of every core image follows from its actual original
trajectory; the stationary complement stays in the source subtype.

The already proved inclusion embedding sends ordinary volume to exactly
the existing nonoverlap volume. Its injectivity on measures and the
literal configuration intertwining transfer actual AE measurability and
pushforward equality. No ordinary-flow volume certificate, measurable
inverse or collision count is assumed. The complement remains explicitly
uncertified as physical, including outgoing representatives there.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set MeasureTheory

/-- The actual ambient core flow lifted to ordinary representatives,
with its same stationary complement. Genuine original laws give ordinary
membership of every core image; no global realization is supplied by a caller. -/
def alexanderOrdinaryRealTimeFlow
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (z : AlexanderOrdinaryConfiguration d N ε) : AlexanderOrdinaryConfiguration d N ε := by
  classical
  exact if member : z.1.1 ∈ alexanderOriginalInvariantCarrier d N ε then
    (alexanderInvariantCoreIncomingConfiguration hε
      (alexanderOriginalRealTimeEquiv hε t ⟨z.1.1, member⟩)).1 else z

/-- Forgetting the actual ordinary subtype gives exactly the existing
ambient real-time representative at every point, with no null modification. -/
theorem coe_alexanderOrdinaryRealTimeFlow
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (z : AlexanderOrdinaryConfiguration d N ε) :
    (alexanderOrdinaryRealTimeFlow hε t z).1.1 =
      alexanderOriginalRealTimeFlow hε t z.1.1 := by
  classical
  by_cases member : z.1.1 ∈ alexanderOriginalInvariantCarrier d N ε
  · simp only [alexanderOrdinaryRealTimeFlow, alexanderOriginalRealTimeFlow, dite_eq_left member]
    rfl
  · simp only [alexanderOrdinaryRealTimeFlow, alexanderOriginalRealTimeFlow, dite_eq_right member]

/-- The same actual ordinary map is AE measurable and preserves its
literal ordinary volume at every real time. The proof transfers the
existing physical volume law through the proved actual inclusion embedding. -/
theorem aemeasurable_map_alexanderOrdinaryRealTimeFlow
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ) :
    AEMeasurable (alexanderOrdinaryRealTimeFlow (d := d) (N := N) hε t)
        (alexanderOrdinaryVolume d N ε) ∧
      Measure.map (alexanderOrdinaryRealTimeFlow hε t) (alexanderOrdinaryVolume d N ε) =
        alexanderOrdinaryVolume d N ε := by
  let inclusion : AlexanderOrdinaryConfiguration d N ε → Boltzmann.Configuration d N :=
    fun z => z.1.1
  let Ω := alexanderOrdinaryRealTimeFlow (d := d) (N := N) hε t
  let F := alexanderOriginalRealTimeFlow (d := d) (N := N) hε t
  let μ := (volume : Measure (Boltzmann.Configuration d N)).restrict
    (Boltzmann.nonoverlapSet d N ε)
  let ν := alexanderOrdinaryVolume d N ε
  have embedding : MeasurableEmbedding inclusion :=
    measurableEmbedding_alexanderOrdinaryAmbient ε
  have physical : MeasurePreserving inclusion ν μ :=
    measurePreserving_alexanderOrdinaryAmbient hd hε
  have source : AEMeasurable F μ ∧ Measure.map F μ = μ :=
    aemeasurable_map_alexanderOriginalRealTimeFlow hd hε t
  have intertwines : inclusion ∘ Ω = F ∘ inclusion := by
    funext z
    exact coe_alexanderOrdinaryRealTimeFlow hε t z
  have measurable : AEMeasurable Ω ν := by
    apply embedding.aemeasurable_comp_iff.mp
    rw [intertwines]
    exact (physical.aemeasurable_comp_iff embedding).mpr source.1
  refine ⟨measurable, ?_⟩
  apply embedding.map_injective
  calc
    Measure.map inclusion (Measure.map Ω ν) = Measure.map (inclusion ∘ Ω) ν :=
      AEMeasurable.map_map_of_aemeasurable embedding.measurable.aemeasurable measurable
    _ = Measure.map (F ∘ inclusion) ν := by rw [intertwines]
    _ = Measure.map F (Measure.map inclusion ν) := by
      apply (AEMeasurable.map_map_of_aemeasurable ?_ physical.measurable.aemeasurable).symm
      rw [physical.map_eq]
      exact source.1
    _ = μ := by rw [physical.map_eq, source.2]
    _ = Measure.map inclusion ν := physical.map_eq.symm

end Boltzmann.HardSphere
