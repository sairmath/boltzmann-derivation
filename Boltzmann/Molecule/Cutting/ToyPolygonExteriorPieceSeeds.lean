module

public import Boltzmann.Molecule.Cutting.ToyPolygonParticleEventOrder

/-!
# Original exterior free-flight seeds of each polygon particle

The original group-zero incident event is the first event of each physical
rank. Its last event is in group three for internal ranks and group two for
the two boundary ranks. Complete original event classification and strict
group order give nonempty open free-flight intervals up to those endpoints.

These are actual seeds inside the closed physical horizon. Their global
maximal extensions, the horizon endpoint germs and incoming closed right
endpoints are separate statements; the time carriers here are not asserted
to be maximal or substituted for the original global maximal pieces.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

/-- Before its actual native group-zero event, the original physical rank
has a nonempty open free-flight interval beginning at time zero. No event
absence or chronological-minimum hypothesis is supplied. -/
theorem toy_polygon_initial_piece_seed (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let time := fun (u : ℝ) (group : Fin 4) (atom : Fin (2 * m + 1)) =>
      toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
        (toyPolygonPairFirst m group atom) (toyPolygonPairSecond m group atom)
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta,
      ∀ (d : ℕ) (direction : Velocity d), ‖direction‖ = 1 →
      ∀ epsilon : ℝ, 0 < epsilon →
      ∀ (rank : Fin (2 * m + 2)) (firstAtom : Fin (2 * m + 1)), firstAtom.val % 2 = 0 →
        (rank = firstAtom.castSucc ∨ rank = firstAtom.succ) →
      ∀ first : ℝ≥0, (first : ℝ) = time u 0 firstAtom →
        0 < first ∧ (Set.Ioo 0 first).Nonempty ∧
          ParticleFreeFlightOn
            (toySortedRodTrajectory direction epsilon (fun label => X label + u * V label ^ 2) V)
            rank (Set.Ioo 0 first) := by
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let time := fun (u : ℝ) (group : Fin 4) (atom : Fin (2 * m + 1)) =>
    toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
      (toyPolygonPairFirst m group atom) (toyPolygonPairSecond m group atom)
  obtain ⟨orderBound, horderBound, horder⟩ := toy_polygon_native_event_group_order m hm tau htau
  obtain ⟨flightBound, hflightBound, hflight⟩ :=
    toy_polygon_particle_freeFlight_of_avoids_events m hm tau htau
  refine ⟨min orderBound flightBound, lt_min horderBound hflightBound, ?_⟩
  intro u hu d direction hunit epsilon hepsilon rank firstAtom hfirstParity hrank first hfirst
  have huOrder : u ∈ Set.Icc 0 orderBound := ⟨hu.1.le, hu.2.trans (min_le_left _ _)⟩
  have huFlight : u ∈ Set.Ioc 0 flightBound := ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
  obtain ⟨hlocation, hchronological⟩ := horder u huOrder
  have hpositive : 0 < first := by
    change (0 : ℝ) < (first : ℝ)
    rw [hfirst]
    exact (hlocation 0 firstAtom hfirstParity).1.1
  refine ⟨hpositive, Set.nonempty_Ioo.mpr hpositive, ?_⟩
  apply hflight u huFlight d direction hunit epsilon hepsilon rank (Set.Ioo 0 first)
    isPreconnected_Ioo
  · intro point hpoint
    change (0 : ℝ≥0) ≤ point ∧ (point : ℝ) ≤ 2 * tau
    refine ⟨by positivity, ?_⟩
    have hlt : (point : ℝ) < first := hpoint.2
    rw [hfirst] at hlt
    exact (hlt.trans (hlocation 0 firstAtom hfirstParity).1.2).le
  · intro index hparity hrankIndex point hpoint hevent
    change (point : ℝ) = time u index.1 index.2 at hevent
    have hlt : (point : ℝ) < first := hpoint.2
    rw [hevent, hfirst] at hlt
    by_cases hzero : index.1 = 0
    · have hatom : index.2 = firstAtom :=
        toy_polygon_incident_atom_unique m rank 0 (by simpa only [hzero] using hparity)
          hfirstParity hrankIndex hrank
      rw [hzero, hatom] at hlt
      exact lt_irrefl _ hlt
    · have hgroup : (0 : Fin 4) < index.1 := by
        have : index.1.val ≠ 0 := fun h => hzero (Fin.ext h)
        change 0 < index.1.val
        omega
      exact (not_lt_of_ge (hchronological 0 index.1 firstAtom index.2
        hfirstParity hparity hgroup).le) hlt

/-- After its actual final native event, the original physical rank has
a nonempty open free-flight interval ending at the original horizon.
Group three is final for internal ranks; boundary ranks use group two.
No absence of events or chronological-maximum hypothesis is supplied. -/
theorem toy_polygon_terminal_piece_seed (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let time := fun (u : ℝ) (group : Fin 4) (atom : Fin (2 * m + 1)) =>
      toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
        (toyPolygonPairFirst m group atom) (toyPolygonPairSecond m group atom)
    let horizon : ℝ≥0 := ⟨2 * tau, by positivity⟩
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta,
      ∀ (d : ℕ) (direction : Velocity d), ‖direction‖ = 1 →
      ∀ epsilon : ℝ, 0 < epsilon →
      ∀ (rank : Fin (2 * m + 2)) (lastGroup : Fin 4) (lastAtom : Fin (2 * m + 1)),
        lastAtom.val % 2 = lastGroup.val % 2 →
        (rank = lastAtom.castSucc ∨ rank = lastAtom.succ) →
        (lastGroup = 3 ∨ ((rank = 0 ∨ rank = Fin.last (2 * m + 1)) ∧ lastGroup = 2)) →
      ∀ last : ℝ≥0, (last : ℝ) = time u lastGroup lastAtom →
        last < horizon ∧ (Set.Ioo last horizon).Nonempty ∧
          ParticleFreeFlightOn
            (toySortedRodTrajectory direction epsilon (fun label => X label + u * V label ^ 2) V)
            rank (Set.Ioo last horizon) := by
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let time := fun (u : ℝ) (group : Fin 4) (atom : Fin (2 * m + 1)) =>
    toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
      (toyPolygonPairFirst m group atom) (toyPolygonPairSecond m group atom)
  let horizon : ℝ≥0 := ⟨2 * tau, by positivity⟩
  obtain ⟨orderBound, horderBound, horder⟩ := toy_polygon_native_event_group_order m hm tau htau
  obtain ⟨flightBound, hflightBound, hflight⟩ :=
    toy_polygon_particle_freeFlight_of_avoids_events m hm tau htau
  refine ⟨min orderBound flightBound, lt_min horderBound hflightBound, ?_⟩
  intro u hu d direction hunit epsilon hepsilon rank lastGroup lastAtom hlastParity hrank
    hfinalGroup last hlast
  have huOrder : u ∈ Set.Icc 0 orderBound := ⟨hu.1.le, hu.2.trans (min_le_left _ _)⟩
  have huFlight : u ∈ Set.Ioc 0 flightBound := ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
  obtain ⟨hlocation, hchronological⟩ := horder u huOrder
  have hterminal : last < horizon := by
    change (last : ℝ) < 2 * tau
    rw [hlast]
    exact (hlocation lastGroup lastAtom hlastParity).1.2
  refine ⟨hterminal, Set.nonempty_Ioo.mpr hterminal, ?_⟩
  apply hflight u huFlight d direction hunit epsilon hepsilon rank (Set.Ioo last horizon)
    isPreconnected_Ioo
  · intro point hpoint
    exact ⟨by positivity, hpoint.2.le⟩
  · intro index hparity hrankIndex point hpoint hevent
    change (point : ℝ) = time u index.1 index.2 at hevent
    have hlt : (last : ℝ) < point := hpoint.1
    rw [hlast, hevent] at hlt
    have hgroupLe : index.1 ≤ lastGroup := by
      rcases hfinalGroup with hthree | ⟨hboundary, htwo⟩
      · rw [hthree]
        change index.1.val ≤ 3
        omega
      · have heven : index.1.val % 2 = 0 := by
          rcases hboundary with hzero | hlastRank
          · exact ((toy_polygon_boundary_incident_iff m index.1 index.2).1.mp
              ⟨hparity, by simpa only [hzero] using hrankIndex⟩).2
          · exact ((toy_polygon_boundary_incident_iff m index.1 index.2).2.mp
              ⟨hparity, by simpa only [hlastRank] using hrankIndex⟩).2
        rw [htwo]
        change index.1.val ≤ 2
        omega
    rcases lt_or_eq_of_le hgroupLe with hbefore | heq
    · exact (not_lt_of_ge (hchronological index.1 lastGroup index.2 lastAtom
        hparity hlastParity hbefore).le) hlt
    · have hatom : index.2 = lastAtom :=
        toy_polygon_incident_atom_unique m rank lastGroup (by simpa only [heq] using hparity)
          hlastParity hrankIndex hrank
      rw [heq, hatom] at hlt
      exact lt_irrefl _ hlt

end Boltzmann.Molecule
