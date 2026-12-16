module

public import Boltzmann.Molecule.Cutting.ToyPolygonParticleEvents
public import Boltzmann.Molecule.Cutting.ToyPolygonPairGroup
public import Boltzmann.Molecule.Cutting.ToyAffinePerturbationOrder

/-!
# Original incident polygon atoms and their chronological event order

Within one native group, an original physical rank meets at most one
parity-correct atom. The two boundary ranks meet only the even groups;
each internal rank meets every group, at its literal right or left
neighboring atom. The actual perturbed times retain the strict order of
the four original groups on one common small perturbation interval.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

/-- One actual physical rank belongs to at most one parity-correct native
atom in a fixed group. This compares the original adjacent-rank maps. -/
theorem toy_polygon_incident_atom_unique (m : ℕ)
    (rank : Fin (2 * m + 2)) (group : Fin 4)
    {first second : Fin (2 * m + 1)}
    (hfirst : first.val % 2 = group.val % 2)
    (hsecond : second.val % 2 = group.val % 2)
    (hrankFirst : rank = first.castSucc ∨ rank = first.succ)
    (hrankSecond : rank = second.castSucc ∨ rank = second.succ) : first = second := by
  apply Fin.ext
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hrankFirst hrankSecond
  omega

/-- Each boundary particle meets precisely the original endpoint atom in
an even group. The last particle is the literal last original physical rank. -/
theorem toy_polygon_boundary_incident_iff (m : ℕ) (group : Fin 4)
    (atom : Fin (2 * m + 1)) :
    ((atom.val % 2 = group.val % 2 ∧
      ((0 : Fin (2 * m + 2)) = atom.castSucc ∨ 0 = atom.succ)) ↔
        atom.val = 0 ∧ group.val % 2 = 0) ∧
    ((atom.val % 2 = group.val % 2 ∧
      (Fin.last (2 * m + 1) = atom.castSucc ∨ Fin.last (2 * m + 1) = atom.succ)) ↔
        atom.val = 2 * m ∧ group.val % 2 = 0) := by
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
  omega

/-- Every internal original physical rank meets exactly one original atom
in each group. The witness is its right atom when the parities agree, and
otherwise its left atom; neither witness is chosen from a cardinality. -/
theorem toy_polygon_internal_incident_existsUnique (m : ℕ)
    (rank : Fin (2 * m + 2)) (hlower : 0 < rank.val) (hupper : rank.val < 2 * m + 1)
    (group : Fin 4) :
    ∃! atom : Fin (2 * m + 1), atom.val % 2 = group.val % 2 ∧
      (rank = atom.castSucc ∨ rank = atom.succ) := by
  by_cases hparity : rank.val % 2 = group.val % 2
  · let atom : Fin (2 * m + 1) := ⟨rank.val, hupper⟩
    have hrank : rank = atom.castSucc := Fin.ext rfl
    refine ⟨atom, ⟨hparity, Or.inl hrank⟩, ?_⟩
    intro other hother
    exact toy_polygon_incident_atom_unique m rank group hother.1 hparity hother.2 (Or.inl hrank)
  · let atom : Fin (2 * m + 1) := ⟨rank.val - 1, by omega⟩
    have hp : atom.val % 2 = group.val % 2 := by dsimp [atom]; omega
    have hrank : rank = atom.succ := by apply Fin.ext; dsimp [atom]; omega
    refine ⟨atom, ⟨hp, Or.inr hrank⟩, ?_⟩
    intro other hother
    exact toy_polygon_incident_atom_unique m rank group hother.1 hp hother.2 (Or.inr hrank)

/-- All original native pair times retain their group order and their
strict original layer windows under one common small quadratic perturbation.
No atom-order reversal or rank reassignment is made. -/
theorem toy_polygon_native_event_group_order (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let time := fun (u : ℝ) (group : Fin 4) (atom : Fin (2 * m + 1)) =>
      toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
        (toyPolygonPairFirst m group atom) (toyPolygonPairSecond m group atom)
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Icc 0 eta,
      (∀ (group : Fin 4) (atom : Fin (2 * m + 1)), atom.val % 2 = group.val % 2 →
        time u group atom ∈ Set.Ioo 0 (2 * tau) ∧
          (time u group atom < tau ↔ group.val < 2) ∧
          (tau < time u group atom ↔ 2 ≤ group.val)) ∧
      (∀ (firstGroup secondGroup : Fin 4) (firstAtom secondAtom : Fin (2 * m + 1)),
        firstAtom.val % 2 = firstGroup.val % 2 →
        secondAtom.val % 2 = secondGroup.val % 2 → firstGroup < secondGroup →
        time u firstGroup firstAtom < time u secondGroup secondAtom) := by
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let time := fun (u : ℝ) (group : Fin 4) (atom : Fin (2 * m + 1)) =>
    toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
      (toyPolygonPairFirst m group atom) (toyPolygonPairSecond m group atom)
  obtain ⟨orderBound, horderBound, horder⟩ :=
    toyAffineCrossingTime_quadratic_order_stability X V 0 (2 * tau)
  obtain ⟨windowBound, hwindowBound, hwindow⟩ := toy_polygon_quadratic_window_stability m hm tau htau
  refine ⟨min orderBound windowBound, lt_min horderBound hwindowBound, ?_⟩
  intro u hu
  have huOrder : u ∈ Set.Icc 0 orderBound := ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  have huWindow : u ∈ Set.Icc 0 windowBound := ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
  constructor
  · intro group atom hparity
    have htime := toyPolygonPair_crossingTime_eq_group m hm tau htau group atom hparity
    have hlocation := toy_polygon_group_time_layer m hm tau htau group
    have hpositive := (toy_polygon_group_time_mem_Ioo m hm tau htau group).1
    have hfinal := (toy_polygon_group_time_mem_Ioo m hm tau htau group).2
    have hwindowPair := hwindow u huWindow (toyPolygonPairFirst m group atom)
      (toyPolygonPairSecond m group atom) (toyPolygonPair_ne m group atom hparity)
    change toyAffineCrossingTime X V _ _ = _ at htime
    change time u group atom ∈ Set.Ioo 0 (2 * tau) ∧
      (time u group atom < tau ↔ group.val < 2) ∧
      (tau < time u group atom ↔ 2 ≤ group.val)
    by_cases hg : group.val < 2
    · have hnew : time u group atom ∈ Set.Ioo 0 tau := hwindowPair.2.1.mpr (by
        rw [htime]
        exact ⟨hpositive, hlocation.1.mpr hg⟩)
      exact ⟨⟨hnew.1, hnew.2.trans (by linarith)⟩,
        iff_of_true hnew.2 hg, iff_of_false (not_lt_of_ge hnew.2.le) (by omega)⟩
    · have hg' : 2 ≤ group.val := by omega
      have hnew : time u group atom ∈ Set.Ioo tau (2 * tau) := hwindowPair.2.2.mpr (by
        rw [htime]
        exact ⟨hlocation.2.mpr hg', hfinal⟩)
      exact ⟨⟨htau.trans hnew.1, hnew.2⟩,
        iff_of_false (not_lt_of_ge hnew.1.le) hg, iff_of_true hnew.1 hg'⟩
  · intro firstGroup secondGroup firstAtom secondAtom hfirst hsecond hgroups
    apply (horder u huOrder).1
    rw [toyPolygonPair_crossingTime_eq_group m hm tau htau firstGroup firstAtom hfirst,
      toyPolygonPair_crossingTime_eq_group m hm tau htau secondGroup secondAtom hsecond]
    exact toy_polygon_group_times_strictMono m hm tau htau hgroups

/-- Consecutive incident native events bound a nonempty original open
free-flight interval for this physical rank. Consecutive groups apply to
internal ranks; the two boundary ranks use their literal even groups zero
and two. The supplied nonnegative endpoints equal the actual pair times.
No absence of events, relative rank identity or chronological order is
assumed as a trajectory property. -/
theorem toy_polygon_particle_freeFlight_between_incident_events
    (m : ℕ) (hm : 2 ≤ m) (tau : ℝ) (htau : 0 < tau) :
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
      ∀ (rank : Fin (2 * m + 2)) (firstGroup secondGroup : Fin 4)
        (firstAtom secondAtom : Fin (2 * m + 1)),
        firstAtom.val % 2 = firstGroup.val % 2 →
        secondAtom.val % 2 = secondGroup.val % 2 →
        (rank = firstAtom.castSucc ∨ rank = firstAtom.succ) →
        (rank = secondAtom.castSucc ∨ rank = secondAtom.succ) →
        (firstGroup.val + 1 = secondGroup.val ∨
          ((rank = 0 ∨ rank = Fin.last (2 * m + 1)) ∧ firstGroup = 0 ∧ secondGroup = 2)) →
      ∀ left right : ℝ≥0,
        (left : ℝ) = time u firstGroup firstAtom →
        (right : ℝ) = time u secondGroup secondAtom →
        left < right ∧ (Set.Ioo left right).Nonempty ∧
          ParticleFreeFlightOn
            (toySortedRodTrajectory direction epsilon (fun label => X label + u * V label ^ 2) V)
            rank (Set.Ioo left right) := by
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
  intro u hu d direction hunit epsilon hepsilon rank firstGroup secondGroup firstAtom secondAtom
    hfirst hsecond hrankFirst hrankSecond hgap left right hleft hright
  have huOrder : u ∈ Set.Icc 0 orderBound := ⟨hu.1.le, hu.2.trans (min_le_left _ _)⟩
  have huFlight : u ∈ Set.Ioc 0 flightBound := ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
  obtain ⟨hlocation, hchronological⟩ := horder u huOrder
  have hgroups : firstGroup < secondGroup := by
    rcases hgap with hgap | ⟨_, rfl, rfl⟩
    · change firstGroup.val < secondGroup.val
      omega
    · decide
  have hstrict : left < right := by
    change (left : ℝ) < (right : ℝ)
    rw [hleft, hright]
    exact hchronological firstGroup secondGroup firstAtom secondAtom hfirst hsecond hgroups
  refine ⟨hstrict, Set.nonempty_Ioo.mpr hstrict, ?_⟩
  apply hflight u huFlight d direction hunit epsilon hepsilon rank (Set.Ioo left right)
    isPreconnected_Ioo
  · intro point hpoint
    have hfinal := (hlocation secondGroup secondAtom hsecond).1.2
    change (0 : ℝ≥0) ≤ point ∧ (point : ℝ) ≤ 2 * tau
    refine ⟨by positivity, ?_⟩
    have hpointRight : (point : ℝ) < right := hpoint.2
    rw [hright] at hpointRight
    exact (hpointRight.trans hfinal).le
  · intro index hparity hrank point hpoint hevent
    change (point : ℝ) = time u index.1 index.2 at hevent
    have hpointLeft : (left : ℝ) < point := hpoint.1
    have hpointRight : (point : ℝ) < right := hpoint.2
    rw [hleft, hevent] at hpointLeft
    rw [hright, hevent] at hpointRight
    have hafter : firstGroup < index.1 := by
      by_contra hnot
      rcases lt_or_eq_of_le (le_of_not_gt hnot) with hbefore | heq
      · exact (not_lt_of_ge (hchronological index.1 firstGroup index.2 firstAtom
          hparity hfirst hbefore).le) hpointLeft
      · have hatom : index.2 = firstAtom :=
          toy_polygon_incident_atom_unique m rank firstGroup (by simpa only [heq] using hparity)
            hfirst hrank hrankFirst
        rw [heq, hatom] at hpointLeft
        exact lt_irrefl _ hpointLeft
    have hbefore : index.1 < secondGroup := by
      by_contra hnot
      rcases lt_or_eq_of_le (le_of_not_gt hnot) with hafter | heq
      · exact (not_lt_of_ge (hchronological secondGroup index.1 secondAtom index.2
          hsecond hparity hafter).le) hpointRight
      · have hatom : index.2 = secondAtom :=
          toy_polygon_incident_atom_unique m rank secondGroup (by simpa only [heq] using hparity)
            hsecond hrank hrankSecond
        rw [heq, hatom] at hpointRight
        exact lt_irrefl _ hpointRight
    rcases hgap with hgap | ⟨hboundary, hfirstGroup, hsecondGroup⟩
    · change firstGroup.val < index.1.val at hafter
      change index.1.val < secondGroup.val at hbefore
      omega
    · have heven : index.1.val % 2 = 0 := by
        rcases hboundary with hzero | hlast
        · exact ((toy_polygon_boundary_incident_iff m index.1 index.2).1.mp
            ⟨hparity, by simpa only [hzero] using hrank⟩).2
        · exact ((toy_polygon_boundary_incident_iff m index.1 index.2).2.mp
            ⟨hparity, by simpa only [hlast] using hrank⟩).2
      rw [hfirstGroup] at hafter
      rw [hsecondGroup] at hbefore
      change 0 < index.1.val at hafter
      change index.1.val < 2 at hbefore
      omega

end Boltzmann.Molecule
