module

public import Boltzmann.Molecule.Cutting.ToyTrajectoryIncomingEndpoint
public import Boltzmann.Molecule.Cutting.ToyTrajectoryIntervalPieces
public import Mathlib.Data.Finset.Max

/-!
# Original maximal pieces from an actual ordered collision schedule

Consecutive nonempty free-flight intervals determine actual global maximal
pieces. Actual participating collisions separate those pieces. An actual
window point of an arbitrary original maximal piece identifies its interval
via the least original cut above that point. The resulting equivalence is
built from this specific interval-extension map, not from cardinalities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Filter Topology
open scoped NNReal

/-- Every positive time up to the last of a strictly increasing finite
list of original cuts lies in an actual consecutive left-open/right-closed
interval. The index is the predecessor of the least original cut above it. -/
theorem toy_exists_ordered_cut_interval {k : ℕ} (cuts : Fin (k + 2) → ℝ≥0)
    (hcuts : StrictMono cuts) (hzero : cuts 0 = 0)
    {time : ℝ≥0} (htime : 0 < time) (hupper : time ≤ cuts (Fin.last (k + 1))) :
    ∃ index : Fin (k + 1), time ∈ Set.Ioc (cuts index.castSucc) (cuts index.succ) := by
  classical
  let above := Finset.univ.filter (fun index : Fin (k + 2) => time ≤ cuts index)
  have habove : above.Nonempty :=
    ⟨Fin.last (k + 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hupper⟩⟩
  let next := above.min' habove
  have hnext : time ≤ cuts next := (Finset.mem_filter.mp (above.min'_mem habove)).2
  have hnextPos : 0 < next.val := by
    by_contra hnot
    have heq : next = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [heq, hzero] at hnext
    exact (not_le_of_gt htime) hnext
  let index : Fin (k + 1) := ⟨next.val - 1, by have := next.isLt; omega⟩
  have hsucc : index.succ = next := Fin.ext (by dsimp [index]; omega)
  refine ⟨index, ?_, by simpa only [hsucc] using hnext⟩
  by_contra hnot
  have hmem : index.castSucc ∈ above :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hnot⟩
  have hmin : next ≤ index.castSucc := above.min'_le _ hmem
  have hlt : index.castSucc < next := by rw [← hsucc]; exact Fin.castSucc_lt_succ
  exact (not_le_of_gt (hcuts hlt)) (hcuts.monotone hmin)

private theorem initial_freeFlight_closed
    {d N : ℕ} {gamma : RawTrajectory d N} {particle : Fin N}
    {upper : ℝ≥0} (hupper : 0 < upper)
    (hflight : ParticleFreeFlightOn gamma particle (Set.Ioo 0 upper))
    (hposition : ContinuousAt (trajectoryPosition gamma particle) 0)
    (hvelocity : VelocityContinuousAt gamma particle 0) :
    ParticleFreeFlightOn gamma particle (Set.Ico 0 upper) := by
  obtain ⟨initial, speed, hpositions, hvelocities⟩ := hflight
  have hclosure : (0 : ℝ≥0) ∈ closure (Set.Ioo 0 upper) := by
    rw [closure_Ioo hupper.ne]
    exact ⟨le_rfl, hupper.le⟩
  have hzeroVelocity : trajectoryVelocity gamma particle 0 = speed :=
    hvelocity.continuousWithinAt.eq_const_of_mem_closure hclosure hvelocities
  have haffine : Continuous (fun time : ℝ≥0 => initial + (time : ℝ) • speed) :=
    continuous_const.add (NNReal.continuous_coe.smul continuous_const)
  have hzeroPosition : trajectoryPosition gamma particle 0 = initial + (0 : ℝ) • speed := by
    apply sub_eq_zero.mp
    exact (hposition.sub haffine.continuousAt).continuousWithinAt.eq_const_of_mem_closure
      hclosure (fun time ht => sub_eq_zero.mpr (hpositions ht))
  refine ⟨initial, speed, ?_, ?_⟩
  · intro time htime
    rcases eq_or_lt_of_le htime.1 with hzero | hpositive
    · subst time
      exact hzeroPosition
    · exact hpositions ⟨hpositive, htime.2⟩
  · intro time htime
    rcases eq_or_lt_of_le htime.1 with hzero | hpositive
    · subst time
      exact hzeroVelocity
    · exact hvelocities ⟨hpositive, htime.2⟩

/-- An actual strictly ordered schedule gives an explicit equivalence
between consecutive original gaps and all global maximal pieces of this
particle. Inputs are actual free flight, endpoint regularity, participating
collisions, and actual window coverage; no piece enumeration or output
count is assumed. Each mapped piece retains the original particle and
contains its original open and incoming-closed intervals. Its full global
carrier is not identified with a horizon-truncated interval. -/
theorem toy_exists_maximalPieceEquiv_of_ordered_cuts
    {d N k : ℕ} (gamma : RawTrajectory d N) (epsilon : ℝ) (horizon : ℝ≥0)
    (particle : Fin N) (cuts : Fin (k + 2) → ℝ≥0)
    (hcuts : StrictMono cuts) (hzero : cuts 0 = 0)
    (hlast : cuts (Fin.last (k + 1)) = horizon)
    (hflight : ∀ index : Fin (k + 1), ParticleFreeFlightOn gamma particle
      (Set.Ioo (cuts index.castSucc) (cuts index.succ)))
    (hposition : ∀ index : Fin (k + 1),
      ContinuousAt (trajectoryPosition gamma particle) (cuts index.succ))
    (hvelocity : ∀ index : Fin (k + 1),
      VelocityLeftContinuousAt gamma particle (cuts index.succ))
    (hzeroPosition : ContinuousAt (trajectoryPosition gamma particle) 0)
    (hzeroVelocity : VelocityContinuousAt gamma particle 0)
    (hcollision : ∀ index : Fin (k + 2), 0 < index.val → index.val < k + 1 →
      ParticleParticipatesInCollisionAt epsilon gamma (cuts index) particle)
    (hcoverage : ∀ piece : MaximalTrajectoryLinearPiece gamma horizon,
      piece.1.particle = particle → (piece.1.times ∩ Set.Icc 0 horizon).Nonempty) :
    ∃ correspondence : Fin (k + 1) ≃
        {piece : MaximalTrajectoryLinearPiece gamma horizon // piece.1.particle = particle},
      (∀ index, Set.Ioo (cuts index.castSucc) (cuts index.succ) ⊆
        (correspondence index).1.1.times) ∧
      (∀ index, Set.Ioc (cuts index.castSucc) (cuts index.succ) ⊆
        (correspondence index).1.1.times) ∧
      (0 : ℝ≥0) ∈ (correspondence 0).1.1.times := by
  classical
  have horder (index : Fin (k + 1)) : cuts index.castSucc < cuts index.succ :=
    hcuts (Fin.castSucc_lt_succ)
  have hexists (index : Fin (k + 1)) :=
    toy_exists_unique_maximalTrajectoryLinearPiece_of_Ioo gamma horizon particle
      (cuts index.castSucc) (cuts index.succ) (horder index)
      (by rw [← hlast]; exact hcuts.monotone (Fin.le_last _)) (hflight index)
  let selected (index : Fin (k + 1)) := (hexists index).exists.choose
  have hselected (index : Fin (k + 1)) :
      (selected index).1.particle = particle ∧
      Set.Ioo (cuts index.castSucc) (cuts index.succ) ⊆ (selected index).1.times ∧
      (selected index).1.ApproachesTimeFromSide .top (cuts index.castSucc) ∧
      (selected index).1.ApproachesTimeFromSide .bottom (cuts index.succ) :=
    (hexists index).exists.choose_spec
  have hclosed (index : Fin (k + 1)) :
      Set.Ioc (cuts index.castSucc) (cuts index.succ) ⊆ (selected index).1.times := by
    have hclosedFlight := toy_particleFreeFlightOn_Ioc_of_incoming (horder index)
      (hflight index) (hposition index) (hvelocity index)
    have hflightSelected : ParticleFreeFlightOn gamma (selected index).1.particle
        (Set.Ioc (cuts index.castSucc) (cuts index.succ)) := by
      rw [(hselected index).1]
      exact hclosedFlight
    obtain ⟨time, htime⟩ := Set.nonempty_Ioo.mpr (horder index)
    exact toy_maximalTrajectoryLinearPiece_absorbs_freeFlight (selected index)
      (show (Set.Ioc (cuts index.castSucc) (cuts index.succ)).OrdConnected from inferInstance)
      hflightSelected ((hselected index).2.1 htime) ⟨htime.1, htime.2.le⟩
  have hfirst : (0 : ℝ≥0) ∈ (selected 0).1.times := by
    have hfirstCut : cuts (Fin.castSucc (0 : Fin (k + 1))) = 0 := by simpa using hzero
    have hfirstPos : 0 < cuts (Fin.succ (0 : Fin (k + 1))) := by
      simpa only [hfirstCut] using horder 0
    have hfirstFlight : ParticleFreeFlightOn gamma particle
        (Set.Ioo 0 (cuts (Fin.succ (0 : Fin (k + 1))))) := by
      simpa only [hfirstCut] using hflight 0
    have hinitial := initial_freeFlight_closed hfirstPos hfirstFlight
      hzeroPosition hzeroVelocity
    have hinitialSelected : ParticleFreeFlightOn gamma (selected 0).1.particle
        (Set.Ico 0 (cuts (Fin.succ (0 : Fin (k + 1))))) := by
      rw [(hselected 0).1]
      exact hinitial
    obtain ⟨time, htime⟩ := Set.nonempty_Ioo.mpr (horder 0)
    have hsubset := toy_maximalTrajectoryLinearPiece_absorbs_freeFlight (selected 0)
      (show (Set.Ico 0 (cuts (Fin.succ (0 : Fin (k + 1))))).OrdConnected from inferInstance)
      hinitialSelected ((hselected 0).2.1 htime) ⟨by positivity, htime.2⟩
    exact hsubset ⟨le_rfl, hfirstPos⟩
  have hseparated (first second : Fin (k + 1)) (hlt : first < second) :
      selected first ≠ selected second := by
    intro heq
    obtain ⟨before, hbefore⟩ := Set.nonempty_Ioo.mpr (horder first)
    obtain ⟨after, hafter⟩ := Set.nonempty_Ioo.mpr (horder second)
    have hcutLe : cuts first.succ ≤ cuts second.castSucc :=
      hcuts.monotone (show first.succ ≤ second.castSucc by
        change first.val + 1 ≤ second.val
        exact hlt)
    have hbeforeMem := (hselected first).2.1 hbefore
    have hafterMem : after ∈ (selected first).1.times := by
      rw [heq]
      exact (hselected second).2.1 hafter
    have hnhds : (selected first).1.times ∈ 𝓝 (cuts first.succ) :=
      Filter.mem_of_superset (Ioo_mem_nhds hbefore.2 (hcutLe.trans_lt hafter.1))
        (fun _ ht => (selected first).1.ordConnected.out hbeforeMem hafterMem
          ⟨ht.1.le, ht.2.le⟩)
    apply (selected first).1.not_participates_of_times_mem_nhds hnhds
    rw [(hselected first).1]
    apply hcollision first.succ (by simp)
    have := second.isLt
    change first.val + 1 < k + 1
    omega
  let forward (index : Fin (k + 1)) :
      {piece : MaximalTrajectoryLinearPiece gamma horizon // piece.1.particle = particle} :=
    ⟨selected index, (hselected index).1⟩
  have hinjective : Function.Injective forward := by
    intro first second heq
    have hpieces : selected first = selected second := congrArg Subtype.val heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hseparated first second hlt hpieces
    · exact hseparated second first hgt hpieces.symm
  have hsurjective : Function.Surjective forward := by
    intro piece
    obtain ⟨time, htime, hwindow⟩ := hcoverage piece.1 piece.2
    by_cases htimeZero : time = 0
    · refine ⟨0, Subtype.ext ?_⟩
      exact maximalTrajectoryLinearPiece_eq_of_mem (selected 0) piece.1
        ((hselected 0).1.trans piece.2.symm) hfirst (htimeZero ▸ htime)
    · have hpositive : 0 < time := lt_of_le_of_ne (by positivity) (Ne.symm htimeZero)
      obtain ⟨index, hindex⟩ := toy_exists_ordered_cut_interval cuts hcuts hzero hpositive
        (by simpa only [hlast] using hwindow.2)
      refine ⟨index, Subtype.ext ?_⟩
      exact maximalTrajectoryLinearPiece_eq_of_mem (selected index) piece.1
        ((hselected index).1.trans piece.2.symm) (hclosed index hindex) htime
  exact ⟨Equiv.ofBijective forward ⟨hinjective, hsurjective⟩,
    fun index => (hselected index).2.1, hclosed, hfirst⟩

end Boltzmann.Molecule
