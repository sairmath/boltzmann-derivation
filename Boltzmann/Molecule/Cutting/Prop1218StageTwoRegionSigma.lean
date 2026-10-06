module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionBondCensus
public import Boltzmann.Molecule.Cutting.Option1Run
public import Boltzmann.Molecule.Cutting.Prop1217

/-!
# A region potential on the actual whole-state execution

The measurement carrier is a subset of the current whole state. Its
potential counts whole-state degrees and the actual intact bonds with both
endpoints in that carrier. The forest bond-loss estimate makes this
potential nonincreasing when a surviving carrier atom of degree three is
cut. No replacement execution or restored exterior state is used.

A connected entry carrier with exactly two degree-three atoms, and all
other degrees four, has potential at most minus one. The final theorem
telescopes the single-cut inequality along the literal steps of an
original partial Run. Its degree-three branch hypothesis is intended to be
produced from the source's negative pair tests by the quantitative caller.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Whole-state degrees, less three per measured atom and one per actual
intact internal bond. All subtraction takes place in the integers. -/
noncomputable def proposition1218StageTwoRegionSigma (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (T X : Finset M.Atom) : ℤ :=
  (∑ a ∈ X, (M.degreeIn T a : ℤ)) - 3 * (X.card : ℤ) -
    (M.proposition1218StageTwoRegionBonds hbond T X).card

/-- An empty measurement carrier has zero potential in every whole state. -/
theorem p1218_regionSigma_empty (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (T : Finset M.Atom) :
    M.proposition1218StageTwoRegionSigma hbond T ∅ = 0 := by
  classical
  simp [proposition1218StageTwoRegionSigma,
    proposition1218StageTwoRegionBonds, bondsWithin]

/-- Removing one measured atom changes the region potential by at most
three minus its degree in the actual pre-cut whole state. -/
theorem p1218_regionSigma_erase_le
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (hbond : M.BondOrientationWellFormed)
    {T X : Finset M.Atom} {m : M.Atom}
    (hXT : X ⊆ T) (hm : m ∈ X) (forest : M.IsForestIn hbond X) :
    M.proposition1218StageTwoRegionSigma hbond (T.erase m) (X.erase m) ≤
      M.proposition1218StageTwoRegionSigma hbond T X + 3 - M.degreeIn T m := by
  classical
  have pointwise (q : M.Atom) (hq : q ∈ X.erase m) :
      (M.degreeIn (T.erase m) q : ℤ) +
          (M.newlyFixedPortsAt T (T.erase m) q).card = M.degreeIn T q := by
    have current : q ∈ T.erase m := Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hq).1, hXT (Finset.mem_erase.mp hq).2⟩
    exact_mod_cast M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
      (Finset.erase_subset m T) current
  have degrees :
      (∑ q ∈ X.erase m, (M.degreeIn (T.erase m) q : ℤ)) +
          (∑ q ∈ X.erase m, ((M.newlyFixedPortsAt T (T.erase m) q).card : ℤ)) +
          M.degreeIn T m = ∑ q ∈ X, (M.degreeIn T q : ℤ) := by
    have summed := Finset.sum_congr rfl pointwise
    rw [Finset.sum_add_distrib] at summed
    rw [summed]
    exact Finset.sum_erase_add X (fun q => (M.degreeIn T q : ℤ)) hm
  have bonds :
      ((M.proposition1218StageTwoRegionBonds hbond T X).card : ℤ) ≤
        (M.proposition1218StageTwoRegionBonds hbond (T.erase m) (X.erase m)).card +
          ∑ q ∈ X.erase m, ((M.newlyFixedPortsAt T (T.erase m) q).card : ℤ) := by
    exact_mod_cast p1218_regionBonds_erase_card_le hpath hreg hbond hXT hm forest
  have atoms : ((X.erase m).card : ℤ) + 1 = X.card := by
    exact_mod_cast Finset.card_erase_add_one hm
  unfold proposition1218StageTwoRegionSigma
  omega

/-- Exactly two degree-three atoms give a negative entry potential on an
actual connected carrier. Connectivity supplies the bond count internally. -/
theorem p1218_regionSigma_entry_le
    (hbond : M.BondOrientationWellFormed) {S A : Finset M.Atom}
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (degree : ∀ a ∈ A, M.degreeIn S a = 3 ∨ M.degreeIn S a = 4)
    (two : (A.filter fun a => M.degreeIn S a = 3).card = 2) :
    M.proposition1218StageTwoRegionSigma hbond S A ≤ -1 := by
  classical
  have pointwise (a : M.Atom) (ha : a ∈ A) :
      (M.degreeIn S a : ℤ) + (if M.degreeIn S a = 3 then 1 else 0) = 4 := by
    rcases degree a ha with three | four
    · simp [three]
    · simp [four]
  have degrees :
      (∑ a ∈ A, (M.degreeIn S a : ℤ)) +
          ((A.filter fun a => M.degreeIn S a = 3).card : ℤ) = 4 * (A.card : ℤ) := by
    calc
      _ = ∑ a ∈ A, ((M.degreeIn S a : ℤ) +
          (if M.degreeIn S a = 3 then 1 else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_boole]
      _ = ∑ _a ∈ A, (4 : ℤ) := Finset.sum_congr rfl pointwise
      _ = _ := by simp [mul_comm]
  have bonds : (A.card : ℤ) ≤
      (M.proposition1218StageTwoRegionBonds hbond S A).card + 1 := by
    exact_mod_cast p1218_regionBonds_card_of_connected hbond connected
  rw [two] at degrees
  unfold proposition1218StageTwoRegionSigma
  omega

/-- The potential inequality follows the same chronological list and its
displayed whole states. The original carrier is intersected with each
actual remainder, so no endpoint or connectivity condition is propagated
as an assumption. -/
theorem p1218_regionSigma_chain_le
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (hbond : M.BondOrientationWellFormed) {A : Finset M.Atom}
    (forest : M.IsForestIn hbond A)
    (steps : List (Finset M.Atom × Finset M.Atom)) (T : Finset M.Atom)
    (chain : steps.IsChain fun s t => t.1 = s.1 \ s.2)
    (head : ∀ sa ∈ steps.head?, sa.1 = T)
    (three : ∀ sa ∈ steps, ∃ m, m ∈ A ∧ m ∈ sa.1 ∧
      sa.2 = {m} ∧ M.degreeIn sa.1 m = 3) :
    M.proposition1218StageTwoRegionSigma hbond
        (M.proposition1217Remaining T steps) (A ∩ M.proposition1217Remaining T steps) ≤
      M.proposition1218StageTwoRegionSigma hbond T (A ∩ T) := by
  classical
  induction steps generalizing T with
  | nil => exact le_rfl
  | cons sa rest ih =>
      have state : sa.1 = T := head sa (by simp)
      obtain ⟨m, inA, member, singleton, degree⟩ := three sa List.mem_cons_self
      have current : m ∈ T := state ▸ member
      have currentDegree : M.degreeIn T m = 3 := state ▸ degree
      have currentForest : M.IsForestIn hbond (A ∩ T) :=
        M.opt1_isForestIn_of_subset hbond Finset.inter_subset_left forest
      have carrier : (A ∩ T).erase m = A ∩ T.erase m := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_inter]
        tauto
      have single := p1218_regionSigma_erase_le hpath hreg hbond
        Finset.inter_subset_right (Finset.mem_inter.mpr ⟨inA, current⟩) currentForest
      rw [carrier, currentDegree] at single
      have step : M.proposition1218StageTwoRegionSigma hbond (T.erase m) (A ∩ T.erase m) ≤
          M.proposition1218StageTwoRegionSigma hbond T (A ∩ T) := by
        simpa using single
      obtain ⟨link, tailChain⟩ := List.isChain_cons.mp chain
      have tailHead : ∀ sb ∈ rest.head?, sb.1 = T.erase m := by
        intro sb entry
        calc
          sb.1 = sa.1 \ sa.2 := link sb entry
          _ = T.erase m := by rw [state, singleton, Finset.sdiff_singleton_eq_erase]
      have tailThree : ∀ sb ∈ rest, ∃ a, a ∈ A ∧ a ∈ sb.1 ∧
          sb.2 = {a} ∧ M.degreeIn sb.1 a = 3 :=
        fun sb entry => three sb (List.mem_cons_of_mem _ entry)
      have tail := ih (T.erase m) tailChain tailHead tailThree
      change M.proposition1218StageTwoRegionSigma hbond
          (M.proposition1217Remaining (T \ sa.2) rest)
          (A ∩ M.proposition1217Remaining (T \ sa.2) rest) ≤ _
      rw [singleton, Finset.sdiff_singleton_eq_erase]
      exact tail.trans step

/-- Along an original partial Run of actual degree-three singleton cuts in
A, the region potential never increases. The conclusion uses that Run's
own starting state, remainder and recorded steps. -/
theorem p1218_regionSigma_run_le
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (hbond : M.BondOrientationWellFormed) {A : Finset M.Atom}
    (R : M.proposition1217Run) (forest : M.IsForestIn hbond A)
    (three : ∀ sa ∈ R.steps, ∃ m, m ∈ A ∧ m ∈ sa.1 ∧
      sa.2 = {m} ∧ M.degreeIn sa.1 m = 3) :
    M.proposition1218StageTwoRegionSigma hbond R.remaining (A ∩ R.remaining) ≤
      M.proposition1218StageTwoRegionSigma hbond R.start (A ∩ R.start) :=
  p1218_regionSigma_chain_le hpath hreg hbond forest R.steps R.start R.chain R.head three

end Boltzmann.Molecule.RawIncidence
