module

public import Boltzmann.HardSphere.AlexanderFixedTimeNullity

/-!
# Countable fibers of the actual regular-domain modified flow

Each actual trajectory at a fixed observation time is represented by a
finite rational word of the genuine local collision maps and a final
free flight. Every such word is injective on its exact chronological
domain. Therefore the actual flow has countable fibers, including the
stationary exceptional fallback. This does not make the global E-flow
injective, and it does not assert measurable branch selection or the
transfer-operator integral identity for arbitrary governing properties.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open BFK.PhysicalFiniteTrajectory
open scoped NNReal

/-- Actual simultaneous free transport is injective on the entire
Euclidean configuration carrier, for every real elapsed time. -/
theorem configurationFreeTransport_injective {d N : ℕ} (t : ℝ) :
    Function.Injective (configurationFreeTransport (d := d) (N := N) t) := by
  intro Z W h
  funext i
  have he := congrFun h i
  have hv : (Z i).2 = (W i).2 := by
    have hv' := congrArg Prod.snd he
    exact hv'
  apply Prod.ext
  · have hx := congrArg Prod.fst he
    change (Z i).1 + t • (Z i).2 = (W i).1 + t • (W i).2 at hx
    rw [hv] at hx
    exact add_right_cancel hx
  · exact hv

/-- Local injectivity composes on the genuine chronological word domain:
the next domain is tested at the phase state reached by the previous map.
No global extension of a local collision branch is required to be injective. -/
theorem alexanderRationalWordMap_injOn {X Branch : Type*}
    (domain : Branch → ℚ → Set X) (step : Branch → ℚ → X → X)
    (injective : ∀ b q, Set.InjOn (step b q) (domain b q))
    (w : AlexanderRationalWord Branch) :
    Set.InjOn (alexanderRationalWordMap step w) (alexanderRationalWordDomain domain step w) := by
  induction w with
  | nil => exact fun _ _ _ _ h => h
  | cons a w ih =>
      intro x hx y hy he
      exact injective a.1 a.2 hx.1 hy.1 (ih hx.2 hy.2 he)

/-- The real one-collision inverse and free-transport inverse prove
injectivity of every concrete rational word on its actual local domain. -/
theorem alexanderConcreteWord_injOn {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (w : AlexanderRationalWord (AlexanderCollisionChoice N)) :
    Set.InjOn (alexanderRationalWordMap (alexanderConcreteBranch (d := d) ε) w)
      (alexanderRationalWordDomain (alexanderConcreteBranchDomain ε)
        (alexanderConcreteBranch ε) w) := by
  apply alexanderRationalWordMap_injOn
  intro b q
  cases b with
  | none => exact (configurationFreeTransport_injective (q : ℝ)).injOn
  | some p => exact oneCollisionBranch_injOn hε p.1.1 p.1.2 (ne_of_lt p.2)

/-- At each fixed observation time, every fiber of the actual constructed
modified-flow representative is countable. The proof uses the physical
trajectory representation; no branch-cover or injectivity premise is
inserted into the source certificate. The exceptional fallback contributes
at most the target point itself. -/
theorem countable_fiber_alexanderModifiedFlow
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (Pro : ModifiedGoverningProperty d N ε) (t : ℝ≥0)
    (W : Boltzmann.Configuration d N) :
    {Z | (alexanderModifiedDynamicsRegularRealization hd hε Pro).flowMap t Z = W}.Countable := by
  cases N with
  | zero =>
      apply Set.Subsingleton.countable
      intro Z _ Y _
      funext i
      exact Fin.elim0 i
  | succ n =>
      let realization := alexanderModifiedDynamicsRegularRealization hd hε Pro
      let B := fun q : ℚ => fun w : AlexanderRationalWord (AlexanderCollisionChoice (n + 1)) =>
        {Z | Z ∈ alexanderRationalWordDomain (alexanderConcreteBranchDomain ε)
            (alexanderConcreteBranch ε) w ∧
          configurationFreeTransport ((t : ℝ) - (q : ℝ))
            (alexanderRationalWordMap (alexanderConcreteBranch ε) w Z) = W}
      have hB (q : ℚ) (w : AlexanderRationalWord (AlexanderCollisionChoice (n + 1))) :
          (B q w).Countable := by
        apply Set.Subsingleton.countable
        intro Z hZ Y hY
        exact alexanderConcreteWord_injOn hε w hZ.1 hY.1
          (configurationFreeTransport_injective ((t : ℝ) - (q : ℝ)) (hZ.2.trans hY.2.symm))
      apply ((Set.countable_singleton W).union
        (Set.countable_iUnion fun q => Set.countable_iUnion fun w => hB q w)).mono
      intro Z hZ
      by_cases exceptional : Z ∈ realization.exceptional
      · apply Or.inl
        change Z = W
        change realization.flowMap t Z = W at hZ
        simpa only [ModifiedDynamicsRegularRealization.flowMap,
          ModifiedDynamicsRegularRealization.trajectory,
          ModifiedDynamicsRegularRealization.extendTrajectory, dite_eq_left exceptional] using hZ
      · apply Or.inr
        let certificate := realization.certificate Z exceptional
        obtain ⟨p, hp⟩ := certificate.exists_physicalRealization_of_notMem_exceptional
          ⟨0, Nat.zero_lt_succ n⟩ exceptional
        obtain ⟨q, w, _, _, _, _, _, hdomain, hvalue⟩ :=
          p.exists_finiteRationalRepresentation hε t
        have hinitial : p.rawTrajectory 0 = Z := by rw [hp]; exact certificate.initial
        have hflow : realization.flowMap t Z = p.rawTrajectory t := by
          change realization.extendTrajectory (fun initial _ => initial) Z t = _
          rw [realization.extendTrajectory_eq_certificate _ exceptional, hp]
        refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨w, ?_⟩⟩
        refine ⟨by simpa only [hinitial] using hdomain, ?_⟩
        rw [hinitial] at hvalue
        rw [← hvalue, ← hflow]
        exact hZ

end Boltzmann.HardSphere
