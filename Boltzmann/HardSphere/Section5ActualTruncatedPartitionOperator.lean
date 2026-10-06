module

public import Boltzmann.HardSphere.Section5TopologicalNormalizedPartition
public import Boltzmann.HardSphere.AlexanderModifiedNullImages
public import Boltzmann.HardSphere.AlexanderModifiedFiniteFibers

/-!
# The actual body partition inside the original truncated transfer operator

Use the already proved actual input partition, then remove its null bad
set from EVERY output fiber using the existing null-image theorem for the
SAME Alexander representative. Existing finite modified-flow fibers give
joint absolute summability and justify the class/preimage interchange.
One output conull set works before ALL densities. No total dynamics
certificate, finite class enumeration or operator-partition premise occurs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

private theorem finite_fiber_partition {Index Fiber : Type*} [Finite Fiber]
    (event : Index → Fiber → Prop) (unique : ∀ point, ∃! index, event index point)
    (density : Fiber → ℝ) :
    Summable (fun index => ∑' point, if event index point then |density point| else 0) ∧
    Summable (fun index => ∑' point, if event index point then density point else 0) ∧
    (∑' point, density point) = ∑' index, ∑' point, if event index point then density point else 0 := by
  let chosen : Fiber → Index := fun point => Classical.choose (unique point)
  have active (point : Fiber) : event (chosen point) point := (Classical.choose_spec (unique point)).1
  have only (point : Fiber) (index : Index) (present : event index point) : index = chosen point :=
    (Classical.choose_spec (unique point)).2 index present
  have supported (value : Fiber → ℝ) :
      Function.HasFiniteSupport (fun pair : Index × Fiber => if event pair.1 pair.2 then value pair.2 else 0) := by
    apply (Set.finite_range (fun point : Fiber => (chosen point, point))).subset
    rintro ⟨index, point⟩ nonzero
    have present : event index point := by
      by_contra absent
      exact nonzero (ite_eq_right absent)
    exact ⟨point, Prod.ext (only point index present).symm rfl⟩
  have absolute : Summable (fun pair : Index × Fiber =>
      if event pair.1 pair.2 then |density pair.2| else 0) :=
    summable_of_hasFiniteSupport (supported fun point => |density point|)
  have signed : Summable (fun pair : Index × Fiber =>
      if event pair.1 pair.2 then density pair.2 else 0) :=
    summable_of_hasFiniteSupport (supported density)
  refine ⟨absolute.prod, signed.prod, ?_⟩
  calc
    (∑' point, density point) = ∑' point, ∑' index, if event index point then density point else 0 := by
      apply tsum_congr
      intro point
      symm
      rw [tsum_eq_single (chosen point)]
      · exact ite_eq_left (active point)
      · intro index different
        exact ite_eq_right (fun present => different (only point index present))
    _ = _ := signed.tsum_comm

variable {d N ell Lambda Gamma : ℕ}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The SAME actual truncated transfer operator applied to the genuine
body-event piece of the input density, in the paper's physical coordinates.
The class is the already constructed single-[N]-marking class, not a new
quotient and not a sum over root markings. -/
def actualTruncatedClassOperator
    (moleculeClass : NormalizedPhysicalCClass N ell Lambda Gamma)
    (density : Definition51FullConfiguration d N → ℝ)
    (output : Definition51FullConfiguration d N) : ℝ :=
  phaseFiberSumReal
    ((alexanderModifiedDynamicsRegularRealization hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap tau.1)
    (fun initial => if normalizedPhysicalCClassEvent hd positive tau.1
      ((definition51FullConfigurationEquiv d N).symm initial) moleculeClass
      then density ((definition51FullConfigurationEquiv d N).symm initial) else 0)
    (definition51FullConfigurationEquiv d N output)

/-- The genuine input partition gives a complete actual truncated-operator
decomposition on ONE output conull set before ALL densities. Both the
absolute-density class series and the signed class series are summable.
Null-image control and finite physical preimages are proved inputs, so no
integrability, class-finiteness or interchange assumption is supplied. -/
theorem ae_actualTruncatedOperator_eq_class_sum (capPositive : 1 ≤ Lambda) (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun moleculeClass : NormalizedPhysicalCClass N ell Lambda Gamma =>
          actualTruncatedClassOperator hd positive tau moleculeClass (fun initial => |density initial|) output) ∧
        Summable (fun moleculeClass : NormalizedPhysicalCClass N ell Lambda Gamma =>
          actualTruncatedClassOperator hd positive tau moleculeClass density output) ∧
        phaseFiberSumReal
          ((alexanderModifiedDynamicsRegularRealization hd positive
            (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap tau.1)
          (fun initial => density ((definition51FullConfigurationEquiv d N).symm initial))
          (definition51FullConfigurationEquiv d N output) =
            ∑' moleculeClass : NormalizedPhysicalCClass N ell Lambda Gamma,
              actualTruncatedClassOperator hd positive tau moleculeClass density output := by
  let chart := definition51FullConfigurationMeasurableEquiv d N
  have preserving : MeasurePreserving chart volume volume :=
    measurePreserving_definition51FullConfigurationEquiv d N
  let flow : Configuration d N → Configuration d N := (alexanderModifiedDynamicsRegularRealization hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap tau.1
  let good (initial : Configuration d N) := ∃! moleculeClass : NormalizedPhysicalCClass N ell Lambda Gamma,
    normalizedPhysicalCClassEvent hd positive tau.1 (chart.symm initial) moleculeClass
  have almost : ∀ᵐ initial : Configuration d N ∂volume, good initial :=
    (preserving.symm chart).quasiMeasurePreserving.ae
      (ae_existsUnique_normalizedPhysicalCClass (N := N) (Gamma := Gamma)
        hd positive capPositive tau ellPositive)
  have badNull : volume {initial | ¬ good initial} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [almost] with initial property
    exact not_not_intro property
  have imageNull : volume (flow '' {initial | ¬ good initial}) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) tau.1 badNull
  have native : ∀ᵐ output : Configuration d N ∂volume,
      ∀ initial : {initial // flow initial = output}, good initial.1 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
    intro initial
    by_contra absent
    exact outside ⟨initial.1, absent, initial.2⟩
  filter_upwards [preserving.quasiMeasurePreserving.ae native] with output allGood
  intro density
  letI : Finite {initial // flow initial = chart output} :=
    (finite_fiber_alexanderModifiedFlow hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) tau.1 (chart output)).to_subtype
  exact finite_fiber_partition
    (fun moleculeClass (initial : {initial // flow initial = chart output}) =>
      normalizedPhysicalCClassEvent hd positive tau.1 (chart.symm initial.1) moleculeClass)
    allGood (fun initial => density (chart.symm initial.1))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
