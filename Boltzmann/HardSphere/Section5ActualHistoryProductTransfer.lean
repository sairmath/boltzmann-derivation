module

public import Boltzmann.HardSphere.Section5ActualProductTransferIntegral

/-!
# Actual transfer with frozen history parameters

The original subset chart is lifted by the identity on arbitrary history
coordinates. The existing actual T product theorem then supplies joint L1,
not merely L1 for individual sections. Finite raw-fiber composition extends
this to the original disjoint cluster product. No geometric measurability
or recursive source identification is assumed or asserted here.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section
local instance historyComplementLabelFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

private theorem conjugate_transfer
    {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    (chart : X ≃ᵐ Y) (preserving : MeasurePreserving chart)
    (flow : X → X) (update : Y → Y)
    (conjugate : ∀ initial, chart (flow initial) = update (chart initial))
    (density : X → ℝ)
    (laws : Integrable (phaseFiberSumReal update (fun initial => density (chart.symm initial))) ∧
      (∫ output, phaseFiberSumReal update (fun initial => density (chart.symm initial)) output) =
        ∫ initial, density (chart.symm initial)) :
    Integrable (phaseFiberSumReal flow density) ∧
      (∫ output, phaseFiberSumReal flow density output) = ∫ initial, density initial := by
  have exactSum (output : X) : phaseFiberSumReal flow density output =
      phaseFiberSumReal update (fun initial => density (chart.symm initial)) (chart output) := by
    let fibers : {initial // flow initial = output} ≃ {initial // update initial = chart output} :=
      chart.toEquiv.subtypeEquiv (fun initial => by
        change flow initial = output ↔ update (chart initial) = chart output
        rw [← conjugate initial]
        exact chart.injective.eq_iff.symm)
    rw [phaseFiberSumReal, phaseFiberSumReal, ← fibers.tsum_eq]
    apply tsum_congr
    intro initial
    exact congrArg density (chart.symm_apply_apply initial.1).symm
  refine ⟨(preserving.integrable_comp_of_integrable laws.1).congr
    (Filter.Eventually.of_forall (fun output => (exactSum output).symm)), ?_⟩
  exact (integral_congr_ae (Filter.Eventually.of_forall exactSum)).trans
    ((preserving.integral_comp' _).trans
      (laws.2.trans ((preserving.symm chart).integral_comp' _)))

private theorem lift_conjugate_transfer
    {X Y Z R : Type*} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z] [MeasureSpace R]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)] [SigmaFinite (volume : Measure Z)]
    [SigmaFinite (volume : Measure R)]
    (base : X ≃ᵐ Y × Z) (basePreserving : MeasurePreserving base)
    (flow : X → X) (native : Y → Y)
    (conjugate : ∀ initial, base (flow initial) = (native (base initial).1, (base initial).2))
    (transfer : ∀ rho : Y × (Z × R) → ℝ, Integrable rho →
      Integrable (phaseFiberSumReal (fun initial : Y × (Z × R) => (native initial.1, initial.2)) rho) ∧
        (∫ output, phaseFiberSumReal (fun initial : Y × (Z × R) =>
          (native initial.1, initial.2)) rho output) = ∫ initial, rho initial)
    (density : X × R → ℝ) (inputL1 : Integrable density) :
    Integrable (phaseFiberSumReal (fun initial : X × R => (flow initial.1, initial.2)) density) ∧
      (∫ output, phaseFiberSumReal (fun initial : X × R =>
        (flow initial.1, initial.2)) density output) = ∫ initial, density initial := by
  let chart : X × R ≃ᵐ Y × (Z × R) :=
    (base.prodCongr (MeasurableEquiv.refl R)).trans MeasurableEquiv.prodAssoc
  have preserving : MeasurePreserving chart := volume_preserving_prodAssoc.comp
    (basePreserving.prod (MeasurePreserving.id (volume : Measure R)))
  have laws := transfer (fun initial => density (chart.symm initial))
    ((preserving.symm chart).integrable_comp_of_integrable inputL1)
  apply conjugate_transfer chart preserving _ _ _ density laws
  intro initial
  change ((base (flow initial.1)).1, (base (flow initial.1)).2, initial.2) =
    (native (base initial.1).1, (base initial.1).2, initial.2)
  exact congrArg (fun paired => (paired.1, paired.2, initial.2)) (conjugate initial.1)

/-- The original actual subset update, with arbitrary history coordinates
frozen, transfers every jointly integrable signed density to a jointly
integrable output with the same integral. -/
theorem integrable_integral_actualSubsetHistoryOperator
    {R : Type*} [MeasureSpace R] [SigmaFinite (volume : Measure R)]
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (query : ℝ≥0)
    (density : Definition51FullConfiguration d N × R → ℝ) (inputL1 : Integrable density) :
    let update := fun initial : Definition51FullConfiguration d N × R =>
      (actualSubsetExtendedFlow lambda hd positive Lambda Gamma query initial.1, initial.2)
    Integrable (phaseFiberSumReal update density) ∧
      (∫ output, phaseFiberSumReal update density output) = ∫ initial, density initial := by
  haveI : SigmaFinite (volume : Measure (Definition51ComplementConfiguration d lambda)) :=
    Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d (actualSubsetParticleCount lambda))) :=
    Measure.pi.sigmaFinite _
  apply lift_conjugate_transfer (actualSubsetProductCoordinates (d := d) lambda)
    (actualSubsetProductCoordinates_measurePreserving (d := d) lambda) _ _
    (actualSubsetProductCoordinates_flow lambda hd positive Lambda Gamma query) _ density inputL1
  intro rho integrable
  have laws := section5_actualTruncated_product_transfer_integrable_and_integral
    (Gamma := Gamma) hd positive capPositive query rho integrable
  exact ⟨laws.2.1, laws.2.2.1⟩

private theorem finite_history_fiber {X R : Type*} (flow : X → X)
    (finite : ∀ output, {initial | flow initial = output}.Finite) (output : X × R) :
    {initial : X × R | (flow initial.1, initial.2) = output}.Finite := by
  apply ((finite output.1).image (fun initial => (initial, output.2))).subset
  intro initial member
  have first := congrArg Prod.fst member
  have second := congrArg Prod.snd member
  exact ⟨initial.1, first, Prod.ext rfl second.symm⟩

private theorem list_transfer {X I : Type*} [MeasureSpace X]
    (flows : I → X → X)
    (finite : ∀ index output, {initial | flows index initial = output}.Finite)
    (laws : ∀ index density, Integrable density →
      Integrable (phaseFiberSumReal (flows index) density) ∧
        (∫ output, phaseFiberSumReal (flows index) density output) = ∫ initial, density initial)
    (indices : List I) (density : X → ℝ) (inputL1 : Integrable density) :
    let flow := fun initial => indices.foldr (fun index state => flows index state) initial
    (∀ output, {initial | flow initial = output}.Finite) ∧
      Integrable (phaseFiberSumReal flow density) ∧
        (∫ output, phaseFiberSumReal flow density output) = ∫ initial, density initial := by
  induction indices with
  | nil =>
      refine ⟨fun output => Set.finite_singleton output, ?_⟩
      change Integrable (phaseFiberSumReal id density) ∧
        (∫ output, phaseFiberSumReal id density output) = ∫ initial, density initial
      rw [show phaseFiberSumReal id density = density from funext (phaseFiberSumReal_id density)]
      exact ⟨inputL1, rfl⟩
  | cons index indices ih =>
      let previous := fun initial => indices.foldr (fun index state => flows index state) initial
      have exactOperator : phaseFiberSumReal (fun initial => flows index (previous initial)) density =
          phaseFiberSumReal (flows index) (phaseFiberSumReal previous density) := by
        funext output
        exact phaseFiberSumReal_comp previous (flows index) ih.1 (finite index) density output
      have next := laws index _ ih.2.1
      refine ⟨fun output => (finite index output).preimage' (fun middle _ => ih.1 middle), ?_⟩
      change Integrable (phaseFiberSumReal (fun initial => flows index (previous initial)) density) ∧
        (∫ output, phaseFiberSumReal (fun initial => flows index (previous initial)) density output) =
          ∫ initial, density initial
      rw [exactOperator]
      exact ⟨next.1, next.2.trans ih.2.2⟩

/-- Joint transfer for the SAME ambient cluster-product flow, with any
frozen history factor retained. Only joint input L1 is required. -/
theorem integrable_integral_actualComposedHistoryOperator
    {R : Type*} [MeasureSpace R] [SigmaFinite (volume : Measure R)]
    {d N k : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (subsets : Definition51DisjointParticleSubsets N k)
    (capPositive : 1 ≤ Lambda) (query : ℝ≥0)
    (density : Definition51FullConfiguration d N × R → ℝ) (inputL1 : Integrable density) :
    let update := fun initial : Definition51FullConfiguration d N × R =>
      (ambientComposedPartialFlowMap hd positive Lambda Gamma subsets query initial.1, initial.2)
    Integrable (phaseFiberSumReal update density) ∧
      (∫ output, phaseFiberSumReal update density output) = ∫ initial, density initial := by
  let flows := fun index (initial : Definition51FullConfiguration d N × R) =>
    (actualSubsetExtendedFlow (subsets.subset index) hd positive Lambda Gamma query initial.1, initial.2)
  have finite (index : Fin k) (output : Definition51FullConfiguration d N × R) :
      {initial | flows index initial = output}.Finite :=
    finite_history_fiber _ (fun out => @Set.toFinite _ _
      (actualSubsetExtendedFlow_finite_fiber (subsets.subset index)
        hd positive Lambda Gamma query out)) output
  have laws := list_transfer flows finite
    (fun index rho integrable => integrable_integral_actualSubsetHistoryOperator
      (subsets.subset index) hd positive Lambda Gamma capPositive query rho integrable)
    (Finset.univ.toList : List (Fin k)) density inputL1
  have fold (indices : List (Fin k)) (initial : Definition51FullConfiguration d N × R) :
      indices.foldr (fun index state => flows index state) initial =
        (indices.foldr (fun index state => actualSubsetExtendedFlow (subsets.subset index)
          hd positive Lambda Gamma query state) initial.1, initial.2) := by
    induction indices with
    | nil => rfl
    | cons index indices ih => simp only [List.foldr_cons, ih, flows]
  have equal : (fun initial : Definition51FullConfiguration d N × R =>
      (ambientComposedPartialFlowMap hd positive Lambda Gamma subsets query initial.1, initial.2)) =
      (fun initial => (Finset.univ.toList : List (Fin k)).foldr
        (fun index state => flows index state) initial) := by
    funext initial
    rw [fold, actualComposedPartialFlow_eq_foldr]
  rw [equal]
  exact laws.2

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
