module

public import Boltzmann.HardSphere.Definition514ArbitraryInputTransportComposition
public import Mathlib.Data.List.Pi

/-!
# Full ordered component transport on arbitrary inputs

The actual paper component order includes every single slot and the residual
slot exactly once. The existing signed associated transports are lifted on
their actual disjoint coordinate blocks. On an arbitrary ambient input their
ordered composition is one sum over the genuine dependent family of local
raw flow fibers. Every reduction indicator and overlap sign is retained, and
the ambient input is evaluated after the literal ordered block replacements.

The proof derives finite raw fibers from the existing universal-summability
fields, then uses finite Fubini and an explicit dependent list-fiber
equivalence. No extra convergence assumption, separability of the input or
commutation of local operators is used. Both the existing one-based and
original normalized ambient carriers are treated through their exact chart.
This is the full finite-component local transport composition, not an
identification with an ambient associated or Penrose operator. The latter
still requires the actual ambient flow and reduction-factorization bridges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal BigOperators

noncomputable section

private def listPiConsEquiv {Index : Type*} {Fiber : Index → Type*}
    (first : Index) (rest : List Index) (absent : first ∉ rest) :
    ((i : Index) → i ∈ first :: rest → Fiber i) ≃
      Fiber first × ((i : Index) → i ∈ rest → Fiber i) where
  toFun inputs := (List.Pi.head inputs, List.Pi.tail inputs)
  invFun pair := List.Pi.cons first rest pair.1 pair.2
  left_inv inputs := List.Pi.cons_eta inputs
  right_inv pair := by
    apply Prod.ext
    · simp [List.Pi.head, List.Pi.cons_def]
    · funext i membership
      have distinct : i ≠ first := by
        intro equality
        subst i
        exact absent membership
      simp [List.Pi.tail, List.Pi.cons_def, distinct]

private def listPiCompleteEquiv {Index : Type*} {Fiber : Index → Type*}
    (parts : List Index) (complete : ∀ i, i ∈ parts) :
    ((i : Index) → i ∈ parts → Fiber i) ≃ ((i : Index) → Fiber i) where
  toFun inputs i := inputs i (complete i)
  invFun inputs i _ := inputs i
  left_inv inputs := by
    funext i membership
    rfl
  right_inv inputs := rfl

private def orderedReplacement {Index Ambient : Type*} {Fiber : Index → Type*}
    (replace : (i : Index) → Fiber i → Ambient → Ambient) :
    (parts : List Index) → ((i : Index) → i ∈ parts → Fiber i) → Ambient → Ambient
  | [], _, z => z
  | first :: rest, inputs, z =>
      orderedReplacement replace rest (List.Pi.tail inputs)
        (replace first (List.Pi.head inputs) z)

private def orderedWeight {Index : Type*} {Fiber : Index → Type*}
    (weight : (i : Index) → Fiber i → ℝ) :
    (parts : List Index) → ((i : Index) → i ∈ parts → Fiber i) → ℝ
  | [], _ => 1
  | first :: rest, inputs =>
      weight first (List.Pi.head inputs) *
        orderedWeight weight rest (List.Pi.tail inputs)

private theorem orderedReplacement_full {Index Ambient : Type*}
    {Fiber : Index → Type*}
    (replace : (i : Index) → Fiber i → Ambient → Ambient)
    (parts : List Index) (inputs : (i : Index) → Fiber i) (z : Ambient) :
    orderedReplacement replace parts (fun i _ => inputs i) z =
      parts.foldl (fun current i => replace i (inputs i) current) z := by
  induction parts generalizing z with
  | nil => rfl
  | cons first rest ih =>
      exact ih (replace first (inputs first) z)

private theorem orderedWeight_full {Index : Type*} {Fiber : Index → Type*}
    (weight : (i : Index) → Fiber i → ℝ)
    (parts : List Index) (inputs : (i : Index) → Fiber i) :
    orderedWeight weight parts (fun i _ => inputs i) =
      (parts.map (fun i => weight i (inputs i))).prod := by
  induction parts with
  | nil => rfl
  | cons first rest ih =>
      exact congrArg (weight first (inputs first) * ·) ih

private theorem finiteOrderedKernelCore
    {Index Ambient : Type*} [Fintype Index] {Fiber : Index → Type*}
    [∀ i, Finite (Fiber i)]
    (operator : Index → Definition57LinearOperator Ambient)
    (weight : (i : Index) → Fiber i → ℝ)
    (replace : (i : Index) → Fiber i → Ambient → Ambient)
    (allowed : Index → Ambient → Prop)
    (evaluate : ∀ i f z, allowed i z →
      operator i f z = ∑' input : Fiber i, weight i input * f (replace i input z))
    (preserve : ∀ i j, i ≠ j → ∀ input z,
      allowed i z → allowed i (replace j input z))
    (f : Ambient → ℝ) (parts : List Index) :
    parts.Nodup → ∀ z, (∀ i ∈ parts, allowed i z) →
      definition57ComposeOperators (parts.map operator) f z =
        ∑' inputs : (i : Index) → i ∈ parts → Fiber i,
          orderedWeight weight parts inputs *
            f (orderedReplacement replace parts inputs z) := by
  induction parts with
  | nil =>
      intro _ z _
      let center : (i : Index) → i ∈ ([] : List Index) → Fiber i :=
        fun _ membership => False.elim (List.not_mem_nil membership)
      have unique (inputs : (i : Index) → i ∈ ([] : List Index) → Fiber i) :
          inputs = center := by
        funext i membership
        exact False.elim (List.not_mem_nil membership)
      change f z = ∑' inputs : (i : Index) → i ∈ ([] : List Index) → Fiber i,
        orderedWeight weight [] inputs * f (orderedReplacement replace [] inputs z)
      symm
      calc
        _ = orderedWeight weight [] center *
            f (orderedReplacement replace [] center z) :=
          tsum_eq_single center (fun inputs different =>
            False.elim (different (unique inputs)))
        _ = f z := one_mul _
  | cons first rest ih =>
      intro nodup z admissible
      have absent := (List.nodup_cons.mp nodup).1
      have restNodup := (List.nodup_cons.mp nodup).2
      have tailFormula (input : Fiber first) :
          definition57ComposeOperators (rest.map operator) f (replace first input z) =
            ∑' tail : (i : Index) → i ∈ rest → Fiber i,
              orderedWeight weight rest tail *
                f (orderedReplacement replace rest tail (replace first input z)) := by
        apply ih restNodup
        intro i membership
        have distinct : i ≠ first := by
          intro equality
          subst i
          exact absent membership
        exact preserve i first distinct input z
          (admissible i (List.mem_cons_of_mem first membership))
      let kernel : Fiber first × ((i : Index) → i ∈ rest → Fiber i) → ℝ :=
        fun pair => weight first pair.1 *
          (orderedWeight weight rest pair.2 *
            f (orderedReplacement replace rest pair.2 (replace first pair.1 z)))
      have kernelSummable : Summable kernel :=
        summable_of_hasFiniteSupport (Set.toFinite _)
      let split := listPiConsEquiv (Fiber := Fiber) first rest absent
      let term : ((i : Index) → i ∈ first :: rest → Fiber i) → ℝ :=
        fun inputs => orderedWeight weight (first :: rest) inputs *
          f (orderedReplacement replace (first :: rest) inputs z)
      change operator first (definition57ComposeOperators (rest.map operator) f) z = _
      rw [evaluate first _ z (admissible first List.mem_cons_self)]
      simp_rw [tailFormula]
      calc
        _ = ∑' pair, kernel pair := by
          rw [kernelSummable.tsum_prod]
          apply tsum_congr
          intro input
          exact (tsum_mul_left).symm
        _ = ∑' pair, term (split.symm pair) := by
          apply tsum_congr
          intro pair
          have head_eq : List.Pi.head (split.symm pair) = pair.1 :=
            congrArg Prod.fst (split.apply_symm_apply pair)
          have tail_eq : List.Pi.tail (split.symm pair) = pair.2 :=
            congrArg Prod.snd (split.apply_symm_apply pair)
          change weight first pair.1 *
              (orderedWeight weight rest pair.2 *
                f (orderedReplacement replace rest pair.2 (replace first pair.1 z))) =
            (weight first (List.Pi.head (split.symm pair)) *
              orderedWeight weight rest (List.Pi.tail (split.symm pair))) *
              f (orderedReplacement replace rest (List.Pi.tail (split.symm pair))
                (replace first (List.Pi.head (split.symm pair)) z))
          rw [head_eq, tail_eq]
          ring
        _ = ∑' inputs, term inputs := split.symm.tsum_eq term

/-- A complete nodup list of finite coordinate kernels acts by one genuine
dependent-product sum with the same ordered replacements. The kernel
evaluation and cross-coordinate admissibility laws are explicit algebraic
hypotheses; applications below derive them for actual component transports. -/
theorem definition514FiniteOrderedCompleteKernel
    {Index Ambient : Type*} [Fintype Index] {Fiber : Index → Type*}
    [∀ i, Finite (Fiber i)]
    (operator : Index → Definition57LinearOperator Ambient)
    (weight : (i : Index) → Fiber i → ℝ)
    (replace : (i : Index) → Fiber i → Ambient → Ambient)
    (allowed : Index → Ambient → Prop)
    (evaluate : ∀ i f z, allowed i z →
      operator i f z = ∑' input : Fiber i, weight i input * f (replace i input z))
    (preserve : ∀ i j, i ≠ j → ∀ input z,
      allowed i z → allowed i (replace j input z))
    (f : Ambient → ℝ) (parts : List Index) (nodup : parts.Nodup)
    (complete : ∀ i, i ∈ parts) (z : Ambient)
    (admissible : ∀ i, allowed i z) :
    definition57ComposeOperators (parts.map operator) f z =
      ∑' inputs : (i : Index) → Fiber i,
        (parts.map (fun i => weight i (inputs i))).prod *
          f (parts.foldl (fun current i => replace i (inputs i) current) z) := by
  let term : ((i : Index) → i ∈ parts → Fiber i) → ℝ :=
    fun inputs => orderedWeight weight parts inputs *
      f (orderedReplacement replace parts inputs z)
  let reindex := listPiCompleteEquiv (Fiber := Fiber) parts complete
  calc
    _ = ∑' inputs, term inputs :=
      finiteOrderedKernelCore operator weight replace allowed evaluate preserve f
        parts nodup z (fun i _ => admissible i)
    _ = ∑' inputs : (i : Index) → Fiber i, term (reindex.symm inputs) :=
      (reindex.symm.tsum_eq term).symm
    _ = _ := by
      apply tsum_congr
      intro inputs
      change orderedWeight weight parts (fun i _ => inputs i) *
          f (orderedReplacement replace parts (fun i _ => inputs i) z) = _
      rw [orderedWeight_full, orderedReplacement_full]

private theorem conjugateOrderedOperators {Source Target : Type*}
    (coordinate : Target ≃ Source)
    (operators : List (Definition57LinearOperator Target)) :
    definition57ConjugateLinearOperator coordinate
        (definition57ComposeOperators operators) =
      definition57ComposeOperators
        (operators.map (definition57ConjugateLinearOperator coordinate)) := by
  induction operators with
  | nil =>
      ext f z
      change f (coordinate (coordinate.symm z)) = f z
      exact congrArg f (coordinate.apply_symm_apply z)
  | cons first rest ih =>
      simp only [definition57ComposeOperators_cons, List.map_cons]
      rw [definition57ConjugateLinearOperator_comp, ih]

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence) (d : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling (definition514ComponentPart M Hprev part).data.incidence)
    (realization : (part : Option (Definition514SingleRoot M Hprev)) →
      Definition57AssociatedTransportRealization d ell
        (definition514ActualComponentOneLayerMolecule M Hprev part) epsilon tau)

/-- The full literal paper-order composition of the actual signed component
transport lifts, on arbitrary input, is one sum over the genuine dependent
family of local raw fibers. Every sign, reduction indicator and ordered
component replacement remains explicit. -/
theorem definition514PaperSignedComponentLifts_arbitraryInput
    (f : Definition51FullConfiguration d M.1.data.incidence.lineCount → ℝ)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    definition57ComposeOperators
        ((definition514PaperComponentOrder M Hprev).map fun part =>
          definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
            (componentLabels part) (realization part).signedOperator) f z =
      ∑' inputs : (part : Option (Definition514SingleRoot M Hprev)) →
          ModifiedFlowPreimage (realization part).flow.dynamics.realization tau.1
            (definition514ReadComponentConfiguration M Hprev ambientLabels d
              part (componentLabels part) z),
        ((definition514PaperComponentOrder M Hprev).map fun part =>
          overlapAtomSign (definition514ComponentPart M Hprev part).data *
            moleculeReductionIndicator (realization part).flow
              (realization part).reducesToM (inputs part).1).prod *
          f ((definition514PaperComponentOrder M Hprev).foldl
            (fun current part => definition514ReplaceComponentConfiguration M Hprev
              ambientLabels d part (componentLabels part) (inputs part).1 current) z) := by
  let Fiber := fun part : Option (Definition514SingleRoot M Hprev) =>
    ModifiedFlowPreimage (realization part).flow.dynamics.realization tau.1
      (definition514ReadComponentConfiguration M Hprev ambientLabels d part
        (componentLabels part) z)
  letI : ∀ part, Finite (Fiber part) := fun part =>
    (realization part).finite_modifiedFlowPreimage_atTau
      (definition514ReadComponentConfiguration M Hprev ambientLabels d part
        (componentLabels part) z)
  let operator := fun part => definition514ComponentBareLiftOnAmbient M Hprev
    ambientLabels d part (componentLabels part) (realization part).signedOperator
  let weight := fun part (input : Fiber part) =>
    overlapAtomSign (definition514ComponentPart M Hprev part).data *
      moleculeReductionIndicator (realization part).flow
        (realization part).reducesToM input.1
  let replace := fun part (input : Fiber part) current =>
    definition514ReplaceComponentConfiguration M Hprev ambientLabels d part
      (componentLabels part) input.1 current
  let allowed := fun part current =>
    definition514ReadComponentConfiguration M Hprev ambientLabels d part
      (componentLabels part) current =
    definition514ReadComponentConfiguration M Hprev ambientLabels d part
      (componentLabels part) z
  apply definition514FiniteOrderedCompleteKernel operator weight replace allowed
    (f := f) (parts := definition514PaperComponentOrder M Hprev)
    (nodup := (definition514PaperComponentOrder_spec M Hprev).1)
    (complete := (definition514PaperComponentOrder_spec M Hprev).2.2.1)
    (z := z)
  · intro part input current same
    have formula := (definition514ComponentLift_apply M Hprev ambientLabels d part
      (componentLabels part) (realization part).signedOperator input current).trans
      ((realization part).signedOperator_eq_sign_mul_modifiedFlowOperator_tau
        (fun localZ => input (definition514ReplaceComponentConfiguration M Hprev
          ambientLabels d part (componentLabels part) localZ current))
        (definition514ReadComponentConfiguration M Hprev ambientLabels d part
          (componentLabels part) current))
    change definition514ReadComponentConfiguration M Hprev ambientLabels d part
      (componentLabels part) current = _ at same
    rw [same] at formula
    refine formula.trans ?_
    change overlapAtomSign (definition514ComponentPart M Hprev part).data *
      (∑' localInput : Fiber part,
        moleculeReductionIndicator (realization part).flow
          (realization part).reducesToM localInput.1 *
          input (replace part localInput current)) = _
    rw [← tsum_mul_left]
    apply tsum_congr
    intro localInput
    change _ = (overlapAtomSign (definition514ComponentPart M Hprev part).data *
      moleculeReductionIndicator (realization part).flow
        (realization part).reducesToM localInput.1) * _
    ring
  · intro selected changed distinct input current same
    exact (definition514ReadComponentConfiguration_replace_other M Hprev ambientLabels d
      selected changed distinct (componentLabels selected) (componentLabels changed)
        input.1 current).trans same
  · intro part
    rfl

/-- The same full arbitrary-input transport identity on the original
normalized ambient carrier, via the exact existing configuration chart. -/
theorem definition514PaperNormalizedSignedComponentLifts_arbitraryInput
    (f : Configuration d M.1.data.incidence.lineCount → ℝ)
    (z : Configuration d M.1.data.incidence.lineCount) :
    definition57ComposeOperators
        ((definition514PaperComponentOrder M Hprev).map fun part =>
          definition514LiftedComponentOperator M Hprev d ambientLabels part
            (componentLabels part) (realization part).signedOperator) f z =
      ∑' inputs : (part : Option (Definition514SingleRoot M Hprev)) →
          ModifiedFlowPreimage (realization part).flow.dynamics.realization tau.1
            (definition514ComponentConfigurationAt M Hprev d ambientLabels
              part (componentLabels part) z),
        ((definition514PaperComponentOrder M Hprev).map fun part =>
          overlapAtomSign (definition514ComponentPart M Hprev part).data *
            moleculeReductionIndicator (realization part).flow
              (realization part).reducesToM (inputs part).1).prod *
          f (definition51FullConfigurationEquiv d M.1.data.incidence.lineCount
            ((definition514PaperComponentOrder M Hprev).foldl
              (fun current part => definition514ReplaceComponentConfiguration M Hprev
                ambientLabels d part (componentLabels part) (inputs part).1 current)
              ((definition51FullConfigurationEquiv d M.1.data.incidence.lineCount).symm z))) := by
  let coordinate := definition51FullConfigurationEquiv d M.1.data.incidence.lineCount
  let operators := (definition514PaperComponentOrder M Hprev).map fun part =>
    definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
      (componentLabels part) (realization part).signedOperator
  have conjugated := congrArg
    (fun operator : Definition57LinearOperator
      (Configuration d M.1.data.incidence.lineCount) => operator f z)
    (conjugateOrderedOperators coordinate operators)
  simp only [operators, List.map_map] at conjugated
  refine conjugated.symm.trans ?_
  have oneBased := definition514PaperSignedComponentLifts_arbitraryInput M Hprev
    ambientLabels d componentLabels realization (fun current => f (coordinate current))
    (coordinate.symm z)
  have readers :
      (fun part => definition514ReadComponentConfiguration M Hprev ambientLabels d
        part (componentLabels part) (coordinate.symm z)) =
      (fun part => definition514ComponentConfigurationAt M Hprev d ambientLabels
        part (componentLabels part) z) := by
    funext part
    exact (definition514ReadComponentConfiguration_eq_normalized M Hprev
      ambientLabels d part (componentLabels part) (coordinate.symm z)).trans
        (congrArg (definition514ComponentConfigurationAt M Hprev d ambientLabels
          part (componentLabels part)) (coordinate.apply_symm_apply z))
  let evaluate : ((part : Option (Definition514SingleRoot M Hprev)) →
      Configuration d (definition514ComponentPart M Hprev part).data.incidence.lineCount) → ℝ :=
    fun outputs => ∑' inputs : (part : Option (Definition514SingleRoot M Hprev)) →
        ModifiedFlowPreimage (realization part).flow.dynamics.realization tau.1
          (outputs part),
      ((definition514PaperComponentOrder M Hprev).map fun part =>
        overlapAtomSign (definition514ComponentPart M Hprev part).data *
          moleculeReductionIndicator (realization part).flow
            (realization part).reducesToM (inputs part).1).prod *
        f (coordinate ((definition514PaperComponentOrder M Hprev).foldl
          (fun current part => definition514ReplaceComponentConfiguration M Hprev
            ambientLabels d part (componentLabels part) (inputs part).1 current)
          (coordinate.symm z)))
  exact oneBased.trans (congrArg evaluate readers)

end

end Boltzmann.HardSphere
