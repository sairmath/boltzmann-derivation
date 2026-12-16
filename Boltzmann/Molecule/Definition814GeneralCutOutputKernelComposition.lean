module

public import Boltzmann.Molecule.Definition814GeneralCutOutputAtomKernel
public import Boltzmann.Molecule.Definition73ForwardKernelTransport
public import Boltzmann.Molecule.Definition73ScheduledKernelSFinite
public import Mathlib.Probability.Kernel.Composition.KernelLemmas
public import Mathlib.Data.List.Induction

/-!
# Actual general-cut component kernels along the same finite atom word

The source is the WHOLE general cut. The exact existing atom-sum inverse
decodes its literal ordered word into two filtered output words. Filtering
retains order and repetitions; no cardinality or independent enumeration
alignment is used. Each output uses the actual restricted branch family.

The proved one-atom joint law lifts through the existing head-first forward
composition. The resulting joint final-state measure at EVERY initial
whole-cut state is the product of the two actual output-word measures at
the restrictions of that SAME initial state. All phase and signed atom-time
coordinates remain in the joint output. S-finiteness is derived from the
genuine atom kernels before invoking parallel composition, so no zero
fallback, Markov normalization or product initial measure is used.

The empty word and a word entirely on either side are included. This does
not identify the pre-cut transported-bottom law, impose original fixed-end
parameters, establish a paper operator identity, or close Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GeneralCutOutputKernelComposition

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputAtomKernel
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem mappedWord_sfinite {Index State : Type*} [MeasurableSpace State]
    (kernel : Index → Kernel State State)
    (hkernel : ∀ index, IsSFiniteKernel (kernel index)) (word : List Index) :
    IsSFiniteKernel (definition73ForwardKernelComposition (word.map kernel)) := by
  apply isSFiniteKernel_definition73ForwardKernelComposition
  intro next hnext
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp hnext
  exact hkernel index

/-- A proved algebraic identity for the actual forward fold. The left and
right filtered words keep precisely the order of their occurrences. -/
private theorem forwardComposition_sumWord_parallel
    {LeftIndex RightIndex LeftState RightState : Type*}
    [MeasurableSpace LeftState] [MeasurableSpace RightState]
    (left : LeftIndex → Kernel LeftState LeftState)
    (right : RightIndex → Kernel RightState RightState)
    (hleft : ∀ index, IsSFiniteKernel (left index))
    (hright : ∀ index, IsSFiniteKernel (right index))
    (word : List (LeftIndex ⊕ RightIndex)) :
    definition73ForwardKernelComposition
        (word.map (Sum.elim (fun index => left index ∥ₖ Kernel.id)
          (fun index => Kernel.id ∥ₖ right index))) =
      definition73ForwardKernelComposition ((word.filterMap Sum.getLeft?).map left) ∥ₖ
        definition73ForwardKernelComposition ((word.filterMap Sum.getRight?).map right) := by
  induction word using List.reverseRecOn with
  | nil => simp
  | append_singleton word next ih =>
      letI := mappedWord_sfinite left hleft (word.filterMap Sum.getLeft?)
      letI := mappedWord_sfinite right hright (word.filterMap Sum.getRight?)
      cases next with
      | inl index =>
          letI := hleft index
          simp only [List.map_append, List.map_cons, List.map_nil,
            List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
            Sum.getLeft?_inl, Sum.getRight?_inl, Sum.elim_inl, List.append_nil,
            definition73ForwardKernelComposition_append_singleton, ih]
          rw [Kernel.parallelComp_comp_parallelComp, Kernel.id_comp]
      | inr index =>
          letI := hright index
          simp only [List.map_append, List.map_cons, List.map_nil,
            List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
            Sum.getLeft?_inr, Sum.getRight?_inr, Sum.elim_inr, List.append_nil,
            definition73ForwardKernelComposition_append_singleton, ih]
          rw [Kernel.parallelComp_comp_parallelComp, Kernel.id_comp]

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom) {d : ℕ}

local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Out" side => MoleculeData.incidence (generalCutOutputData data wellFormed selection side)
local notation "State" X => Definition73AllEdgeRealAssociatedVariables d X

/-- Decode and retain exactly the free-output occurrences of the literal
whole-cut word, preserving their original order and multiplicity. -/
def generalCutFreeAtomWord (word : List (Whole).Atom) : List (Out true).Atom :=
  (word.map (generalCutOutputAtomSumEquiv data wellFormed selection).symm).filterMap
    Sum.getLeft?

/-- The complementary filtered word, with the same literal execution order. -/
def generalCutFixedAtomWord (word : List (Whole).Atom) : List (Out false).Atom :=
  (word.map (generalCutOutputAtomSumEquiv data wellFormed selection).symm).filterMap
    Sum.getRight?

/-- Actual whole-cut raw state kernels in the original head-first order. -/
def generalCutWholeWordKernel
    (original : (Whole).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (word : List (Whole).Atom) : Kernel (State Whole) (State Whole) :=
  definition73ForwardKernelComposition (word.map fun atom =>
    (original atom).definition73RawAtomStateKernel epsilon)

/-- Actual output-word composition, using the genuinely restricted ordered
branch presentations. No independently supplied presentation is allowed. -/
def generalCutOutputWordKernel (side : Bool)
    (original : (Whole).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (word : List (Out side).Atom) :
    Kernel (State (Out side)) (State (Out side)) :=
  definition73ForwardKernelComposition (word.map fun atom =>
    (generalCutOutputBranchPresentationFamily data wellFormed selection side original atom).definition73RawAtomStateKernel epsilon)

/-- The complete joint component reader retains both all-edge phase blocks
and both literal atom-time blocks at the same source state. -/
def generalCutJointOutputState (state : State Whole) : (State (Out true)) × (State (Out false)) :=
  (generalCutOutputState data wellFormed selection true state,
    generalCutOutputState data wellFormed selection false state)

theorem measurable_generalCutJointOutputState :
    Measurable (generalCutJointOutputState (d := d) data wellFormed selection) :=
  (measurable_generalCutOutputState data wellFormed selection true).prodMk
    (measurable_generalCutOutputState data wellFormed selection false)

/-- Every actual whole-word composition is s-finite, including the empty
word; the claim is inherited from genuine local contact state kernels. -/
theorem isSFiniteKernel_generalCutWholeWordKernel
    (original : (Whole).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (word : List (Whole).Atom) :
    IsSFiniteKernel (generalCutWholeWordKernel (d := d)
      data wellFormed selection original epsilon word) := by
  exact mappedWord_sfinite _
    (fun atom => (original atom).isSFiniteKernel_definition73RawAtomStateKernel epsilon) word

/-- Each actual component composition is s-finite without any positivity,
nonempty carrier, normalization or compatibility premise. -/
theorem isSFiniteKernel_generalCutOutputWordKernel (side : Bool)
    (original : (Whole).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (word : List (Out side).Atom) :
    IsSFiniteKernel (generalCutOutputWordKernel (d := d)
      data wellFormed selection side original epsilon word) := by
  exact mappedWord_sfinite _ (fun atom =>
    (generalCutOutputBranchPresentationFamily data wellFormed selection side original atom).isSFiniteKernel_definition73RawAtomStateKernel epsilon) word

private def jointAtomKernel
    (original : (Whole).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (atom : (Whole).Atom) :
    Kernel ((State (Out true)) × (State (Out false))) ((State (Out true)) × (State (Out false))) :=
  Sum.elim
    (fun target =>
      (generalCutOutputBranchPresentationFamily data wellFormed selection true original target).definition73RawAtomStateKernel epsilon ∥ₖ Kernel.id)
    (fun target => Kernel.id ∥ₖ
      (generalCutOutputBranchPresentationFamily data wellFormed selection false original target).definition73RawAtomStateKernel epsilon)
    ((generalCutOutputAtomSumEquiv data wellFormed selection).symm atom)

private theorem rawAtom_map_eq_jointAtom_comap
    (original : (Whole).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (atom : (Whole).Atom) :
    ((original atom).definition73RawAtomStateKernel epsilon).map
        (generalCutJointOutputState data wellFormed selection) =
      (jointAtomKernel (d := d) data wellFormed selection original epsilon atom).comap
        (generalCutJointOutputState data wellFormed selection)
        (measurable_generalCutJointOutputState data wellFormed selection) := by
  apply Kernel.ext
  intro state
  rw [Kernel.map_apply _ (measurable_generalCutJointOutputState data wellFormed selection),
    Kernel.comap_apply]
  cases decoded : (generalCutOutputAtomSumEquiv data wellFormed selection).symm atom with
  | inl target =>
      letI := (generalCutOutputBranchPresentationFamily data wellFormed selection true original target).isSFiniteKernel_definition73RawAtomStateKernel (d := d) epsilon
      have same : atom = (generalCutOutputAtomEquiv data wellFormed selection true target).val := by
        calc
          atom = generalCutOutputAtomSumEquiv data wellFormed selection
              ((generalCutOutputAtomSumEquiv data wellFormed selection).symm atom) :=
            ((generalCutOutputAtomSumEquiv data wellFormed selection).apply_symm_apply atom).symm
          _ = _ := by rw [decoded, generalCutOutputAtomSumEquiv_inl]
      simp only [jointAtomKernel, decoded, Sum.elim_inl]
      rw [Kernel.parallelComp_apply, Kernel.id_apply]
      exact (congrArg (fun a : (Whole).Atom =>
        ((original a).definition73RawAtomStateKernel epsilon state).map
          (generalCutJointOutputState data wellFormed selection)) same).trans
        (generalCutOutput_freeAtomStateKernel_joint data wellFormed selection original
          target epsilon state)
  | inr target =>
      letI := (generalCutOutputBranchPresentationFamily data wellFormed selection false original target).isSFiniteKernel_definition73RawAtomStateKernel (d := d) epsilon
      have same : atom = (generalCutOutputAtomEquiv data wellFormed selection false target).val := by
        calc
          atom = generalCutOutputAtomSumEquiv data wellFormed selection
              ((generalCutOutputAtomSumEquiv data wellFormed selection).symm atom) :=
            ((generalCutOutputAtomSumEquiv data wellFormed selection).apply_symm_apply atom).symm
          _ = _ := by rw [decoded, generalCutOutputAtomSumEquiv_inr]
      simp only [jointAtomKernel, decoded, Sum.elim_inr]
      rw [Kernel.parallelComp_apply, Kernel.id_apply]
      exact (congrArg (fun a : (Whole).Atom =>
        ((original a).definition73RawAtomStateKernel epsilon state).map
          (generalCutJointOutputState data wellFormed selection)) same).trans
        (generalCutOutput_fixedAtomStateKernel_joint data wellFormed selection original
          target epsilon state)

private theorem jointAtomWord_eq_outputWords_parallel
    (original : (Whole).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (word : List (Whole).Atom) :
    definition73ForwardKernelComposition
        (word.map (jointAtomKernel (d := d) data wellFormed selection original epsilon)) =
      generalCutOutputWordKernel data wellFormed selection true original epsilon
          (generalCutFreeAtomWord data wellFormed selection word) ∥ₖ
        generalCutOutputWordKernel data wellFormed selection false original epsilon
          (generalCutFixedAtomWord data wellFormed selection word) := by
  change definition73ForwardKernelComposition (word.map (fun atom =>
    Sum.elim
      (fun target => (generalCutOutputBranchPresentationFamily data wellFormed selection
        true original target).definition73RawAtomStateKernel epsilon ∥ₖ Kernel.id)
      (fun target => Kernel.id ∥ₖ (generalCutOutputBranchPresentationFamily data wellFormed
        selection false original target).definition73RawAtomStateKernel epsilon)
      ((generalCutOutputAtomSumEquiv data wellFormed selection).symm atom))) = _
  simpa only [generalCutOutputWordKernel, generalCutFreeAtomWord,
    generalCutFixedAtomWord, List.map_map, Function.comp_def] using
    forwardComposition_sumWord_parallel
      (fun atom => (generalCutOutputBranchPresentationFamily
        data wellFormed selection true original atom).definition73RawAtomStateKernel (d := d) epsilon)
      (fun atom => (generalCutOutputBranchPresentationFamily
        data wellFormed selection false original atom).definition73RawAtomStateKernel (d := d) epsilon)
      (fun atom => (generalCutOutputBranchPresentationFamily data wellFormed selection true original atom).isSFiniteKernel_definition73RawAtomStateKernel epsilon)
      (fun atom => (generalCutOutputBranchPresentationFamily data wellFormed selection false original atom).isSFiniteKernel_definition73RawAtomStateKernel epsilon)
      (word.map (generalCutOutputAtomSumEquiv data wellFormed selection).symm)

/-- Exact joint kernel covariance for an arbitrary actual finite atom word.
Both output words are constructed from the SAME literal word, in the SAME
execution order. No independence of an initial measure is assumed. -/
theorem generalCutWholeWordKernel_map_joint
    (original : (Whole).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (word : List (Whole).Atom) :
    (generalCutWholeWordKernel (d := d) data wellFormed selection original epsilon word).map
        (generalCutJointOutputState data wellFormed selection) =
      (generalCutOutputWordKernel data wellFormed selection true original epsilon
          (generalCutFreeAtomWord data wellFormed selection word) ∥ₖ
        generalCutOutputWordKernel data wellFormed selection false original epsilon
          (generalCutFixedAtomWord data wellFormed selection word)).comap
        (generalCutJointOutputState data wellFormed selection)
        (measurable_generalCutJointOutputState data wellFormed selection) := by
  have transport := definition73ForwardKernelComposition_map_eq_comap word
    (fun atom => (original atom).definition73RawAtomStateKernel (d := d) epsilon)
    (jointAtomKernel data wellFormed selection original epsilon)
    (generalCutJointOutputState data wellFormed selection)
    (measurable_generalCutJointOutputState data wellFormed selection)
    (fun atom _ => rawAtom_map_eq_jointAtom_comap data wellFormed selection original epsilon atom)
  rw [jointAtomWord_eq_outputWords_parallel] at transport
  exact transport

/-- At each fixed initial whole-cut state, the joint output is the product
of the two actual component-word laws at its literal restrictions. Genuine
zero or infinite component mass is retained. -/
theorem generalCutWholeWordKernel_joint_apply
    (original : (Whole).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (word : List (Whole).Atom) (state : State Whole) :
    (generalCutWholeWordKernel data wellFormed selection original epsilon word state).map
        (generalCutJointOutputState data wellFormed selection) =
      (generalCutOutputWordKernel data wellFormed selection true original epsilon
        (generalCutFreeAtomWord data wellFormed selection word)
        (generalCutOutputState data wellFormed selection true state)).prod
      (generalCutOutputWordKernel data wellFormed selection false original epsilon
        (generalCutFixedAtomWord data wellFormed selection word)
        (generalCutOutputState data wellFormed selection false state)) := by
  letI := isSFiniteKernel_generalCutOutputWordKernel (d := d)
    data wellFormed selection true original epsilon
      (generalCutFreeAtomWord data wellFormed selection word)
  letI := isSFiniteKernel_generalCutOutputWordKernel (d := d)
    data wellFormed selection false original epsilon
      (generalCutFixedAtomWord data wellFormed selection word)
  have joint := congrArg (fun kernel : Kernel (State Whole)
      ((State (Out true)) × (State (Out false))) => kernel state)
    (generalCutWholeWordKernel_map_joint data wellFormed selection original epsilon word)
  simpa only [Kernel.map_apply _ (measurable_generalCutJointOutputState data wellFormed selection),
    Kernel.comap_apply, Kernel.parallelComp_apply, generalCutJointOutputState] using joint

/-- SAME measurable joint observable of all free/fixed phases and real
times, with the free word outside and fixed word inside. The initial state
is not changed or averaged against a product reference measure. -/
theorem lintegral_generalCutWholeWordKernel_joint
    (original : (Whole).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (word : List (Whole).Atom) (state : State Whole)
    {Q : (State (Out true)) × (State (Out false)) → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ next, Q (generalCutJointOutputState data wellFormed selection next)
        ∂generalCutWholeWordKernel data wellFormed selection original epsilon word state =
      ∫⁻ free, ∫⁻ fixed, Q (free, fixed)
        ∂generalCutOutputWordKernel data wellFormed selection false original epsilon
          (generalCutFixedAtomWord data wellFormed selection word)
          (generalCutOutputState data wellFormed selection false state)
        ∂generalCutOutputWordKernel data wellFormed selection true original epsilon
          (generalCutFreeAtomWord data wellFormed selection word)
          (generalCutOutputState data wellFormed selection true state) := by
  letI := isSFiniteKernel_generalCutOutputWordKernel (d := d)
    data wellFormed selection true original epsilon
      (generalCutFreeAtomWord data wellFormed selection word)
  letI := isSFiniteKernel_generalCutOutputWordKernel (d := d)
    data wellFormed selection false original epsilon
      (generalCutFixedAtomWord data wellFormed selection word)
  rw [← MeasureTheory.lintegral_map hQ
    (measurable_generalCutJointOutputState data wellFormed selection),
    generalCutWholeWordKernel_joint_apply]
  exact MeasureTheory.lintegral_prod _ hQ.aemeasurable

end

end Boltzmann.Molecule.GeneralCutOutputKernelComposition
