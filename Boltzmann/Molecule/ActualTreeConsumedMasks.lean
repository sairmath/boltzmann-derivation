module

public import Boltzmann.Molecule.ActualNestedMaskedProfiles
public import Boltzmann.Molecule.Definition818ActualTerminalLocalLaws

/-!
# Actual consumed masks through both children of the existing cut tree

Each actual cut contributes its original ordered O-branch mask. Both
child masks are lifted through the actual atom decoders without changing
their Bool slot. Their finite union describes precisely the successive
masking inherited by every complete terminal component. Radial profiles
are pulled back unchanged and occur once in every local residual profile.

The existing CutTree and TerminalComponent carriers are used verbatim,
including nonfull leaves, empty selections and atom-free components.
No source measure, compact-limit substitution, unit mass of a masked
profile, or Proposition 8.18 is inferred from this pointwise algebra.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTreeConsumedMasks

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalLocalLaws ActualComponentProfileDensity
open ActualMaskedBranchRemainder MaskedVectorRemainder
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.OriginalChainBranchResidual
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors
open scoped ENNReal

noncomputable section

/-- Lift actual child branch coordinates to the original atom carrier.
The branch Bool is retained, not interpreted as the output side. -/
def childMaskLift (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (mask : Finset ((generalCutOutputData data wf selection side).incidence.Atom × Bool)) :
    Finset (data.incidence.Atom × Bool) :=
  mask.image fun coordinate =>
    ((generalCutOutputAtomEquiv data wf selection side coordinate.1).val, coordinate.2)

private theorem lifted_mem {A B : Type*} [DecidableEq A] [DecidableEq B]
    (name : B → A) (injective : Function.Injective name)
    (mask : Finset (B × Bool)) (atom : B) (branch : Bool) :
    (name atom, branch) ∈ mask.image (fun c => (name c.1, c.2)) ↔
      (atom, branch) ∈ mask := by
  constructor
  · intro member
    obtain ⟨c, member, same⟩ := Finset.mem_image.mp member
    have first : c.1 = atom := injective (congrArg (fun p : A × Bool => p.1) same)
    have second : c.2 = branch := congrArg (fun p : A × Bool => p.2) same
    have coordinate : c = (atom, branch) := Prod.ext first second
    simpa only [coordinate] using member
  · intro member
    exact Finset.mem_image.mpr ⟨(atom, branch), member, rfl⟩

private theorem profile_pullback_union {M N : RawIncidence} {d : ℕ}
    (name : N.Atom → M.Atom) (injective : Function.Injective name)
    (kind : ∀ atom, N.atomKind atom = M.atomKind (name atom))
    (parent : Finset (M.Atom × Bool)) (child : Finset (N.Atom × Bool))
    (vectors : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : M.Atom → ℝ → ℝ≥0∞) (atom : N.Atom)
    (point : Definition73LocalPhaseTimeOutput d) :
    maskedResidualProfiles (parent ∪ child.image (fun c => (name c.1, c.2)))
      vectors radial (name atom) point =
    maskedResidualProfiles (M := N) child
      (fun a branch value => maskedVectorCoordinateProfile parent vectors (name a) branch value)
      (fun a => radial (name a)) atom point := by
  have coordinate (branch : Bool) (value : PhasePoint d) :
      maskedVectorCoordinateProfile (parent ∪ child.image (fun c => (name c.1, c.2)))
          vectors (name atom) branch value =
        maskedVectorCoordinateProfile (M := N) child
          (fun a b v => maskedVectorCoordinateProfile parent vectors (name a) b v)
          atom branch value := by
    have member := lifted_mem name injective child atom branch
    simp only [maskedVectorCoordinateProfile, kind atom, Finset.mem_union, member]
    split_ifs <;> simp_all
  unfold maskedResidualProfiles
  rw [coordinate false point.1.1, coordinate true point.1.2]

private theorem profile_off_lift {M N : RawIncidence} {d : ℕ}
    (name : N.Atom → M.Atom) (atom : M.Atom) (outside : ∀ a, name a ≠ atom)
    (parent : Finset (M.Atom × Bool)) (child : Finset (N.Atom × Bool))
    (vectors : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : M.Atom → ℝ → ℝ≥0∞) (point : Definition73LocalPhaseTimeOutput d) :
    maskedResidualProfiles (parent ∪ child.image (fun c => (name c.1, c.2)))
      vectors radial atom point = maskedResidualProfiles parent vectors radial atom point := by
  have absent (branch : Bool) :
      (atom, branch) ∉ child.image (fun c => (name c.1, c.2)) := by
    intro member
    obtain ⟨c, _, same⟩ := Finset.mem_image.mp member
    exact outside c.1 (congrArg Prod.fst same)
  simp only [maskedResidualProfiles, maskedVectorCoordinateProfile,
    Finset.mem_union, absent, or_false]

private theorem output_injective (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) :
    Function.Injective (fun atom =>
      (generalCutOutputAtomEquiv data wf selection side atom).val) := by
  intro left right same
  exact (generalCutOutputAtomEquiv data wf selection side).injective (Subtype.ext same)

private theorem output_separate (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (free : (generalCutOutputData data wf selection true).incidence.Atom)
    (fixed : (generalCutOutputData data wf selection false).incidence.Atom) :
    (generalCutOutputAtomEquiv data wf selection true free).val ≠
      (generalCutOutputAtomEquiv data wf selection false fixed).val := by
  intro same
  have decoded : generalCutOutputAtomSumEquiv data wf selection (Sum.inl free) =
      generalCutOutputAtomSumEquiv data wf selection (Sum.inr fixed) := same
  have impossible := (generalCutOutputAtomSumEquiv data wf selection).injective decoded
  cases impossible

/-- Exact two-sided profile consistency at one actual cut, for arbitrary
inherited masks. Disjointness of the two output atom carriers is derived
from their existing actual sum equivalence, not supplied by the caller. -/
theorem masked_profiles_both_children (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) {d : ℕ}
    (parent : Finset (data.incidence.Atom × Bool))
    (freeMask : Finset ((generalCutOutputData data wf selection true).incidence.Atom × Bool))
    (fixedMask : Finset ((generalCutOutputData data wf selection false).incidence.Atom × Bool))
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞) :
    let total := parent ∪ childMaskLift data wf selection true freeMask ∪
      childMaskLift data wf selection false fixedMask
    (∀ atom point, maskedResidualProfiles total vectors radial
        (generalCutOutputAtomEquiv data wf selection true atom).val point =
      maskedResidualProfiles (M := (generalCutOutputData data wf selection true).incidence) freeMask
        (fun a b v => maskedVectorCoordinateProfile parent vectors
          (generalCutOutputAtomEquiv data wf selection true a).val b v)
        (fun a => radial (generalCutOutputAtomEquiv data wf selection true a).val) atom point) ∧
    (∀ atom point, maskedResidualProfiles total vectors radial
        (generalCutOutputAtomEquiv data wf selection false atom).val point =
      maskedResidualProfiles (M := (generalCutOutputData data wf selection false).incidence) fixedMask
        (fun a b v => maskedVectorCoordinateProfile parent vectors
          (generalCutOutputAtomEquiv data wf selection false a).val b v)
        (fun a => radial (generalCutOutputAtomEquiv data wf selection false a).val) atom point) := by
  intro total
  constructor
  · intro atom point
    exact (profile_off_lift
      (fun a => (generalCutOutputAtomEquiv data wf selection false a).val) _
      (fun a => (output_separate data wf selection atom a).symm)
      (parent ∪ childMaskLift data wf selection true freeMask) fixedMask vectors radial point).trans
        (profile_pullback_union _ (output_injective data wf selection true)
          (generalCutOutput_atomKind data wf selection true) parent freeMask vectors radial atom point)
  · intro atom point
    have swap : total = parent ∪ childMaskLift data wf selection false fixedMask ∪
        childMaskLift data wf selection true freeMask := by
      dsimp only [total]
      ext coordinate
      simp only [Finset.mem_union]
      tauto
    rw [swap]
    exact (profile_off_lift
      (fun a => (generalCutOutputAtomEquiv data wf selection true a).val) _
      (fun a => output_separate data wf selection a atom)
      (parent ∪ childMaskLift data wf selection false fixedMask) freeMask vectors radial point).trans
        (profile_pullback_union _ (output_injective data wf selection false)
          (generalCutOutput_atomKind data wf selection false) parent fixedMask vectors radial atom point)

/-- Finite original-coordinate union of every actual consumed mask in
the existing tree, including cuts in BOTH the free and fixed descendants. -/
def treeConsumedMask {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    Finset (data.incidence.Atom × Bool) :=
  match tree with
  | .leaf _ _ => ∅
  | .cut selection free fixed =>
      let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
        wf.parentAcyclic selection presentations
      actualConsumedMask wf.linePathWellFormed presentations selection ∪
        childMaskLift data wf selection true (treeConsumedMask free
          (generalCutOutputBranchPresentationFamily data wf selection true whole)) ∪
        childMaskLift data wf selection false (treeConsumedMask fixed
          (generalCutOutputBranchPresentationFamily data wf selection false whole))

/-- Every member remains an actual O coordinate of the original molecule.
Neither an all-C assumption nor disjointness of ancestor masks is required. -/
theorem treeConsumedMask_kind {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) :
    ∀ presentations coordinate, coordinate ∈ treeConsumedMask tree presentations →
      data.incidence.atomKind coordinate.1 = .O := by
  induction tree with
  | leaf data wf =>
      intro presentations coordinate member
      exact False.elim (Finset.notMem_empty coordinate member)
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro presentations coordinate member
      rcases Finset.mem_union.mp member with parentFree | fixedMember
      · rcases Finset.mem_union.mp parentFree with parent | freeMember
        · exact (consumedBranches_spec wf.linePathWellFormed presentations selection
            ((mem_actualConsumedMask wf.linePathWellFormed presentations selection coordinate).mp
              parent)).1
        · obtain ⟨child, childMember, rfl⟩ := Finset.mem_image.mp freeMember
          exact (generalCutOutput_atomKind data wf selection true child.1).symm.trans
            (ihFree _ child childMember)
      · obtain ⟨child, childMember, rfl⟩ := Finset.mem_image.mp fixedMember
        exact (generalCutOutput_atomKind data wf selection false child.1).symm.trans
          (ihFixed _ child childMember)

/-- Actual successive masking along the existing tree's presentations and
atom decoders. The scalar radial profile is only pulled back, never masked.
At a leaf ALL existing complete terminal components remain in the carrier. -/
def inheritedTerminalProfiles {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞) :
    (terminal : TerminalComponent tree) → (terminalData tree terminal).incidence.Atom →
      Definition73LocalPhaseTimeOutput d → ℝ≥0∞ :=
  match tree with
  | .leaf data wf => fun component =>
      componentProfiles data wf (maskedResidualProfiles ∅ vectors radial) component
  | .cut selection free fixed =>
      let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
        wf.parentAcyclic selection presentations
      let mask := actualConsumedMask wf.linePathWellFormed presentations selection
      fun terminal => match terminal with
      | .inl value => inheritedTerminalProfiles free d
          (generalCutOutputBranchPresentationFamily data wf selection true whole)
          (fun a b v => maskedVectorCoordinateProfile mask vectors
            (generalCutOutputAtomEquiv data wf selection true a).val b v)
          (fun a => radial (generalCutOutputAtomEquiv data wf selection true a).val) value
      | .inr value => inheritedTerminalProfiles fixed d
          (generalCutOutputBranchPresentationFamily data wf selection false whole)
          (fun a b v => maskedVectorCoordinateProfile mask vectors
            (generalCutOutputAtomEquiv data wf selection false a).val b v)
          (fun a => radial (generalCutOutputAtomEquiv data wf selection false a).val) value

/-- The recursively inherited profiles equal the original profiles masked
by the exact finite original union, then read by the EXISTING terminal
decoder. Both ordered vector slots and the single radial factor are literal. -/
theorem inheritedTerminalProfiles_eq {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) :
    ∀ presentations vectors radial terminal atom point,
      inheritedTerminalProfiles tree d presentations vectors radial terminal atom point =
        terminalProfiles tree d
          (maskedResidualProfiles (treeConsumedMask tree presentations) vectors radial)
          terminal atom point := by
  induction tree with
  | leaf data wf =>
      intro presentations vectors radial terminal atom point
      rfl
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro presentations vectors radial terminal atom point
      let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
        wf.parentAcyclic selection presentations
      let freePresentations := generalCutOutputBranchPresentationFamily data wf selection true whole
      let fixedPresentations := generalCutOutputBranchPresentationFamily data wf selection false whole
      let mask := actualConsumedMask wf.linePathWellFormed presentations selection
      have compatibility := masked_profiles_both_children data wf selection mask
        (treeConsumedMask free freePresentations) (treeConsumedMask fixed fixedPresentations)
        vectors radial
      cases terminal with
      | inl terminal =>
          change inheritedTerminalProfiles free d freePresentations
            (fun a b v => maskedVectorCoordinateProfile mask vectors
              (generalCutOutputAtomEquiv data wf selection true a).val b v)
            (fun a => radial (generalCutOutputAtomEquiv data wf selection true a).val)
            terminal atom point = _
          rw [ihFree]
          apply congrArg (fun profiles => terminalProfiles free d profiles terminal atom point)
          funext child residual
          exact (compatibility.1 child residual).symm
      | inr terminal =>
          change inheritedTerminalProfiles fixed d fixedPresentations
            (fun a b v => maskedVectorCoordinateProfile mask vectors
              (generalCutOutputAtomEquiv data wf selection false a).val b v)
            (fun a => radial (generalCutOutputAtomEquiv data wf selection false a).val)
            terminal atom point = _
          rw [ihFixed]
          apply congrArg (fun profiles => terminalProfiles fixed d profiles terminal atom point)
          funext child residual
          exact (compatibility.2 child residual).symm

end

end Boltzmann.Molecule.ActualTreeConsumedMasks
