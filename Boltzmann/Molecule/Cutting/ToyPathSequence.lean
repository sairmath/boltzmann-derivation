module

public import Boltzmann.Molecule.Cutting.ToyPathLabelKernel
public import Boltzmann.Molecule.Cutting.ToyPathRootDescent
public import Boltzmann.Molecule.Cutting.ToyPathDisjointDescent
public import Boltzmann.Molecule.Cutting.ToyPathIsolatedDescent
public import Boltzmann.Molecule.Cutting.ToyPathLocalPiecesExactF
public import Boltzmann.HardSphere.Equation588ExactRegularPregluingData

/-!
# The original two-piece path sequence

The local indices are the literal physical layers 1 and 2. The root family
is empty at 0, all original labels at 1, and the core root together with
the two empty-tail labels at 2. The pieces and adjacent matching use the
existing exact representative-sequence construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere

noncomputable section

/-- The original core rank-zero root and the two original extra labels. -/
def terminalRoots (m : ℕ) : Finset ℕ := {1, 2 * m + 3, 2 * m + 4}

/-- The root family on the original local root interval `[0:2]`. -/
def roots (m : ℕ) (k : CumulantLayerIndex 2) : Finset ℕ :=
  if k.1 = 0 then ∅ else if k.1 = 1 then Finset.Icc 1 (2 * m + 4)
  else terminalRoots m

/-- The same absolute layer 2 in the supplied ambient parameter interval. -/
def terminalLayer (parameters : Proposition325Parameters)
    (hL : 2 ≤ parameters.L) : PositiveCumulantLayerIndex parameters.L :=
  ⟨2, Finset.mem_Icc.mpr ⟨by omega, hL⟩⟩

@[simp] theorem terminalLayer_val (parameters : Proposition325Parameters)
    (hL : 2 ≤ parameters.L) : (terminalLayer parameters hL).1 = 2 := rfl

/-- The two extra labels extend the actual consecutive core label set. -/
theorem core_union_extra_labels (m : ℕ) :
    Finset.Icc 1 (2 * m + 2) ∪ {2 * m + 3, 2 * m + 4} =
      Finset.Icc 1 (2 * m + 4) := by
  ext label
  simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton]
  omega

@[simp] theorem terminalRoots_card (m : ℕ) : (terminalRoots m).card = 3 := by
  simp [terminalRoots]

/-- The original source representative selected at the actual local layer. -/
def localPiece (m : ℕ) (k : PositiveCumulantLayerIndex 2) : LabeledMolecule :=
  if k.1 = 1 then ToyPathLocal.lower m k.1 (Finset.Icc 1 (2 * m + 2))
  else ToyPathLocal.upper m k.1 {1}

/-- In the lower native union each root connects to another root in its
own original summand, so the actual first piece descends into the empty H0. -/
theorem lower_descends_empty (m k : ℕ) :
    Definition514RootDescendsIntoLabels
      (ToyPathLocal.lower m k (Finset.Icc 1 (2 * m + 2))) ∅ := by
  change Definition514RootDescendsIntoLabels
    (LabeledMolecule.disjointUnion _ _ _ _) (∅ ∪ ∅)
  exact toy_disjointUnion_rootDescendsIntoLabels _ _ _ _ ∅ ∅
    (ToyPathCore.reroot_allroot_descends_empty m k)
    (ToyPathIsolated.singleLayer_descends_empty k (2 * m + 2))

/-- The upper native union descends into all original labels by membership
of each root itself. The original empty tails require no incident atom. -/
theorem upper_descends_all_labels (m k : ℕ) (R : Finset ℕ) :
    Definition514RootDescendsIntoLabels (ToyPathLocal.upper m k R)
      (Finset.Icc 1 (2 * m + 4)) := by
  refine ⟨by rw [ToyPathLocal.upper_labelSet], ?_⟩
  intro root _hroot
  apply definition514RootDescendsInto_at_of_mem
  apply ((ToyPathLocal.upper m k R).labels.mem_linesLabeledBy _ root).mpr
  rw [← ToyPathLocal.upper_labelSet m k R]
  exact ((ToyPathLocal.upper m k R).labels.mem_labelSet _).mpr ⟨root, rfl⟩

private theorem localPiece_exactF
    (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
    (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
    (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)
    (k : PositiveCumulantLayerIndex 2) :
    Definition57ExactIsFRepresentativeAtRoot
      (parameters.definition57ParametersAt
        (equation587AmbientPositiveLayer (terminalLayer parameters hL) k))
      k.1 (roots m (equation587CurrentRootIndex k)) (localPiece m k) := by
  have hk := Finset.mem_Icc.mp k.2
  by_cases hone : k.1 = 1
  · have hF := ToyPathLocal.lower_exactF
      (parameters.definition57ParametersAt
        (equation587AmbientPositiveLayer (terminalLayer parameters hL) k))
      m k.1 hk.1 (Finset.Icc 1 (2 * m + 2)) Finset.Subset.rfl
      (by exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)
      (by change 2 * m + 4 ≤ parameters.Lambda k.1; rwa [hone])
    rw [core_union_extra_labels] at hF
    simpa [localPiece, roots, equation587CurrentRootIndex, hone] using hF
  · have htwo : k.1 = 2 := by omega
    have hF := ToyPathLocal.upper_exactF
      (parameters.definition57ParametersAt
        (equation587AmbientPositiveLayer (terminalLayer parameters hL) k))
      m k.1 hk.1 {1} (by simp) (by simp)
      (by change 2 * m + 4 ≤ parameters.Lambda k.1; rwa [htwo])
    have hroots : ({1} : Finset ℕ) ∪ {2 * m + 3, 2 * m + 4} = terminalRoots m := by
      ext label
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, terminalRoots]
    rw [hroots] at hF
    simpa [localPiece, roots, equation587CurrentRootIndex, htwo] using hF

/-- The existing exact representative sequence on the actual layers 1 and
2, with each source cap taken from that same absolute parameter index. -/
def sequence (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
    (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
    (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2) :
    Equation587ExactRegularRepresentativeSequence parameters
      (terminalLayer parameters hL) (terminalRoots m) where
  roots := roots m
  pieces k := ⟨localPiece m k, localPiece_exactF parameters hL m hcap₁ hcap₂ k⟩
  rootDescends k := by
    have hk := Finset.mem_Icc.mp k.2
    change 1 ≤ k.1 ∧ k.1 ≤ 2 at hk
    by_cases hone : k.1 = 1
    · simpa [localPiece, roots, equation587PreviousRootIndex, hone]
        using lower_descends_empty m k.1
    · have htwo : k.1 = 2 := by omega
      simpa [localPiece, roots, equation587PreviousRootIndex, htwo]
        using upper_descends_all_labels m k.1 {1}
  terminalRoot_eq := rfl

@[simp] theorem sequence_piece (parameters : Proposition325Parameters)
    (hL : 2 ≤ parameters.L) (m : ℕ)
    (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
    (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)
    (k : PositiveCumulantLayerIndex 2) :
    ((sequence parameters hL m hcap₁ hcap₂).pieces k).1 = localPiece m k := rfl

/-- The canonical initial-link labels of the actual first piece are H0. -/
def pregluing (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
    (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
    (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2) :
    Equation588ExactRegularPregluingData parameters
      (terminalLayer parameters hL) (terminalRoots m) where
  toEquation587ExactRegularRepresentativeSequence := sequence parameters hL m hcap₁ hcap₂
  firstInitialLinkLabelSet_eq := ToyPathLocal.lower_initialLinkLabelSet_empty
    m 1 (Finset.Icc 1 (2 * m + 2))

@[simp] theorem pregluing_firstPiece (parameters : Proposition325Parameters)
    (hL : 2 ≤ parameters.L) (m : ℕ)
    (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
    (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2) :
    (pregluing parameters hL m hcap₁ hcap₂).firstPiece =
      ToyPathLocal.lower m 1 (Finset.Icc 1 (2 * m + 2)) := rfl

/-- Only the first piece is nonterminal, and every original line in that
piece is a root. Terminal nonroot core lines remain unrestricted. -/
theorem sequence_nonterminal_allroot (parameters : Proposition325Parameters)
    (hL : 2 ≤ parameters.L) (m : ℕ)
    (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
    (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)
    (k : PositiveCumulantLayerIndex 2)
    (hne : k ≠ equation587TerminalPositiveLayer (terminalLayer parameters hL))
    (line : ((sequence parameters hL m hcap₁ hcap₂).pieces k).1.data.incidence.Line) :
    ((sequence parameters hL m hcap₁ hcap₂).pieces k).1.data.layers.IsRootLine line := by
  have hk := Finset.mem_Icc.mp k.2
  have hone : k.1 = 1 := by
    have hnval : k.1 ≠ 2 := fun heq => hne (Subtype.ext heq)
    omega
  have hall : ∀ p : (localPiece m k).data.incidence.Line,
      (localPiece m k).data.layers.IsRootLine p := by
    have heq : localPiece m k = ToyPathLocal.lower m k.1 (Finset.Icc 1 (2 * m + 2)) :=
      ite_eq_left hone
    rw [heq]
    exact ToyPathLocal.lower_all_roots m k.1
  exact hall line

/-- The full inherited-label kernel follows from actual terminal
occurrences of all line owners, rather than a numerical line count. -/
theorem inheritedLabelKernel (parameters : Proposition325Parameters)
    (hL : 2 ≤ parameters.L) (m : ℕ)
    (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
    (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2) :
    Equation588InheritedLabelKernelExact (sequence parameters hL m hcap₁ hcap₂) :=
  toy_equation588InheritedLabelKernelExact_of_nonterminal_roots
    (sequence parameters hL m hcap₁ hcap₂)
    (sequence_nonterminal_allroot parameters hL m hcap₁ hcap₂)

end
end Boltzmann.Molecule.ToyPathSequence
