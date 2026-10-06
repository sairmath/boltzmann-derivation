module

public import Boltzmann.Estimates.Section15QuantitativeTreeNativeClassify
public import Boltzmann.Estimates.Section15QuantitativeTreeTopMolecule
public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Molecule.Cutting.Section15CombinedProfiles
public import Boltzmann.Molecule.ActualSplittingOperationTree

/-!
# Section 15 trees: the profile splitting of the DOWN sequence

Source: arXiv:2408.07818v3, printed page 178 ("first cut `Mℓ` as free, then
cut it using Proposition 15.1"), Proposition 15.1 with the indicator preamble
of Definition 15.9 (printed pages 177 and 181: one finite strong/weak profile
splitting of the input), Definition 8.9 (printed page 69: a splitting
decomposes `1` into the indicators of its sub-cases), Definition 3.1(1c) and
the time domain of Definition 7.3 (a parent is later than its child).

Proposition 15.1 acts on one combined profile cell of its source `N` at a
time, with a support whose points have the parent-time order.  The Chapter 15
word reads `N` inside the class molecule through a base correspondence
`base` of `N` with an atom set of the class, by copying coordinates
(`base.reader`).  This module proves:

* splitting by the value of any function into a finite type is a splitting of
  Definition 8.9, with measurable cases when the fibers are measurable
  (`ProfileSplit`);
* a base correspondence carries the parent relation of `N` to the class
  molecule (`BaseCorrespondence.parent_atomOf`);
* every point of the support of a qualified input (GAIN's original PLUS `Q`
  is nonzero there) lies in the Definition 7.3 time domain, so a parent is
  strictly later than its child (`QualifiedSupport.time_lt_of_parent`);
* the combined profile of a state read on `N` (`coreProfile`) has measurable
  fibers, and the read state of every support point lies in the
  parent-time-ordered part of its profile cell (`coreSupport`,
  `coreReader_mem_coreSupport`): exactly the `contained` and `ordered`
  inputs of Proposition 15.1.

Nonclaims: no word, tree, classification, count or estimate is produced here,
Proposition 15.1 is not applied, and nothing about Proposition 6.3 is
asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified

noncomputable section
attribute [local instance] Classical.propDecidable

/-! ## Splitting by the value of a function -/

namespace ProfileSplit

variable {V : Type} {ι : Type} [Fintype ι]

/-- The sub-cases of the splitting by the value of `f`, one for each value,
indexed by `Fin |ι|`. -/
def cases (f : V → ι) : Fin (Fintype.card ι) → Set V :=
  fun j => f ⁻¹' {(Fintype.equivFin ι).symm j}

theorem mem_cases_iff (f : V → ι) (j : Fin (Fintype.card ι)) (x : V) :
    x ∈ cases f j ↔ f x = (Fintype.equivFin ι).symm j :=
  Iff.rfl

/-- **Definition 8.9**: the sub-cases decompose `1`. -/
theorem splitWellFormed (f : V → ι) : OperationTree.SplitWellFormed (cases f) := by
  intro x
  refine ⟨Fintype.equivFin ι (f x), ?_, ?_⟩
  · show f x = (Fintype.equivFin ι).symm (Fintype.equivFin ι (f x))
    rw [Equiv.symm_apply_apply]
  · intro j hj
    have hfx : f x = (Fintype.equivFin ι).symm j := hj
    rw [hfx, Equiv.apply_symm_apply]

/-- The sub-cases are measurable when the fibers of `f` are. -/
theorem measurableSet_cases [MeasurableSpace V] (f : V → ι)
    (hf : ∀ p, MeasurableSet (f ⁻¹' {p})) (j : Fin (Fintype.card ι)) :
    MeasurableSet (cases f j) :=
  hf _

end ProfileSplit

/-! ## The parent relation through a base correspondence -/

namespace BaseCorrespondence

variable {N : MoleculeData} {M : RawIncidence} {T : Finset M.Atom}
  (base : BaseCorrespondence N M T)

/-- **A base correspondence carries the parent relation.**  The two ports of
a bond of `N` become two distinct ports of one edge of `M`, which is
therefore a bond of `M` with the same parent and child. -/
theorem parent_atomOf (hM : M.LinePathWellFormed) {a b : N.incidence.Atom}
    (h : N.incidence.Parent a b) : M.Parent (base.atomOf a) (base.atomOf b) := by
  obtain ⟨e, -, ha, hb⟩ := h
  obtain ⟨p, hpa, hps, hpe⟩ := (N.incidence.edgeAtAtomOnSide_iff _ _ _).mp ha
  obtain ⟨q, hqa, hqs, hqe⟩ := (N.incidence.edgeAtAtomOnSide_iff _ _ _).mp hb
  have hpA : M.portAtom (base.portOf p) = base.atomOf a := by
    rw [← base.portAtom_eq, hpa]
  have hqA : M.portAtom (base.portOf q) = base.atomOf b := by
    rw [← base.portAtom_eq, hqa]
  have hpS : M.portSide (base.portOf p) = .bottom := by
    rw [← base.portSide_eq, hps]
  have hqS : M.portSide (base.portOf q) = .top := by
    rw [← base.portSide_eq, hqs]
  have hpE : M.portEdge (base.portOf p) = base.edgeOf e := by
    rw [← base.portEdge_eq, hpe]
  have hqE : M.portEdge (base.portOf q) = base.edgeOf e := by
    rw [← base.portEdge_eq, hqe]
  have hne : base.portOf p ≠ base.portOf q := by
    intro same
    rw [same, hqS] at hpS
    exact Side.noConfusion hpS
  have hpMem : base.portOf p ∈ M.portsOfEdge (base.edgeOf e) := (M.mem_portsOfEdge _ _).mpr hpE
  have hqMem : base.portOf q ∈ M.portsOfEdge (base.edgeOf e) := (M.mem_portsOfEdge _ _).mpr hqE
  have hbond : M.edgeForm (base.edgeOf e) = .bond := by
    cases hform : M.edgeForm (base.edgeOf e) with
    | bond => rfl
    | nonemptyEnd status =>
        have hcard := hM.nonemptyEndArity _ status hform
        exact absurd (Finset.card_le_one.mp (le_of_eq hcard) _ hpMem _ hqMem) hne
    | emptyEnd =>
        have hcard := hM.emptyEndArity _ hform
        rw [Finset.card_eq_zero] at hcard
        rw [hcard] at hpMem
        exact absurd hpMem (Finset.notMem_empty _)
  refine ⟨base.edgeOf e, hbond, ?_, ?_⟩
  · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨base.portOf p, hpA, hpS, hpE⟩
  · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨base.portOf q, hqA, hqS, hqE⟩

end BaseCorrespondence

/-! ## The time order on the support of a qualified input -/

namespace QualifiedSupport

variable {S : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-- A support point of a qualified input lies in the Definition 7.3 time
domain: outside it GAIN's original PLUS `Q` vanishes. -/
theorem mem_timeDomain (input : QualifiedSourceInput S family d epsilon)
    {x : Definition73RealAssociatedVariables d S.molecule.data.incidence}
    (hx : x ∈ input.support) :
    x.2 ∈ definition73RealAssociatedTimeDomain S.molecule.data.layers input.tau := by
  by_contra hnot
  apply hx.1
  unfold QualifiedSourceInput.originalPlusQ
  rw [ite_eq_right hnot, mul_zero]

/-- **On the support a parent is strictly later than its child.** -/
theorem time_lt_of_parent (input : QualifiedSourceInput S family d epsilon)
    {x : Definition73RealAssociatedVariables d S.molecule.data.incidence}
    (hx : x ∈ input.support) {a b : S.molecule.data.incidence.Atom}
    (h : S.molecule.data.incidence.Parent a b) : x.2 b < x.2 a :=
  (mem_timeDomain input hx).2 a b h

end QualifiedSupport

/-! ## The profile of a state, read on the native source -/

section Core

variable {S : InitialGainMolecule} {d : ℕ} {N : MoleculeData}
  {T : Finset S.molecule.data.incidence.Atom}
  (base : BaseCorrespondence N S.molecule.data.incidence T) (hfull : S.molecule.data.IsFull)
  (o : N.incidence.BondOrientationWellFormed) (epsilon : ℝ)

/-- A state of the class read on the native source: the full all-edge chart
followed by the coordinate copy `base.reader`. -/
def coreReader (x : Definition73RealAssociatedVariables d S.molecule.data.incidence) :
    Definition73AllEdgeRealAssociatedVariables d N.incidence :=
  base.reader (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull x)

/-- The atom times are copied unchanged. -/
theorem coreReader_time (x : Definition73RealAssociatedVariables d S.molecule.data.incidence)
    (a : N.incidence.Atom) : (coreReader base hfull x).2 a = x.2 (base.atomOf a) :=
  rfl

theorem measurable_coreReader : Measurable (coreReader (d := d) base hfull) :=
  (TopMolecule.measurable_coordinateCopy base.edgeOf base.atomOf).comp
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable

/-- The combined strong/weak profile of Proposition 15.1 of a state, read on
the native source. -/
def coreProfile (x : Definition73RealAssociatedVariables d S.molecule.data.incidence) :
    N.incidence.Section15CombinedProfile o :=
  N.incidence.section15CombinedProfile o d epsilon (coreReader base hfull x)

/-- A fiber of the profile is the read-back of one combined cell. -/
theorem coreProfile_fiber (P : N.incidence.Section15CombinedProfile o) :
    coreProfile base hfull o epsilon ⁻¹' {P} =
      coreReader (d := d) base hfull ⁻¹' N.incidence.section15CombinedCell o d epsilon P := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact (N.incidence.section15CombinedCell_iff o d epsilon P _).symm

theorem measurableSet_coreProfile_fiber (P : N.incidence.Section15CombinedProfile o) :
    MeasurableSet (coreProfile (d := d) base hfull o epsilon ⁻¹' {P}) := by
  rw [coreProfile_fiber]
  exact (N.incidence.section15CombinedCell_measurableSet o d epsilon P).preimage
    (measurable_coreReader base hfull)

/-- **The native support of one profile**: its combined cell, with the
parent-time order. -/
def coreSupport (P : N.incidence.Section15CombinedProfile o) :
    Set (Definition73AllEdgeRealAssociatedVariables d N.incidence) :=
  N.incidence.section15CombinedCell o d epsilon P ∩
    {w | ∀ a b, N.incidence.Parent a b → w.2 b ≤ w.2 a}

/-- The `contained` input of Proposition 15.1. -/
theorem coreSupport_subset (P : N.incidence.Section15CombinedProfile o) :
    coreSupport (d := d) o epsilon P ⊆ N.incidence.section15CombinedCell o d epsilon P :=
  Set.inter_subset_left

/-- The `ordered` input of Proposition 15.1. -/
theorem coreSupport_ordered (P : N.incidence.Section15CombinedProfile o) :
    ∀ w ∈ coreSupport (d := d) o epsilon P, ∀ a b, N.incidence.Parent a b → w.2 b ≤ w.2 a :=
  fun _ hw => hw.2

/-- **Every support point is read into the native support of its profile.** -/
theorem coreReader_mem_coreSupport {family : Family}
    (input : QualifiedSourceInput S family d epsilon)
    {x : Definition73RealAssociatedVariables d S.molecule.data.incidence}
    (hx : x ∈ input.support) :
    coreReader base hfull x ∈ coreSupport o epsilon (coreProfile base hfull o epsilon x) := by
  refine ⟨(N.incidence.section15CombinedCell_iff o d epsilon _ _).mpr rfl, ?_⟩
  intro a b hab
  rw [coreReader_time, coreReader_time]
  exact (QualifiedSupport.time_lt_of_parent input hx
    (base.parent_atomOf S.molecule.wellFormed.linePathWellFormed hab)).le

end Core

end
end Boltzmann.Estimates.Section15QuantitativeTree
