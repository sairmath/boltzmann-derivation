module

public import Boltzmann.Molecule.Cutting.Prop123Forest
public import Boltzmann.Molecule.Cutting.Prop125Choice1
public import Boltzmann.Molecule.Cutting.Definition94Toy
public import Boltzmann.Molecule.Cutting.InitialGainGoodness

/-!
# Proposition 12.3, large root: every UP piece is classified

Locked source: arXiv:2408.07818v3, Proposition 12.2(1) (printed pages
127–128: "the molecule `M` is cut into elementary molecules, and
`#{33B} = #{44} = 0`"), the proof of Proposition 12.3 (printed pages
129–131: "we simply cut the whole molecule `M` using UP"), Definition 9.4
(printed pages 83–84), and the author's initial-gain correction recorded in
`tmp/C1729_AUTHOR_INITIAL_GAIN_CORRECTION.md` (item 4: a `{3}`, `{4}` or
empty end containing a selected initial-gain bottom end is also good).

Every piece cut along a complete execution of UP on a full molecule is a
`{2}`, `{3}`, `{4}` or `{33A}` molecule. Each such piece is classified by the
corrected Definition 9.4 of `InitialGainGoodness`: a `{4}` is bad, a `{2}` is
normal, and a `{3}` or `{33A}` is good or normal, for every gain set, every
goodness context and every list of earlier components.

Structural premise: `NoTwoOvSegments` (Proposition 10.4(2)) is an explicit
hypothesis. It is used by the existing proof of Proposition 12.2(1)
(`upStep_pieceShape`) and is not derived here.

Nonclaims: no count of good or bad molecules, no part of Proposition 9.7 or
of the large-root producer is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- **Proposition 12.2(1) on the recorded pieces.** Along a complete
execution of UP from the whole molecule, every recorded piece is a `{2}`,
`{3}`, `{4}` or `{33A}` molecule. `NoTwoOvSegments` (Proposition 10.4(2)) is
an explicit structural premise. -/
theorem largeRoot_upRunPieces_shape (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hnoTop : M.NoCTopFixedEnd) {fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) :
    ∀ X ∈ M.upRunPieces steps, X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA := by
  intro X hX
  obtain ⟨st, A, hmem, hA, rfl⟩ := M.exists_step_of_mem_upRunPieces steps hX
  obtain ⟨hinv, hmono, -⟩ := hrun.entry_spec M hpath hacyclic hreg htop hbottom h104
    M.toyUp_initial_invariant (M.monoProperty_initialUpState hnoTop) (st, A) hmem
  obtain ⟨next, hstep⟩ := hrun.exists_step_of_mem_steps (st, A) hmem
  rcases M.upStep_pieceShape hpath hacyclic hreg htop hbottom h104 hstep hinv hmono
    (Finset.nonempty_iff_ne_empty.mpr hA) with h | h | h | h
  · exact Or.inl ((CutComponent.piece_remainderOf_isTwo_iff M hpath hacyclic hreg _ _).mpr h)
  · exact Or.inr (Or.inl
      ((CutComponent.piece_remainderOf_isThree_iff M hpath hacyclic hreg _ _).mpr h))
  · exact Or.inr (Or.inr (Or.inl
      ((CutComponent.piece_remainderOf_isFour_iff M hpath hacyclic hreg _ _).mpr h)))
  · exact Or.inr (Or.inr (Or.inr
      ((CutComponent.piece_remainderOf_isThirtyThreeA_iff M hpath hacyclic hreg _ _).mpr h)))

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.InitialGainGoodness.Component

open Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

variable {data : MoleculeData}

/-- **Corrected Definition 9.4 on the four UP shapes.** A `{2}`, `{3}`, `{4}`
or `{33A}` piece is good, normal or bad for every selected gain set, goodness
context and list of earlier components. -/
theorem largeRoot_classified_of_shape (gain : InitialGainSet data) {d : ℕ}
    (ctx : GoodnessContext d data.incidence) (earlier : data.incidence.CutMolecule)
    {X : data.incidence.CutComponent}
    (shape : X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA) :
    IsGood gain ctx earlier X ∨ IsNormal gain ctx earlier X ∨ GoodnessContext.IsBad X := by
  rcases shape with two | three | four | thirtyThree
  · exact Or.inr (Or.inl (Or.inl two))
  · by_cases good : IsGoodThree gain ctx earlier X
    · rcases good with old | ⟨_, marked⟩
      · exact Or.inl (Or.inl (Or.inl old))
      · exact Or.inl (Or.inr ⟨Or.inl three, marked⟩)
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨three, good⟩)))
  · exact Or.inr (Or.inr four)
  · by_cases good : ctx.IsGoodThirtyThreeA X
    · exact Or.inl (Or.inl (Or.inr (Or.inl good)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨thirtyThree, good⟩)))

/-- **Every position of a complete UP execution is classified** by the
corrected Definition 9.4, read among the components listed before it.
`NoTwoOvSegments` (Proposition 10.4(2)) is an explicit structural premise. -/
theorem largeRoot_classified_upRunPieces (hpath : data.incidence.LinePathWellFormed)
    (hacyclic : data.incidence.ParentAcyclic) (hreg : data.incidence.IsRegular)
    (htop : data.incidence.AtomsHaveTwoTopPorts)
    (hbottom : data.incidence.AtomsHaveTwoBottomPorts)
    (h104 : data.incidence.NoTwoOvSegments) (hnoTop : data.incidence.NoCTopFixedEnd)
    {fin : UpState data.incidence}
    {steps : List (UpState data.incidence × Finset data.incidence.Atom)}
    (hrun : data.incidence.ToyUpRun data.incidence.initialUpState steps fin)
    (gain : InitialGainSet data) {d : ℕ} (ctx : GoodnessContext d data.incidence) :
    ∀ (i : ℕ) (X : data.incidence.CutComponent),
      (data.incidence.upRunPieces steps)[i]? = some X →
        IsGood gain ctx ((data.incidence.upRunPieces steps).take i) X ∨
          IsNormal gain ctx ((data.incidence.upRunPieces steps).take i) X ∨
            GoodnessContext.IsBad X := by
  intro i X hX
  exact largeRoot_classified_of_shape gain ctx _
    (data.incidence.largeRoot_upRunPieces_shape hpath hacyclic hreg htop hbottom h104 hnoTop
      hrun X (List.mem_of_getElem? hX))

/-- A corrected good component has atoms. -/
theorem largeRoot_atoms_nonempty_of_isGood (gain : InitialGainSet data) {d : ℕ}
    (ctx : GoodnessContext d data.incidence) {earlier : data.incidence.CutMolecule}
    {X : data.incidence.CutComponent} (good : IsGood gain ctx earlier X) :
    X.atoms.Nonempty := by
  rcases good with old | ⟨three | four, _⟩
  · exact (GoodnessContext.IsGood.isElementary ctx old).atoms_nonempty
  · exact CutComponent.IsElementary.atoms_nonempty (Or.inr (Or.inl three))
  · exact CutComponent.IsElementary.atoms_nonempty (Or.inr (Or.inr (Or.inl four)))

end Boltzmann.Molecule.InitialGainGoodness.Component
