module

public import Boltzmann.Molecule.Definition812CutOutputVolume

/-!
# Actual outer-dependent cut parameters and ordered ordinary integrals

Locked source: arXiv:2408.07818v3, Definition 8.3(1), Definition 8.12(2)
and Proposition 8.14, printed pages 68--73. This is the C-only ordinary cut,
not the general O-segment surgery in Definition 8.3(2)/8.12(3).

Actual edge identities prove that free-output fixed ends are inherited
parameters, and remainder fixed ends read only inherited parameters or
the OUTER free integrated phases. They never read INNER integration
coordinates. Both actual standalone states are reconstructed exactly.
Ordinary Tonelli/Fubini retains the same original Q through the inverse
coordinate chart. This is not singular contact-operator composition.
No fullness, physical acceptance, unrestricted Delta or full Proposition
8.14 closure is asserted. See docs/CUT_ORDERED_INTEGRATION_C542.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical
noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

private abbrev edges (side : Bool) :=
  data.incidence.toyCutOutputEdgeEquiv selection (data.toyCutLayers wellFormed selection)
    (data.toyCutLinks wellFormed selection) (data.toyCutData_wellFormed wellFormed selection) side

/-- Within either actual standalone output, original-edge decoding is
injective. Distinct free/fixed copies occur on DIFFERENT output sides. -/
theorem toyCutOutputEdgeOriginal_injective (side : Bool) :
    Function.Injective (data.toyCutOutputEdgeOriginal wellFormed selection side) := by
  intro first second same
  let decode := edges data wellFormed selection side
  apply decode.injective
  apply Subtype.ext
  apply (data.incidence.toyCutEdgeEquiv selection).injective
  apply Subtype.ext
  apply Prod.ext same
  exact (decode first).property.trans (decode second).property.symm

/-- The free output creates no new fixed parameter: every one of its
fixed ends is an actual inherited original fixed end. -/
theorem toyCutFreeFixedEdge_original_mem
    (edge : Definition73FixedEdge (data.toyCutOutput wellFormed selection true).incidence) :
    data.toyCutOutputEdgeOriginal wellFormed selection true edge.val ∈
      data.incidence.fixedEndEdges := by
  let decode := edges data wellFormed selection true
  have form := ((data.toyCutOutput wellFormed selection true).incidence.mem_fixedEndEdges edge.val).mp
    edge.property
  change (data.incidence.toyCutRaw selection).edgeForm (decode edge.val).val =
    .nonemptyEnd .fixed at form
  rw [data.incidence.toyCutRaw_edgeForm, (decode edge.val).property] at form
  by_cases cross : data.incidence.ToyCutCrosses selection
      (data.incidence.toyCutEdgeEquiv selection (decode edge.val).val).val.1
  · simp only [ite_eq_left cross, ite_true, EdgeForm.nonemptyEnd.injEq,
      reduceCtorEq] at form
  · rw [ite_eq_right cross] at form
    exact (data.incidence.mem_fixedEndEdges _).mpr form

/-- An actual fixed parameter of the remainder which was originally
integrated comes from an actual free-output integrated coordinate. -/
theorem toyCutRemainderFixedEdge_exists_free
    (edge : Definition73FixedEdge (data.toyCutOutput wellFormed selection false).incidence)
    (star : data.toyCutOutputEdgeOriginal wellFormed selection false edge.val ∈
      data.incidence.starEdges) :
    ∃ free : Definition73StarEdge (data.toyCutOutput wellFormed selection true).incidence,
      (data.toyCutOutputStarSumEquiv wellFormed selection (Sum.inl free)).val =
        data.toyCutOutputEdgeOriginal wellFormed selection false edge.val := by
  let source : Definition73StarEdge data.incidence :=
    ⟨data.toyCutOutputEdgeOriginal wellFormed selection false edge.val, star⟩
  obtain ⟨output, same⟩ := (data.toyCutOutputStarSumEquiv wellFormed selection).surjective source
  cases output with
  | inl free => exact ⟨free, congrArg Subtype.val same⟩
  | inr fixed =>
    have original := congrArg Subtype.val same
    rw [data.toyCutOutputStarSumEquiv_inr wellFormed selection] at original
    have equal := data.toyCutOutputEdgeOriginal_injective wellFormed selection false original
    have member := fixed.property
    rw [equal] at member
    exact False.elim
      ((((data.toyCutOutput wellFormed selection false).incidence.not_mem_starEdges_iff_mem_fixedEndEdges
        edge.val).mpr edge.property) member)

/-- Read each free-output fixed edge from its actual inherited original
fixed parameter, without integrating it. -/
def toyCutFreeFixedEdgeOriginal
    (edge : Definition73FixedEdge (data.toyCutOutput wellFormed selection true).incidence) :
    Definition73FixedEdge data.incidence :=
  ⟨data.toyCutOutputEdgeOriginal wellFormed selection true edge.val,
    data.toyCutFreeFixedEdge_original_mem wellFormed selection edge⟩

/-- Every remainder parameter reads either an inherited original fixed
end or the actual free copy of its crossing bond. It never reads a
remainder integrated coordinate. -/
def toyCutRemainderFixedEdgeSource
    (edge : Definition73FixedEdge (data.toyCutOutput wellFormed selection false).incidence) :
    Definition73FixedEdge data.incidence ⊕
      Definition73StarEdge (data.toyCutOutput wellFormed selection true).incidence :=
  if star : data.toyCutOutputEdgeOriginal wellFormed selection false edge.val ∈
      data.incidence.starEdges then
    Sum.inr (data.toyCutRemainderFixedEdge_exists_free wellFormed selection edge star).choose
  else
    Sum.inl ⟨data.toyCutOutputEdgeOriginal wellFormed selection false edge.val,
      (data.incidence.not_mem_starEdges_iff_mem_fixedEndEdges _).mp star⟩

/-- The fixed-parameter decoder retains the exact original edge on BOTH
branches, not just equality of phase spaces or carrier sizes. -/
theorem toyCutRemainderFixedEdgeSource_original
    (edge : Definition73FixedEdge (data.toyCutOutput wellFormed selection false).incidence) :
    (match data.toyCutRemainderFixedEdgeSource wellFormed selection edge with
      | Sum.inl inherited => inherited.val
      | Sum.inr free => (data.toyCutOutputStarSumEquiv wellFormed selection (Sum.inl free)).val) =
        data.toyCutOutputEdgeOriginal wellFormed selection false edge.val := by
  unfold toyCutRemainderFixedEdgeSource
  split_ifs with star
  · exact (data.toyCutRemainderFixedEdge_exists_free wellFormed selection edge star).choose_spec
  · rfl

end
end Boltzmann.Molecule.MoleculeData
