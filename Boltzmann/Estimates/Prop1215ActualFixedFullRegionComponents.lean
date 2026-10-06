module

public import Boltzmann.Estimates.Prop1215OptionTwoRetainedBoundary
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedComponents

/-!
# Exact components of a full retained region

Fullness makes the source region's ordinary paths surviving paths. The
literal atom equivalence therefore gives a genuine component equivalence
and exact component member readers in the actual fixed output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Classical MoleculeData.GeneralCutComponents

/-- On a full source region, native fixed-output connectivity is exactly
source connectivity under literal decoding. -/
theorem q1215_actual_fixed_full_component_iff
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S K : Finset data.incidence.Atom) (inside : K ⊆ S)
    (full : data.incidence.r106IsFullIn S K) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ K)
    let equiv := p1218_actual_fixed_atomIn_equiv data wf S K inside
    ∀ a b : fixed.incidence.AtomIn B,
      fixed.incidence.SameBondComponentWithin B a b ↔
        data.incidence.SameBondComponentWithin K (equiv a) (equiv b) := by
  intro fixed atoms B equiv a b
  rw [p1218_actual_fixed_postCut_component_iff data wf regular
    wf.linePathWellFormed.bondOrientation S K inside]
  constructor
  · exact data.incidence.sameBondComponentWithin_of_postCutSameComponentWithin
  · have lift : ∀ c d : data.incidence.AtomIn K,
        data.incidence.SameBondComponentWithin K c d →
          data.incidence.PostCutSameComponentWithin S K c d := by
      intro c d connected
      induction connected with
      | rel c d edge =>
          exact Relation.EqvGen.rel _ _ (data.incidence.postCutBondAdjacent_of_bondAdjacent_of_degreeIn
            wf.linePathWellFormed wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts (full c.val c.property) edge)
      | refl c => exact Relation.EqvGen.refl _
      | symm c d _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans c d e _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
    exact lift (equiv a) (equiv b)

/-- Regional components of a full region in an actual fixed output correspond
through the exact literal atom equivalence. -/
noncomputable def q1215_actual_fixed_full_component_equiv
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S K : Finset data.incidence.Atom) (inside : K ⊆ S)
    (full : data.incidence.r106IsFullIn S K) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ K)
    fixed.incidence.BondComponent B ≃ data.incidence.BondComponent K := by
  intro fixed atoms B
  let equiv := p1218_actual_fixed_atomIn_equiv data wf S K inside
  let map : fixed.incidence.BondComponent B → data.incidence.BondComponent K :=
    Quotient.lift (fun a => data.incidence.atomBondComponent K (equiv a)) (by
      intro a b connected
      exact (data.incidence.bondComponentMk_eq_iff K _ _).mpr
        ((q1215_actual_fixed_full_component_iff data wf regular S K inside full a b).mp connected))
  apply Equiv.ofBijective map
  constructor
  · intro c d
    refine Quotient.inductionOn₂ c d ?_
    intro a b equal
    apply (fixed.incidence.bondComponentMk_eq_iff B a b).mpr
    apply (q1215_actual_fixed_full_component_iff data wf regular S K inside full a b).mpr
    exact (data.incidence.bondComponentMk_eq_iff K (equiv a) (equiv b)).mp equal
  · intro c
    refine Quotient.inductionOn c ?_
    intro a
    refine ⟨fixed.incidence.atomBondComponent B (equiv.symm a), ?_⟩
    change data.incidence.atomBondComponent K (equiv (equiv.symm a)) = _
    rw [equiv.apply_symm_apply]
    rfl

/-- The component equivalence preserves exact decoded member atoms,
not just component cardinalities. -/
theorem q1215_actual_fixed_full_component_members
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S K : Finset data.incidence.Atom) (inside : K ⊆ S)
    (full : data.incidence.r106IsFullIn S K) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ K)
    let equiv := q1215_actual_fixed_full_component_equiv data wf regular S K inside full
    ∀ (c : fixed.incidence.BondComponent B) (a : fixed.incidence.Atom),
      a ∈ fixed.incidence.componentOfClass B c ↔
        (atoms a).val ∈ data.incidence.componentOfClass K (equiv c) := by
  intro fixed atoms B equiv c a
  constructor
  · intro member
    obtain ⟨inB, equal⟩ := (fixed.incidence.mem_componentOfClass B c a).mp member
    exact (data.incidence.mem_componentOfClass K (equiv c) (atoms a).val).mpr
      ⟨(Finset.mem_filter.mp inB).2, congrArg equiv equal⟩
  · intro member
    obtain ⟨inK, equal⟩ := (data.incidence.mem_componentOfClass K (equiv c) (atoms a).val).mp member
    have inB : a ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, inK⟩
    apply (fixed.incidence.mem_componentOfClass B c a).mpr
    refine ⟨inB, equiv.injective ?_⟩
    exact equal

end Boltzmann.HardSphere
