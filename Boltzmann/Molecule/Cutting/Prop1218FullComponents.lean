module

public import Boltzmann.Molecule.Cutting.Prop1217
public import Boltzmann.Molecule.Cutting.Remark106

/-!
# Section 13.5: full components of a surviving layer

Source: arXiv:2408.07818v3, printed pages 166--169, and Explanation.pdf,
item 2. The stages need an upper bound for full components in each layer.
Remark 10.6 already proves the corresponding structural statement when the
component carrier is the entire surviving state. Here the carrier is one
layer, while fullness is measured in the entire UD state, exactly as in
`proposition1217FullComponentNumber`.

A surviving layer is the intersection of its old carrier with the surviving
state. Every full new layer component is the same atom set as an old layer
component, and was full in the old state. This gives an injection of the
actual full-component quotient types and hence the count inequality. No
component-count inequality or full-component preservation certificate is an
input. The result covers free cuts represented by shrinking cut states;
it does not identify fixed-cut outputs with such states.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A full component in a surviving layer absorbs every adjacent atom of the
old layer. A removed adjacent atom would leave a fixed port at the full atom. -/
theorem p1218_mem_layer_component_of_full
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {T U V : Finset M.Atom}
    (hkeep : V = U ∩ T) {a : M.AtomIn V}
    (hfull : M.r106IsFullIn T (M.componentOfAtomIn V a))
    {x y : M.Atom} (hx : x ∈ M.componentOfAtomIn V a)
    (hyU : y ∈ U) (hadj : M.BondAdjacent x y) :
    y ∈ M.componentOfAtomIn V a := by
  classical
  have hyT : y ∈ T := by
    by_contra hy
    exact M.r106_not_isFullIn_of_fixedPortsIn_nonempty htop hbottom hx
      (M.r106_fixedPortsIn_nonempty_of_bondAdjacent hpath hadj hy) hfull
  have hyV : y ∈ V := by rw [hkeep]; exact Finset.mem_inter.mpr ⟨hyU, hyT⟩
  obtain ⟨hxV, hxsame⟩ := (M.mem_componentOfAtomIn V a x).mp hx
  exact (M.mem_componentOfAtomIn V a y).mpr ⟨hyV,
    M.r106_sameBondComponentWithin_trans
      (M.r106_sameBondComponentWithin_rel ⟨y, hyV⟩ ⟨x, hxV⟩
        (M.bondAdjacent_symm hadj)) hxsame⟩

/-- Full surviving layer components are unchanged atom sets, even though the
layer carrier is smaller than the full cut state. -/
theorem p1218_full_layer_component_eq
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {T U V : Finset M.Atom}
    (hkeep : V = U ∩ T) {a : M.AtomIn V}
    (hfull : M.r106IsFullIn T (M.componentOfAtomIn V a)) :
    M.componentOfAtomIn U ⟨a.1, by
      have h : V ⊆ U := by rw [hkeep]; exact Finset.inter_subset_left
      exact h a.2⟩ =
      M.componentOfAtomIn V a := by
  classical
  have hVU : V ⊆ U := by rw [hkeep]; exact Finset.inter_subset_left
  have stable {x y : M.AtomIn U} (h : M.SameBondComponentWithin U x y) :
      (x.1 ∈ M.componentOfAtomIn V a ↔ y.1 ∈ M.componentOfAtomIn V a) := by
    induction h with
    | rel x y hxy =>
        exact ⟨fun hx => p1218_mem_layer_component_of_full hpath htop hbottom
          hkeep hfull hx y.2 hxy,
          fun hy => p1218_mem_layer_component_of_full hpath htop hbottom
            hkeep hfull hy x.2 (M.bondAdjacent_symm hxy)⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  ext b
  constructor
  · intro hb
    obtain ⟨hbU, hsame⟩ := (M.mem_componentOfAtomIn U _ b).mp hb
    exact (stable hsame).mpr (M.mem_componentOfAtomIn_self V a)
  · intro hb
    obtain ⟨hbV, hsame⟩ := (M.mem_componentOfAtomIn V a b).mp hb
    exact (M.mem_componentOfAtomIn U _ b).mpr
      ⟨hVU hbV, M.r106_sameBondComponentWithin_mono hVU hsame⟩

/-- The actual full-component count of a restricted layer cannot increase
under free cuts. Fullness is tested in `T` and `S`, not in the isolated layer. -/
theorem p1218_full_layer_component_count_le
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S T U V : Finset M.Atom} (hTS : T ⊆ S) (hkeep : V = U ∩ T) :
    Nat.card {c : M.BondComponent V // M.r106IsFullIn T (M.componentOfClass V c)} ≤
      Nat.card {c : M.BondComponent U // M.r106IsFullIn S (M.componentOfClass U c)} := by
  classical
  have hVU : V ⊆ U := by rw [hkeep]; exact Finset.inter_subset_left
  have hVT : V ⊆ T := by rw [hkeep]; exact Finset.inter_subset_right
  let source := {c : M.BondComponent V // M.r106IsFullIn T (M.componentOfClass V c)}
  let target := {c : M.BondComponent U // M.r106IsFullIn S (M.componentOfClass U c)}
  let representative (c : source) : M.AtomIn V := Quotient.out c.1
  let original (c : source) : M.BondComponent U :=
    M.atomBondComponent U ⟨(representative c).1, hVU (representative c).2⟩
  have rep_eq (c : source) : M.atomBondComponent V (representative c) = c.1 :=
    Quotient.out_eq c.1
  have atoms_eq (c : source) : M.componentOfClass U (original c) =
      M.componentOfClass V c.1 := by
    have hfull : M.r106IsFullIn T (M.componentOfAtomIn V (representative c)) := by
      simpa only [componentOfAtomIn, rep_eq] using c.2
    have eq := p1218_full_layer_component_eq hpath htop hbottom hkeep hfull
    simpa only [componentOfAtomIn, rep_eq] using eq
  have full (c : source) : M.r106IsFullIn S (M.componentOfClass U (original c)) := by
    rw [atoms_eq c]
    exact M.r106_isFullIn_of_isFullIn_of_subset hpath hreg htop hbottom hTS
      (fun _ ha => hVT (M.componentOfClass_subset V c.1 ha)) c.2
  let f : source → target := fun c => ⟨original c, full c⟩
  apply Nat.card_le_card_of_injective f
  intro c e heq
  have horiginal : original c = original e := congrArg Subtype.val heq
  have hatoms : M.componentOfClass V c.1 = M.componentOfClass V e.1 := by
    rw [← atoms_eq c, ← atoms_eq e, horiginal]
  have hmem : (representative c).1 ∈ M.componentOfClass V c.1 :=
    (M.mem_componentOfClass V c.1 _).mpr ⟨(representative c).2, rep_eq c⟩
  rw [hatoms] at hmem
  obtain ⟨_, hclass⟩ := (M.mem_componentOfClass V e.1 _).mp hmem
  exact Subtype.ext ((rep_eq c).symm.trans hclass)

/-- The precise count used by Reduction 2 has the required monotonicity.
The hypotheses describe restriction of the original state and layer; no new
UD partition, forest, or numerical certificate is assumed. -/
theorem proposition1217FullComponentNumber_mono_cut
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (before after : M.proposition1217UD)
    (hstate : after.state ⊆ before.state)
    (hupper : after.upper = before.upper ∩ after.state) :
    M.proposition1217FullComponentNumber after ≤
      M.proposition1217FullComponentNumber before :=
  p1218_full_layer_component_count_le hpath hreg htop hbottom hstate hupper

/-- A previously proved Reduction 2 full-component bound remains available
after a free-cut restriction; this consumes the original bound directly. -/
theorem proposition1217FullComponentNumber_bound_after_cut
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (before after : M.proposition1217UD)
    {rho3 cFive : ℝ} (hred : M.proposition1217ReductionTwo hbond before rho3 cFive)
    (hstate : after.state ⊆ before.state)
    (hupper : after.upper = before.upper ∩ after.state) :
    (M.proposition1217FullComponentNumber after : ℝ) ≤ 10 * cFive⁻¹ * rho3 :=
  (Nat.cast_le.mpr (proposition1217FullComponentNumber_mono_cut
    hpath hreg htop hbottom before after hstate hupper)).trans hred.fullComponents

/-- Restrict both layers to an actual surviving state. This constructs the
partition identities rather than taking a new partition as a certificate. -/
def proposition1217UD.restrict (U : M.proposition1217UD)
    (T : Finset M.Atom) (hT : T ⊆ U.state) : M.proposition1217UD where
  state := T
  upper := U.upper ∩ T
  lower := U.lower ∩ T
  union_eq := by
    classical
    ext a
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      have hor : a ∈ U.upper ∨ a ∈ U.lower := by
        have hu : a ∈ U.upper ∪ U.lower := by rw [U.union_eq]; exact hT h
        exact Finset.mem_union.mp hu
      exact hor.elim (fun hu => Or.inl ⟨hu, h⟩) (fun hl => Or.inr ⟨hl, h⟩)
  disjoint_parts := U.disjoint_parts.mono Finset.inter_subset_left Finset.inter_subset_left

/-- Cutting an arbitrary atom set as free in the existing cut-state model
leaves this explicitly constructed UD partition. -/
def proposition1217UD.afterFreeCut (U : M.proposition1217UD)
    (A : Finset M.Atom) : M.proposition1217UD :=
  U.restrict (U.state \ A) Finset.sdiff_subset

/-- The original full-component counter decreases on this actual free-cut
remainder, with all carrier identities discharged by construction. -/
theorem proposition1217FullComponentNumber_afterFreeCut_le
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (U : M.proposition1217UD) (A : Finset M.Atom) :
    M.proposition1217FullComponentNumber (U.afterFreeCut A) ≤
      M.proposition1217FullComponentNumber U :=
  proposition1217FullComponentNumber_mono_cut hpath hreg htop hbottom U
    (U.afterFreeCut A) Finset.sdiff_subset rfl

/-- A Reduction 2 input supplies its original numerical bound to every such
free-cut remainder, without a separate post-cut bound assumption. -/
theorem proposition1217FullComponentNumber_afterFreeCut_bound
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cFive : ℝ} (hred : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (A : Finset M.Atom) :
    (M.proposition1217FullComponentNumber (U.afterFreeCut A) : ℝ) ≤
      10 * cFive⁻¹ * rho3 :=
  (Nat.cast_le.mpr (proposition1217FullComponentNumber_afterFreeCut_le
    hpath hreg htop hbottom U A)).trans hred.fullComponents

end Boltzmann.Molecule.RawIncidence
