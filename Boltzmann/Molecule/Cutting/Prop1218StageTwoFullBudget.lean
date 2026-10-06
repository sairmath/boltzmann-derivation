module

public import Boltzmann.Molecule.Cutting.Prop1218FullComponents
public import Boltzmann.Molecule.Cutting.ToyUpFourComponents
public import Boltzmann.Molecule.Cutting.SegmentSaturation

/-!
# Section 13.5, Stage 2: the original full-component budget for UP

Source: arXiv:2408.07818v3, printed page 167, equation (13.17). The general
C/O theorem `toyUpTrace_count_le_full_components` charges each four output
to a full component of the original whole molecule that is entirely present
at the start of the trace. Here these actual component identities inject
into the upper-layer components counted by Reduction 2.

Fullness of an upper component continues to mean degree four in the whole
UD state. An original whole component contained in that state retains every
maximal ov-segment incident to its atoms, so its degrees are unchanged. This
is proved directly for general C/O incidence; no all-C hypothesis or
additional numerical budget is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- Retaining an entire original bond component retains every segment
incident to its atoms, and hence their actual whole-state degrees. -/
theorem p1218_degreeIn_eq_univ_of_global_component_subset
    (hpath : M.LinePathWellFormed) {S : Finset M.Atom}
    {c : M.BondComponent Finset.univ}
    (hsub : M.toyBondComponentAtoms Finset.univ c ⊆ S)
    {a : M.Atom} (ha : a ∈ M.toyBondComponentAtoms Finset.univ c) :
    M.degreeIn S a = M.degreeIn Finset.univ a := by
  classical
  have forms : ∀ p : M.Port, M.portAtom p = a →
      M.portForm S p = M.portForm Finset.univ p := by
    intro p hp
    have intact : M.SegmentIntact S (M.portEdge p) := by
      intro b hb
      apply hsub
      have same := M.sat_segmentAtoms_sameBondComponent hpath.bondOrientation
        hpath.nonemptyEndArity hpath.emptyEndArity (Finset.subset_univ _) hb
        (M.portAtom_mem_segmentAtoms p)
      have equal := (M.bondComponentMk_eq_iff Finset.univ _ _).mpr same
      have hpClass : M.atomBondComponent Finset.univ
          ⟨M.portAtom p, Finset.mem_univ _⟩ = c :=
        (M.toy_mem_bondComponentAtoms Finset.univ c _).mp (hp.symm ▸ ha)
      exact (M.toy_mem_bondComponentAtoms Finset.univ c _).mpr (equal.trans hpClass)
    rw [M.portForm_of_intact intact, M.portForm_univ]
  have ports : M.nonFixedPortsIn S a = M.nonFixedPortsIn Finset.univ a := by
    ext p
    rw [M.mem_nonFixedPortsIn, M.mem_nonFixedPortsIn]
    by_cases hp : M.portAtom p = a
    · rw [forms p hp]
    · simp only [hp, false_and]
  exact congrArg Finset.card ports

/-- Original full components entirely contained in a layer inject into
the layer's own components, with fullness evaluated in the encompassing
state `S`. The layer need not be a forest. -/
theorem p1218_global_full_components_in_layer_count_le
    (hpath : M.LinePathWellFormed) {S A : Finset M.Atom} (hAS : A ⊆ S) :
    (Finset.univ.filter (fun c : M.BondComponent Finset.univ =>
      (∀ a ∈ M.toyBondComponentAtoms Finset.univ c, M.degreeIn Finset.univ a = 4) ∧
        M.toyBondComponentAtoms Finset.univ c ⊆ A)).card ≤
      Nat.card {c : M.BondComponent A //
        ∀ a ∈ M.componentOfClass A c, M.degreeIn S a = 4} := by
  classical
  let source := {c : M.BondComponent Finset.univ //
    (∀ a ∈ M.toyBondComponentAtoms Finset.univ c, M.degreeIn Finset.univ a = 4) ∧
      M.toyBondComponentAtoms Finset.univ c ⊆ A}
  let target := {c : M.BondComponent A //
    ∀ a ∈ M.componentOfClass A c, M.degreeIn S a = 4}
  let representative (c : source) : M.AtomIn Finset.univ := Quotient.out c.1
  have rep_eq (c : source) :
      M.atomBondComponent Finset.univ (representative c) = c.1 := Quotient.out_eq c.1
  have rep_mem (c : source) : (representative c).1 ∈ A :=
    c.2.2 ((M.toy_mem_bondComponentAtoms Finset.univ c.1 (representative c)).mpr (rep_eq c))
  let inLayer (c : source) : M.AtomIn A := ⟨(representative c).1, rep_mem c⟩
  let layerClass (c : source) : M.BondComponent A := M.atomBondComponent A (inLayer c)
  have full (c : source) :
      ∀ a ∈ M.componentOfClass A (layerClass c), M.degreeIn S a = 4 := by
    intro a ha
    obtain ⟨haA, haClass⟩ := (M.mem_componentOfClass A (layerClass c) a).mp ha
    have same : M.SameBondComponentWithin A ⟨a, haA⟩ (inLayer c) :=
      (M.bondComponentMk_eq_iff A _ _).mp haClass
    have globalSame := M.r106_sameBondComponentWithin_mono (Finset.subset_univ A) same
    have globalEq := (M.bondComponentMk_eq_iff Finset.univ _ _).mpr globalSame
    have haGlobal : a ∈ M.toyBondComponentAtoms Finset.univ c.1 :=
      (M.toy_mem_bondComponentAtoms Finset.univ c.1 _).mpr (globalEq.trans (rep_eq c))
    exact (p1218_degreeIn_eq_univ_of_global_component_subset hpath
      (c.2.2.trans hAS) haGlobal).trans (c.2.1 a haGlobal)
  let f : source → target := fun c => ⟨layerClass c, full c⟩
  have injective : Function.Injective f := by
    intro c d equal
    have layerEq : layerClass c = layerClass d := congrArg Subtype.val equal
    have same : M.SameBondComponentWithin A (inLayer c) (inLayer d) :=
      (M.bondComponentMk_eq_iff A _ _).mp layerEq
    have globalSame := M.r106_sameBondComponentWithin_mono (Finset.subset_univ A) same
    have globalEq := (M.bondComponentMk_eq_iff Finset.univ _ _).mpr globalSame
    exact Subtype.ext ((rep_eq c).symm.trans (globalEq.trans (rep_eq d)))
  have bound : Nat.card source ≤ Nat.card target := Nat.card_le_card_of_injective f injective
  simpa only [source, target, Nat.card_eq_fintype_card, Fintype.card_subtype] using bound

/-- The exact global-component budget on the right of the existing UP
trace theorem is bounded by the original Reduction 2 upper-layer counter. -/
theorem proposition1218_global_full_upper_components_le
    (hpath : M.LinePathWellFormed) (U : M.proposition1217UD) :
    (Finset.univ.filter (fun c : M.BondComponent Finset.univ =>
      (∀ a ∈ M.toyBondComponentAtoms Finset.univ c, M.degreeIn Finset.univ a = 4) ∧
        M.toyBondComponentAtoms Finset.univ c ⊆ U.upper)).card ≤
      M.proposition1217FullComponentNumber U :=
  p1218_global_full_components_in_layer_count_le hpath (proposition1217_upper_subset_state U)

/-- A genuine general C/O UP trace starting inside the upper layer uses
at most the original full-component budget, without a separate count input. -/
theorem proposition1218_upTrace_count_le_fullComponentNumber
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD} {st fin : UpState M} {count : ℕ}
    (trace : M.UpTrace st fin count) (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) (hremaining : st.remaining ⊆ U.upper) :
    count ≤ M.proposition1217FullComponentNumber U := by
  classical
  have traceBound := M.toyUpTrace_count_le_full_components hpath hacyclic hreg htop
    hbottom trace hinv hmono
  apply traceBound.trans
  apply le_trans (Finset.card_le_card ?_)
    (proposition1218_global_full_upper_components_le hpath U)
  intro c hc
  obtain ⟨_, hfull, hsub⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfull, hsub.trans hremaining⟩

end Boltzmann.Molecule.RawIncidence
