module

public import Boltzmann.Estimates.Section15QuantitativeTreeTopBase
public import Boltzmann.Estimates.Section15QuantitativeTreeInterface
public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalQualification
public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalLayers

/-!
# Section 15 trees: the E-word core as the base of the class without its
isolated roots

Source: arXiv:2408.07818v3, page 178 ("If a particle line `p ∈ r(Mℓ) = [s]` is
an empty end in `M` and `p ∉ r(Mℓ−1)`, then we remove it from `M` ... first
cut `Mℓ` as free, then cut it using Proposition 15.1"), Proposition 15.1
(printed page 177), Definition 3.20(4) (printed page 32).

The Chapter 15 word of the DOWN branch acts on `M° = removal M`, and
Proposition 15.1 runs on the actual E-word core of `TopCoreProvenance M`,
which matches the standalone top molecule `N₂(M)` (`IncidenceMatch`: atoms,
ports, edges, kinds, forms, incidences and sides).  This module composes

* the top-layer base correspondence `N₂(M) ↔ Mℓ` (`TopMolecule.topBase`),
* the core match (`ofMatch`: atoms, ports, sides, kinds, edges, forms,
  segment and sight relations are carried by the match), and
* the class removal `M ↦ M°` (`toRemoval`: the removal keeps every atom and
  port with its incidence, form and layer; segments and sight of the top
  layer are read on both molecules through the top-layer locality),

into the base correspondence of the core with the top layer of `M°`
(`coreBase`).  It also records the facts the native-to-legacy bridge reads on
the core: well-formed, C-molecule, no initial link, and the constant layer
shift of the core into the layers of `M°` (`coreBase_layerShift`).

Nonclaims: no word is built, no classification or count is produced, and
nothing about Proposition 15.1 or 6.3 is asserted.  The physical content of
the provenance (the same E certificate) is used only through its fields.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.HardSphere
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeTreeRemoval
open scoped NNReal

noncomputable section
attribute [local instance] Classical.propDecidable

/-! ## Incidence matches -/

namespace IncidenceMatch

/-- A match of C-molecules carries sight. -/
theorem seesAtom_iff {A B : RawIncidence} (μ : IncidenceMatch A B) (hA : A.IsCMolecule)
    (hB : B.IsCMolecule) (p : A.Port) (t : A.Atom) :
    B.SeesAtom (μ.portEquiv p) (μ.atomEquiv t) ↔ A.SeesAtom p t := by
  rw [cMolecule_seesAtom_iff hA, cMolecule_seesAtom_iff hB]
  constructor
  · rintro ⟨r, hr, hrs, hra⟩
    refine ⟨μ.portEquiv.symm r, ?_, ?_, ?_⟩
    · apply μ.edgeEquiv.injective
      rw [← μ.portEdge_map, ← μ.portEdge_map, Equiv.apply_symm_apply]
      exact hr
    · rw [← μ.portSide_map, ← μ.portSide_map, Equiv.apply_symm_apply]
      exact hrs
    · apply μ.atomEquiv.injective
      rw [← μ.portAtom_map, Equiv.apply_symm_apply]
      exact hra
  · rintro ⟨r, hr, hrs, hra⟩
    refine ⟨μ.portEquiv r, ?_, ?_, ?_⟩
    · rw [μ.portEdge_map, μ.portEdge_map, hr]
    · rw [μ.portSide_map, μ.portSide_map]
      exact hrs
    · rw [μ.portAtom_map, hra]

end IncidenceMatch

namespace BaseCorrespondence

variable {N : MoleculeData} {M : RawIncidence} {T : Finset M.Atom}

/-- **A base correspondence passes along an incidence match.** -/
def ofMatch (base : BaseCorrespondence N M T) (core : MoleculeData)
    (μ : IncidenceMatch core.incidence N.incidence) (hcoreC : core.IsCMolecule)
    (hNC : N.IsCMolecule) : BaseCorrespondence core M T where
  atomOf a := base.atomOf (μ.atomEquiv a)
  atomOf_injective _ _ h := μ.atomEquiv.injective (base.atomOf_injective h)
  atomOf_mem _ := base.atomOf_mem _
  atomOf_surjOn x hx := by
    obtain ⟨a, rfl⟩ := base.atomOf_surjOn x hx
    exact ⟨μ.atomEquiv.symm a, by rw [Equiv.apply_symm_apply]⟩
  portOf q := base.portOf (μ.portEquiv q)
  portOf_injective _ _ h := μ.portEquiv.injective (base.portOf_injective h)
  portOf_surjOn p hp := by
    obtain ⟨q, rfl⟩ := base.portOf_surjOn p hp
    exact ⟨μ.portEquiv.symm q, by rw [Equiv.apply_symm_apply]⟩
  portAtom_eq q := by
    rw [← μ.portAtom_map]
    exact base.portAtom_eq _
  portSide_eq q := by
    rw [← μ.portSide_map]
    exact base.portSide_eq _
  atomKind_eq a := (base.atomKind_eq _).trans (μ.atomKind_map a)
  edgeOf e := base.edgeOf (μ.edgeEquiv e)
  portEdge_eq q := by
    rw [← μ.portEdge_map]
    exact base.portEdge_eq _
  form_eq q := by
    rw [← μ.edgeForm_map, ← μ.portEdge_map]
    exact base.form_eq _
  segment_iff q x hx := by
    rw [base.segment_iff (μ.portEquiv q) x hx]
    constructor
    · rintro ⟨r, hr, hrx⟩
      refine ⟨μ.portEquiv.symm r, ?_, ?_⟩
      · apply μ.edgeEquiv.injective
        rw [← μ.portEdge_map, ← μ.portEdge_map, Equiv.apply_symm_apply]
        exact hr
      · rw [← μ.portAtom_map, Equiv.apply_symm_apply]
        exact hrx
    · rintro ⟨r, hr, hrx⟩
      refine ⟨μ.portEquiv r, ?_, ?_⟩
      · rw [μ.portEdge_map, μ.portEdge_map, hr]
      · rw [μ.portAtom_map]
        exact hrx
  sees_iff q x hx := by
    rw [base.sees_iff (μ.portEquiv q) x hx]
    constructor
    · rintro ⟨y, hy, hsees⟩
      refine ⟨μ.atomEquiv.symm y, by rw [Equiv.apply_symm_apply]; exact hy, ?_⟩
      apply (μ.seesAtom_iff hcoreC hNC q _).mp
      rw [Equiv.apply_symm_apply]
      exact hsees
    · rintro ⟨y, hy, hsees⟩
      exact ⟨μ.atomEquiv y, hy, (μ.seesAtom_iff hcoreC hNC q y).mpr hsees⟩

theorem ofMatch_atomOf (base : BaseCorrespondence N M T) (core : MoleculeData)
    (μ : IncidenceMatch core.incidence N.incidence) (hcoreC : core.IsCMolecule)
    (hNC : N.IsCMolecule) (a : core.incidence.Atom) :
    (base.ofMatch core μ hcoreC hNC).atomOf a = base.atomOf (μ.atomEquiv a) := rfl

theorem ofMatch_edgeOf (base : BaseCorrespondence N M T) (core : MoleculeData)
    (μ : IncidenceMatch core.incidence N.incidence) (hcoreC : core.IsCMolecule)
    (hNC : N.IsCMolecule) (e : core.incidence.Edge) :
    (base.ofMatch core μ hcoreC hNC).edgeOf e = base.edgeOf (μ.edgeEquiv e) := rfl

end BaseCorrespondence

namespace TopMolecule

variable (data : MoleculeData) (hdata : data.WellFormed)

/-- Every edge of `N₂` carries a port. -/
theorem exists_port_of_edge (e : (topMolecule data hdata).incidence.Edge) :
    ∃ q, (topMolecule data hdata).incidence.portEdge q = e := by
  have hpath := (topMolecule_wellFormed data hdata).linePathWellFormed
  cases hform : (topMolecule data hdata).incidence.edgeForm e with
  | bond =>
      have hcard := hpath.bondOrientation.bondsHaveTwoPorts e hform
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by rw [hcard]; norm_num)
      exact ⟨q, ((topMolecule data hdata).incidence.mem_portsOfEdge e q).mp hq⟩
  | nonemptyEnd status =>
      have hcard := hpath.nonemptyEndArity e status hform
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by rw [hcard]; norm_num)
      exact ⟨q, ((topMolecule data hdata).incidence.mem_portsOfEdge e q).mp hq⟩
  | emptyEnd =>
      have hmem : e ∈ (topMolecule data hdata).incidence.emptyEndEdges :=
        (mem_emptyEndEdges _ _).mpr hform
      rw [topMolecule_emptyEndEdges] at hmem
      exact absurd hmem (Finset.notMem_empty _)

end TopMolecule

/-! ## Passing to the class without its isolated roots -/

namespace BaseCorrespondence

variable {N : MoleculeData} (source : InitialGainMolecule)

/-- The atoms of the top layer of `M°` are those of the top layer of `M`. -/
theorem mem_removal_top_iff (a : (removal source).molecule.data.incidence.Atom) :
    a ∈ TopMolecule.topAtoms (removal source).molecule.data ↔
      removalAtomOf source a ∈ TopMolecule.topAtoms source.molecule.data :=
  removal_mem_atomsAt_iff source a _

/-- The ports of `M°` on the edge of a port are those of `M` on the decoded
edge. -/
theorem exists_removalPort_iff (p : (removal source).molecule.data.incidence.Port)
    (P : source.molecule.data.incidence.Atom → Side → Prop) :
    (∃ r : (removal source).molecule.data.incidence.Port,
        (removal source).molecule.data.incidence.portEdge r =
            (removal source).molecule.data.incidence.portEdge p ∧
          P (removalAtomOf source ((removal source).molecule.data.incidence.portAtom r))
            ((removal source).molecule.data.incidence.portSide r)) ↔
      ∃ r : source.molecule.data.incidence.Port,
        source.molecule.data.incidence.portEdge r =
            source.molecule.data.incidence.portEdge (removalPortOf source p) ∧
          P (source.molecule.data.incidence.portAtom r) (source.molecule.data.incidence.portSide r) := by
  constructor
  · rintro ⟨r, hr, hP⟩
    refine ⟨removalPortOf source r, ?_, ?_⟩
    · rw [← removalEdgeOf_portEdge, ← removalEdgeOf_portEdge, hr]
    · rw [← removalAtomOf_portAtom, ← removal_portSide]
      exact hP
  · rintro ⟨r, hr, hP⟩
    refine ⟨removalPortFor source r, ?_, ?_⟩
    · apply removalEdgeOf_injective source
      rw [removalEdgeOf_portEdge, removalEdgeOf_portEdge, removalPortOf_removalPortFor]
      exact hr
    · rw [removalAtomOf_portAtom, removal_portSide, removalPortOf_removalPortFor]
      exact hP

/-- **A base correspondence of the top layer of `M` passes to `M°`.** -/
def toRemoval
    (base : BaseCorrespondence N source.molecule.data.incidence
      (TopMolecule.topAtoms source.molecule.data))
    (hedges : ∀ e : N.incidence.Edge, ¬ IsIsolatedTopRootLine source
      (source.molecule.data.incidence.lineOfEdge (base.edgeOf e)))
    (hC : source.molecule.data.incidence.IsCAtomSet (TopMolecule.topAtoms source.molecule.data)) :
    BaseCorrespondence N (removal source).molecule.data.incidence
      (TopMolecule.topAtoms (removal source).molecule.data) where
  atomOf a := removalAtomFor source (base.atomOf a)
  atomOf_injective a b h := base.atomOf_injective (by
    have h' := congrArg (removalAtomOf source) h
    rwa [removalAtomOf_removalAtomFor, removalAtomOf_removalAtomFor] at h')
  atomOf_mem a := by
    rw [mem_removal_top_iff, removalAtomOf_removalAtomFor]
    exact base.atomOf_mem a
  atomOf_surjOn x hx := by
    rw [mem_removal_top_iff] at hx
    obtain ⟨a, ha⟩ := base.atomOf_surjOn _ hx
    exact ⟨a, by rw [ha, removalAtomFor_removalAtomOf]⟩
  portOf q := removalPortFor source (base.portOf q)
  portOf_injective a b h := base.portOf_injective (by
    have h' := congrArg (removalPortOf source) h
    rwa [removalPortOf_removalPortFor, removalPortOf_removalPortFor] at h')
  portOf_surjOn p hp := by
    have hp' : source.molecule.data.incidence.portAtom (removalPortOf source p) ∈
        TopMolecule.topAtoms source.molecule.data := by
      rw [← removalAtomOf_portAtom, ← mem_removal_top_iff]
      exact hp
    obtain ⟨q, hq⟩ := base.portOf_surjOn _ hp'
    exact ⟨q, by rw [hq, removalPortFor_removalPortOf]⟩
  portAtom_eq q := by
    apply removalAtomOf_injective source
    rw [removalAtomOf_removalAtomFor, removalAtomOf_portAtom, removalPortOf_removalPortFor]
    exact base.portAtom_eq q
  portSide_eq q := by
    rw [removal_portSide, removalPortOf_removalPortFor]
    exact base.portSide_eq q
  atomKind_eq a := by
    rw [removal_atomKind, removalAtomOf_removalAtomFor]
    exact base.atomKind_eq a
  edgeOf e := removalEdgeFor source (base.edgeOf e) (hedges e)
  portEdge_eq q := by
    apply removalEdgeOf_injective source
    rw [removalEdgeOf_removalEdgeFor, removalEdgeOf_portEdge, removalPortOf_removalPortFor]
    exact base.portEdge_eq q
  form_eq q := by
    have hwf := (removal source).molecule.wellFormed
    have hCo : (removal source).molecule.data.incidence.IsCAtomSet
        (TopMolecule.topAtoms (removal source).molecule.data) := fun a ha => by
      rw [removal_atomKind]
      exact hC _ ((mem_removal_top_iff source a).mp ha)
    have hp : (removal source).molecule.data.incidence.portAtom
        (removalPortFor source (base.portOf q)) ∈ TopMolecule.topAtoms (removal source).molecule.data := by
      rw [mem_removal_top_iff, removalAtomOf_portAtom, removalPortOf_removalPortFor,
        ← base.portAtom_eq]
      exact base.atomOf_mem _
    rw [base.form_eq q,
      TopMolecule.piecePortForm_univ_topAtoms (removal source).molecule.data hwf hCo hp,
      TopMolecule.piecePortForm_univ_topAtoms source.molecule.data source.molecule.wellFormed hC
        (by rw [← base.portAtom_eq]; exact base.atomOf_mem _)]
    have hform : (removal source).molecule.data.incidence.edgeForm
        ((removal source).molecule.data.incidence.portEdge (removalPortFor source (base.portOf q))) =
          source.molecule.data.incidence.edgeForm (source.molecule.data.incidence.portEdge
            (base.portOf q)) := by
      rw [removal_edgeForm, removalEdgeOf_portEdge, removalPortOf_removalPortFor]
    have hcross : (removal source).molecule.data.incidence.ToyCutCrosses
          (TopMolecule.topAtoms (removal source).molecule.data)
          ((removal source).molecule.data.incidence.portEdge (removalPortFor source (base.portOf q))) ↔
        source.molecule.data.incidence.ToyCutCrosses (TopMolecule.topAtoms source.molecule.data)
          (source.molecule.data.incidence.portEdge (base.portOf q)) := by
      have hin := exists_removalPort_iff source (removalPortFor source (base.portOf q))
        (fun a _ => a ∈ TopMolecule.topAtoms source.molecule.data)
      have hout := exists_removalPort_iff source (removalPortFor source (base.portOf q))
        (fun a _ => a ∉ TopMolecule.topAtoms source.molecule.data)
      rw [removalPortOf_removalPortFor] at hin hout
      unfold RawIncidence.ToyCutCrosses
      have hin' : (∃ r : (removal source).molecule.data.incidence.Port,
            (removal source).molecule.data.incidence.portEdge r =
                (removal source).molecule.data.incidence.portEdge (removalPortFor source (base.portOf q)) ∧
              (removal source).molecule.data.incidence.portAtom r ∈
                TopMolecule.topAtoms (removal source).molecule.data) ↔
          ∃ r : source.molecule.data.incidence.Port,
            source.molecule.data.incidence.portEdge r =
                source.molecule.data.incidence.portEdge (base.portOf q) ∧
              source.molecule.data.incidence.portAtom r ∈ TopMolecule.topAtoms source.molecule.data := by
        constructor
        · rintro ⟨r, hr, hrT⟩
          exact hin.mp ⟨r, hr, (mem_removal_top_iff source _).mp hrT⟩
        · intro h
          obtain ⟨r, hr, hrT⟩ := hin.mpr h
          exact ⟨r, hr, (mem_removal_top_iff source _).mpr hrT⟩
      have hout' : (∃ r : (removal source).molecule.data.incidence.Port,
            (removal source).molecule.data.incidence.portEdge r =
                (removal source).molecule.data.incidence.portEdge (removalPortFor source (base.portOf q)) ∧
              (removal source).molecule.data.incidence.portAtom r ∉
                TopMolecule.topAtoms (removal source).molecule.data) ↔
          ∃ r : source.molecule.data.incidence.Port,
            source.molecule.data.incidence.portEdge r =
                source.molecule.data.incidence.portEdge (base.portOf q) ∧
              source.molecule.data.incidence.portAtom r ∉ TopMolecule.topAtoms source.molecule.data := by
        constructor
        · rintro ⟨r, hr, hrT⟩
          exact hout.mp ⟨r, hr, fun h => hrT ((mem_removal_top_iff source _).mpr h)⟩
        · intro h
          obtain ⟨r, hr, hrT⟩ := hout.mpr h
          exact ⟨r, hr, fun h => hrT ((mem_removal_top_iff source _).mp h)⟩
      rw [hin', hout']
    by_cases hc : source.molecule.data.incidence.ToyCutCrosses
        (TopMolecule.topAtoms source.molecule.data) (source.molecule.data.incidence.portEdge (base.portOf q))
    · rw [ite_eq_left hc, ite_eq_left (hcross.mpr hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcross.mp h)), hform]
  segment_iff q x hx := by
    have hwf := (removal source).molecule.wellFormed
    have hCo : (removal source).molecule.data.incidence.IsCAtomSet
        (TopMolecule.topAtoms (removal source).molecule.data) := fun a ha => by
      rw [removal_atomKind]
      exact hC _ ((mem_removal_top_iff source a).mp ha)
    have hpM : source.molecule.data.incidence.portAtom (base.portOf q) ∈
        TopMolecule.topAtoms source.molecule.data := by
      rw [← base.portAtom_eq]
      exact base.atomOf_mem _
    have hp : (removal source).molecule.data.incidence.portAtom
        (removalPortFor source (base.portOf q)) ∈ TopMolecule.topAtoms (removal source).molecule.data := by
      rw [mem_removal_top_iff, removalAtomOf_portAtom, removalPortOf_removalPortFor]
      exact hpM
    have hxM : removalAtomOf source x ∈ TopMolecule.topAtoms source.molecule.data :=
      (mem_removal_top_iff source x).mp hx
    rw [TopMolecule.mem_segmentAtoms_top_iff (removal source).molecule.data.layers
      hwf.linePathWellFormed hwf.layerWellFormed hCo hp hx]
    have hstep := exists_removalPort_iff source (removalPortFor source (base.portOf q))
      (fun a _ => a = removalAtomOf source x)
    rw [removalPortOf_removalPortFor] at hstep
    have hsegM := TopMolecule.mem_segmentAtoms_top_iff source.molecule.data.layers
      source.molecule.wellFormed.linePathWellFormed source.molecule.wellFormed.layerWellFormed hC
      hpM hxM
    have hbase := base.segment_iff q _ hxM
    constructor
    · rintro ⟨r, hr, hrx⟩
      have h1 : ∃ r : (removal source).molecule.data.incidence.Port,
          (removal source).molecule.data.incidence.portEdge r =
              (removal source).molecule.data.incidence.portEdge (removalPortFor source (base.portOf q)) ∧
            removalAtomOf source ((removal source).molecule.data.incidence.portAtom r) =
              removalAtomOf source x := ⟨r, hr, by rw [hrx]⟩
      obtain ⟨r', hr', hr'x⟩ := hbase.mp (hsegM.mpr (hstep.mp h1))
      exact ⟨r', hr', by rw [hr'x, removalAtomFor_removalAtomOf]⟩
    · rintro ⟨r, hr, hrx⟩
      have h1 : base.atomOf (N.incidence.portAtom r) = removalAtomOf source x := by
        rw [← hrx, removalAtomOf_removalAtomFor]
      obtain ⟨r', hr', hr'x⟩ := hstep.mpr (hsegM.mp (hbase.mpr ⟨r, hr, h1⟩))
      exact ⟨r', hr', removalAtomOf_injective source hr'x⟩
  sees_iff q x hx := by
    have hwf := (removal source).molecule.wellFormed
    have hCo : (removal source).molecule.data.incidence.IsCAtomSet
        (TopMolecule.topAtoms (removal source).molecule.data) := fun a ha => by
      rw [removal_atomKind]
      exact hC _ ((mem_removal_top_iff source a).mp ha)
    have hpM : source.molecule.data.incidence.portAtom (base.portOf q) ∈
        TopMolecule.topAtoms source.molecule.data := by
      rw [← base.portAtom_eq]
      exact base.atomOf_mem _
    have hp : (removal source).molecule.data.incidence.portAtom
        (removalPortFor source (base.portOf q)) ∈ TopMolecule.topAtoms (removal source).molecule.data := by
      rw [mem_removal_top_iff, removalAtomOf_portAtom, removalPortOf_removalPortFor]
      exact hpM
    have hxM : removalAtomOf source x ∈ TopMolecule.topAtoms source.molecule.data :=
      (mem_removal_top_iff source x).mp hx
    rw [TopMolecule.seesAtom_top_iff (removal source).molecule.data.layers
      hwf.linePathWellFormed hwf.layerWellFormed hCo hp hx]
    have hside : (removal source).molecule.data.incidence.portSide
        (removalPortFor source (base.portOf q)) =
          source.molecule.data.incidence.portSide (base.portOf q) := by
      rw [removal_portSide, removalPortOf_removalPortFor]
    have hstep := exists_removalPort_iff source (removalPortFor source (base.portOf q))
      (fun a s => s ≠ source.molecule.data.incidence.portSide (base.portOf q) ∧
        a = removalAtomOf source x)
    rw [removalPortOf_removalPortFor] at hstep
    have hseesM := TopMolecule.seesAtom_top_iff source.molecule.data.layers
      source.molecule.wellFormed.linePathWellFormed source.molecule.wellFormed.layerWellFormed hC
      hpM hxM
    have hbase := base.sees_iff q _ hxM
    constructor
    · rintro ⟨r, hr, hrs, hrx⟩
      have h1 : ∃ r : (removal source).molecule.data.incidence.Port,
          (removal source).molecule.data.incidence.portEdge r =
              (removal source).molecule.data.incidence.portEdge (removalPortFor source (base.portOf q)) ∧
            ((removal source).molecule.data.incidence.portSide r ≠
                source.molecule.data.incidence.portSide (base.portOf q) ∧
              removalAtomOf source ((removal source).molecule.data.incidence.portAtom r) =
                removalAtomOf source x) := ⟨r, hr, by rw [← hside]; exact hrs, by rw [hrx]⟩
      obtain ⟨r', hr', hr's, hr'x⟩ := hstep.mp h1
      obtain ⟨y, hy, hsees⟩ := hbase.mp (hseesM.mpr ⟨r', hr', hr's, hr'x⟩)
      exact ⟨y, by rw [hy, removalAtomFor_removalAtomOf], hsees⟩
    · rintro ⟨y, hy, hsees⟩
      have h1 : base.atomOf y = removalAtomOf source x := by
        rw [← hy, removalAtomOf_removalAtomFor]
      obtain ⟨r', hr', hr's, hr'x⟩ := hseesM.mp (hbase.mpr ⟨y, h1, hsees⟩)
      obtain ⟨r, hr, hrs, hrx⟩ := hstep.mpr ⟨r', hr', hr's, hr'x⟩
      exact ⟨r, hr, by rw [hside]; exact hrs, removalAtomOf_injective source hrx⟩

theorem toRemoval_atomOf
    (base : BaseCorrespondence N source.molecule.data.incidence
      (TopMolecule.topAtoms source.molecule.data))
    (hedges : ∀ e : N.incidence.Edge, ¬ IsIsolatedTopRootLine source
      (source.molecule.data.incidence.lineOfEdge (base.edgeOf e)))
    (hC : source.molecule.data.incidence.IsCAtomSet (TopMolecule.topAtoms source.molecule.data))
    (a : N.incidence.Atom) :
    (toRemoval source base hedges hC).atomOf a = removalAtomFor source (base.atomOf a) := rfl

end BaseCorrespondence

/-! ## The core of the provenance -/

namespace TopCoreProvenance

variable {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}
  (prov : TopCoreProvenance source d epsilon)

/-- The including-event word data of the provenance. -/
abbrev wordData : MoleculeData :=
  prov.regular.strictPastCollisionWordMoleculeData prov.ell prov.ellPositive prov.tau prov.queryBound

/-- **The E-word core** of the provenance. -/
abbrev core : MoleculeData :=
  componentRestrictionData prov.wordData
    (prov.regular.strictPastCollisionWordMoleculeData_wellFormed prov.ell prov.ellPositive prov.tau
      prov.queryBound) {prov.component}

theorem core_wellFormed : prov.core.WellFormed :=
  ComponentRestrictionConstruction.canonicalRestrictionWellFormed _ _

/-- The core is a C-molecule when the top layer is. -/
theorem core_isCMolecule
    (hC : source.molecule.data.incidence.IsCAtomSet (TopMolecule.topAtoms source.molecule.data)) :
    prov.core.IsCMolecule :=
  prov.coreMatch.isCMolecule
    (TopMolecule.topMolecule_isCMolecule source.molecule.data source.molecule.wellFormed hC)

/-- The core carries no initial link: the original event word has none, and
the complete-component restriction cannot invent one. -/
theorem core_noLinks : IsEmpty prov.core.incidence.Link :=
  ⟨fun link => (Identity.equivFin
    ((ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
      (prov.regular.strictPastCollisionWordMoleculeData_wellFormed prov.ell prov.ellPositive
        prov.tau prov.queryBound) {prov.component}).linkEquiv.symm link).1).elim0⟩

/-- Every edge of the core is read on a line outside the isolated roots. -/
theorem core_edges_not_isolated (hfull : source.molecule.data.IsFull)
    (hC : source.molecule.data.incidence.IsCAtomSet (TopMolecule.topAtoms source.molecule.data))
    (e : prov.core.incidence.Edge) :
    ¬ IsIsolatedTopRootLine source (source.molecule.data.incidence.lineOfEdge
      (((TopMolecule.topBase source.molecule.data source.molecule.wellFormed hfull hC).ofMatch
        prov.core prov.coreMatch (prov.core_isCMolecule hC)
        (TopMolecule.topMolecule_isCMolecule source.molecule.data source.molecule.wellFormed
          hC)).edgeOf e)) := by
  rw [BaseCorrespondence.ofMatch_edgeOf]
  obtain ⟨q, hq⟩ := TopMolecule.exists_port_of_edge source.molecule.data source.molecule.wellFormed
    (prov.coreMatch.edgeEquiv e)
  change ¬ IsIsolatedTopRootLine source (source.molecule.data.incidence.lineOfEdge
    (TopMolecule.edgeOriginal source.molecule.data source.molecule.wellFormed
      (prov.coreMatch.edgeEquiv e)))
  rw [← hq, (TopMolecule.port_incidence source.molecule.data source.molecule.wellFormed q).2.2]
  exact not_isolated_of_edgeAtAtomOnSide source
    ((source.molecule.data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨_, rfl, rfl, rfl⟩)

/-- **The base correspondence of the E-word core with the top layer of
`M° = removal M`.** -/
def coreBase (hfull : source.molecule.data.IsFull)
    (hC : source.molecule.data.incidence.IsCAtomSet (TopMolecule.topAtoms source.molecule.data)) :
    BaseCorrespondence prov.core (removal source).molecule.data.incidence
      (TopMolecule.topAtoms (removal source).molecule.data) :=
  BaseCorrespondence.toRemoval source
    ((TopMolecule.topBase source.molecule.data source.molecule.wellFormed hfull hC).ofMatch
      prov.core prov.coreMatch (prov.core_isCMolecule hC)
      (TopMolecule.topMolecule_isCMolecule source.molecule.data source.molecule.wellFormed hC))
    (prov.core_edges_not_isolated hfull hC) hC

theorem coreBase_atomOf (hfull : source.molecule.data.IsFull)
    (hC : source.molecule.data.incidence.IsCAtomSet (TopMolecule.topAtoms source.molecule.data))
    (a : prov.core.incidence.Atom) :
    (prov.coreBase hfull hC).atomOf a =
      removalAtomFor source (TopMolecule.atomEquiv source.molecule.data source.molecule.wellFormed
        (prov.coreMatch.atomEquiv a)).1 := rfl

/-- **The core layers shift into the layers of `M°` by one constant.** -/
theorem coreBase_layerShift (hfull : source.molecule.data.IsFull)
    (hC : source.molecule.data.incidence.IsCAtomSet (TopMolecule.topAtoms source.molecule.data)) :
    ∃ c : ℕ, ∀ a, ((removal source).molecule.data.layers.atomLayer
      ((prov.coreBase hfull hC).atomOf a)).1 = (prov.core.layers.atomLayer a).1 + c := by
  refine ⟨prov.layerShift, fun a => ?_⟩
  rw [coreBase_atomOf, removal_atomLayer_val, removalAtomOf_removalAtomFor, ← prov.atomLayer_shift a]
  rfl

end TopCoreProvenance

end
end Boltzmann.Estimates.Section15QuantitativeTree
