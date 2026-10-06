module

public import Boltzmann.Molecule.DisjointUnion
public import Boltzmann.Molecule.Definition320
public import Boltzmann.Molecule.EmptyLineMolecule
public import Boltzmann.Combinatorics.FiniteMultigraphIso

/-!
# Adjoining the atom-free summand

Deciding whether a Definition-3.20 representative can carry an atom-free line
occurring in no layer needs the coproduct with `emptyLineData` to be compared,
clause by clause, with the original molecule.  `DisjointUnion` carries the
well-formedness certificates across but proves nothing about layers, layer
components or layer clusters, so those comparisons have to be built.

This module transports the atom, line, component, connection and initial-link
data needed by Definition 3.20.  Clauses (1b) and (1d) survive the coproduct
without any cluster hypothesis.  Clauses (1a) and (1c) survive only after
explicitly supplying `AtomFreeSummandPreservesClusterData` below; the
bottom-initial-link half of (1c) is transported constructively.

The module also gives the extra non-root line a canonical fresh label while
preserving every source label and the literal root-label set.

The cluster bridge is factored into downstream modules to avoid an import
cycle.  `DisjointUnionAtomFreeSummandCSkeleton` transports ordered maximal
ov-segments and literal C-skeleton bonds, while
`DisjointUnionAtomFreeSummandLayerClusters` transports the layer multigraphs,
cluster quotients, and their three numerical invariants.
`DisjointUnionAtomFreeSummandAuxiliaryClusters` transports the auxiliary
cluster graph and constructs the complete interface witness.  This
foundational module states that interface below and assembles representative
transport from an explicit witness and the strict multi-layer condition.

The edge carrier is genuinely different -- the summand contributes one edge --
so segment statements are phrased for edges named by the molecule rather than
as an equivalence of carriers.
-/

@[expose] public section

namespace Boltzmann.Molecule

namespace MoleculeData

open RawIncidence
open Boltzmann.Combinatorics

variable (M : MoleculeData)

/-- The coproduct with the atom-free summand, over the molecule's own layer
interval. -/
abbrev withAtomFreeLine : MoleculeData :=
  disjointUnionData M (emptyLineData M.layers.bounds) rfl

@[simp] theorem withAtomFreeLine_bounds :
    M.withAtomFreeLine.layers.bounds = M.layers.bounds := rfl

/-- **The atoms of a layer are unchanged.**

An atom of the coproduct named by the molecule lies in a layer exactly when it
does in the molecule.  The atom of the coproduct is passed separately with its
naming equation, because the coproduct's atom carrier and the codomain of the
naming embedding are equal only up to unfolding the carrier counts. -/
theorem mem_atomsAt_withAtomFreeLine (layer : AtomLayer M.layers.bounds)
    (atom : M.incidence.Atom)
    (unionAtom : M.withAtomFreeLine.incidence.Atom)
    (naming : unionAtom = inlAtom M.incidence (emptyLineData M.layers.bounds).incidence atom) :
    unionAtom ∈ M.withAtomFreeLine.layers.atomsAt layer ↔
      atom ∈ M.layers.atomsAt layer := by
  rw [LayerData.mem_atomsAt, LayerData.mem_atomsAt, naming]
  exact iff_of_eq (congrArg (fun l => l = layer)
    (disjointUnionLayers_atomLayer_inl M (emptyLineData M.layers.bounds) rfl
      atom))

/-- The summand contributes no atom to any layer of the coproduct, because it
has no atoms at all. -/
theorem atomFreeSummand_atom_isEmpty :
    IsEmpty (emptyLineData M.layers.bounds).incidence.Atom :=
  ⟨fun atom => (Identity.equivFin atom).elim0⟩

/-! ## The atom carrier is unchanged -/

instance atomFreeSummandAtomIsEmpty :
    IsEmpty (emptyLineData M.layers.bounds).incidence.Atom :=
  atomFreeSummand_atom_isEmpty M

/-- **The coproduct has the molecule's atoms**, since the summand has none. -/
noncomputable def atomEquiv :
    M.incidence.Atom ≃ M.withAtomFreeLine.incidence.Atom :=
  (Equiv.sumEmpty M.incidence.Atom
      (emptyLineData M.layers.bounds).incidence.Atom).symm.trans
    (disjointUnionAtomEquiv M.incidence
      (emptyLineData M.layers.bounds).incidence)

@[simp] theorem atomEquiv_apply (atom : M.incidence.Atom) :
    atomEquiv M atom =
      inlAtom M.incidence (emptyLineData M.layers.bounds).incidence atom :=
  rfl

/-- **The atoms of one layer are unchanged**, as a literal equivalence of the
carriers the bond components are a quotient of. -/
noncomputable def atomInLayerEquiv (layer : AtomLayer M.layers.bounds) :
    AtomIn M.incidence (M.layers.atomsAt layer) ≃
      AtomIn M.withAtomFreeLine.incidence
        (M.withAtomFreeLine.layers.atomsAt layer) :=
  (Equiv.subtypeEquiv (atomEquiv M) fun atom =>
    (mem_atomsAt_withAtomFreeLine M layer atom (atomEquiv M atom) rfl).symm)

/-! ## Bond connectivity is unchanged -/

/-- **Parent bonds are unchanged by the atom-free summand.**

Forward, a parent bond of the coproduct decomposes into one summand, and the
summand with no atoms cannot be that one.  Backward, the left injection
preserves oriented parent bonds. -/
theorem parent_atomEquiv_iff (parent child : M.incidence.Atom) :
    M.withAtomFreeLine.incidence.Parent (atomEquiv M parent)
        (atomEquiv M child) ↔
      M.incidence.Parent parent child := by
  constructor
  · intro hparent
    rcases parent_disjointUnion_cases M.incidence
      (emptyLineData M.layers.bounds).incidence hparent with
      ⟨leftParent, leftChild, hparentName, hchildName, hleft⟩ |
      ⟨rightParent, _, _, _, _⟩
    · have hparentEq : parent = leftParent :=
        (inlAtom M.incidence
          (emptyLineData M.layers.bounds).incidence).injective hparentName
      have hchildEq : child = leftChild :=
        (inlAtom M.incidence
          (emptyLineData M.layers.bounds).incidence).injective hchildName
      rw [hparentEq, hchildEq]
      exact hleft
    · exact ((atomFreeSummandAtomIsEmpty M).false rightParent).elim
  · rintro ⟨edge, hvia⟩
    exact ⟨inlEdge M.incidence (emptyLineData M.layers.bounds).incidence edge,
      disjointUnion_parentVia_inl M.incidence
        (emptyLineData M.layers.bounds).incidence hvia⟩

/-- **Bond adjacency is unchanged by the atom-free summand.** -/
theorem bondAdjacent_atomEquiv_iff (first second : M.incidence.Atom) :
    M.withAtomFreeLine.incidence.BondAdjacent (atomEquiv M first)
        (atomEquiv M second) ↔
      M.incidence.BondAdjacent first second := by
  constructor
  · rintro (hforward | hbackward)
    · exact Or.inl ((parent_atomEquiv_iff M first second).mp hforward)
    · exact Or.inr ((parent_atomEquiv_iff M second first).mp hbackward)
  · rintro (hforward | hbackward)
    · exact Or.inl ((parent_atomEquiv_iff M first second).mpr hforward)
    · exact Or.inr ((parent_atomEquiv_iff M second first).mpr hbackward)

/-- **Bond connectivity inside a layer transports to the coproduct.**

Only this direction is proved here; the converse needs the coproduct-side
equivalence closure to be pulled back and is not established. -/
theorem sameBondComponentWithin_withAtomFreeLine
    (layer : AtomLayer M.layers.bounds)
    (first second : AtomIn M.incidence (M.layers.atomsAt layer))
    (hsame : M.incidence.SameBondComponentWithin (M.layers.atomsAt layer)
      first second) :
    M.withAtomFreeLine.incidence.SameBondComponentWithin
      (M.withAtomFreeLine.layers.atomsAt layer)
      (atomInLayerEquiv M layer first) (atomInLayerEquiv M layer second) := by
  induction hsame with
  | rel x y hxy =>
      exact Relation.EqvGen.rel _ _
        ((bondAdjacent_atomEquiv_iff M x.1 y.1).mpr hxy)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ihxy ihyz => exact Relation.EqvGen.trans _ _ _ ihxy ihyz

/-- **Bond connectivity inside a layer pulls back from the coproduct.**

This is a separate induction from the forward transport: it runs on the
coproduct-side equivalence closure and pulls each generating step back through
the atom equivalence. -/
theorem sameBondComponentWithin_of_withAtomFreeLine
    (layer : AtomLayer M.layers.bounds)
    (first second : AtomIn M.withAtomFreeLine.incidence
      (M.withAtomFreeLine.layers.atomsAt layer))
    (hsame : M.withAtomFreeLine.incidence.SameBondComponentWithin
      (M.withAtomFreeLine.layers.atomsAt layer) first second) :
    M.incidence.SameBondComponentWithin (M.layers.atomsAt layer)
      ((atomInLayerEquiv M layer).symm first)
      ((atomInLayerEquiv M layer).symm second) := by
  induction hsame with
  | rel x y hxy =>
      refine Relation.EqvGen.rel _ _ ?_
      refine (bondAdjacent_atomEquiv_iff M
        ((atomInLayerEquiv M layer).symm x).1
        ((atomInLayerEquiv M layer).symm y).1).mp ?_
      have hx : atomEquiv M ((atomInLayerEquiv M layer).symm x).1 = x.1 :=
        congrArg Subtype.val ((atomInLayerEquiv M layer).apply_symm_apply x)
      have hy : atomEquiv M ((atomInLayerEquiv M layer).symm y).1 = y.1 :=
        congrArg Subtype.val ((atomInLayerEquiv M layer).apply_symm_apply y)
      rw [hx, hy]
      exact hxy
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ihxy ihyz => exact Relation.EqvGen.trans _ _ _ ihxy ihyz

/-- **Bond connectivity inside a layer is unchanged by the atom-free
summand.** -/
theorem sameBondComponentWithin_withAtomFreeLine_iff
    (layer : AtomLayer M.layers.bounds)
    (first second : AtomIn M.incidence (M.layers.atomsAt layer)) :
    M.withAtomFreeLine.incidence.SameBondComponentWithin
        (M.withAtomFreeLine.layers.atomsAt layer)
        (atomInLayerEquiv M layer first) (atomInLayerEquiv M layer second) ↔
      M.incidence.SameBondComponentWithin (M.layers.atomsAt layer)
        first second := by
  constructor
  · intro hsame
    have hpull := sameBondComponentWithin_of_withAtomFreeLine M layer _ _ hsame
    rwa [(atomInLayerEquiv M layer).symm_apply_apply,
      (atomInLayerEquiv M layer).symm_apply_apply] at hpull
  · exact sameBondComponentWithin_withAtomFreeLine M layer first second

/-- **The layer components are unchanged by the atom-free summand.** -/
noncomputable def layerComponentEquiv (layer : AtomLayer M.layers.bounds) :
    M.LayerComponent layer ≃ M.withAtomFreeLine.LayerComponent layer :=
  Quotient.congr (atomInLayerEquiv M layer) fun first second =>
    (sameBondComponentWithin_withAtomFreeLine_iff M layer first second).symm

/-! ## The retained collisions of a layer -/

/-- **The collisions are unchanged by the atom-free summand.** -/
noncomputable def cAtomEquiv :
    M.incidence.CAtom ≃ M.withAtomFreeLine.incidence.CAtom :=
  Equiv.subtypeEquiv (atomEquiv M) fun atom =>
    (iff_of_eq (congrArg (fun kind => kind = AtomKind.C)
      (disjointUnion_atomKind_inl M.incidence
        (emptyLineData M.layers.bounds).incidence atom))).symm

@[simp] theorem cAtomEquiv_val (atom : M.incidence.CAtom) :
    (cAtomEquiv M atom).1 = atomEquiv M atom.1 := rfl

/-- **The collisions of one layer are unchanged.**  This is the vertex side of
the layer `C`-skeleton multigraph. -/
noncomputable def layerCAtomEquiv (layer : AtomLayer M.layers.bounds) :
    M.LayerCAtom layer ≃ M.withAtomFreeLine.LayerCAtom layer :=
  Equiv.subtypeEquiv (cAtomEquiv M) fun atom =>
    (iff_of_eq (congrArg (fun target => target = layer)
      (disjointUnionLayers_atomLayer_inl M (emptyLineData M.layers.bounds) rfl
        atom.1))).symm

/-! ## Crossing lines -/

/-- **A line of the molecule crosses a layer of the coproduct exactly when it
crosses that layer of the molecule.** -/
theorem lineCrossesAt_withAtomFreeLine (layer : AtomLayer M.layers.bounds)
    (line : M.incidence.Line) :
    M.withAtomFreeLine.layers.LineCrossesAt
        (inlLine M.incidence (emptyLineData M.layers.bounds).incidence line)
        layer ↔
      M.layers.LineCrossesAt line layer := by
  show (disjointUnionLayers M (emptyLineData M.layers.bounds) rfl).LineCrossesAt
      (inlLine M.incidence (emptyLineData M.layers.bounds).incidence line)
      layer ↔ M.layers.LineCrossesAt line layer
  rw [LayerData.lineCrossesAt_iff_endpointIndex,
    LayerData.lineCrossesAt_iff_endpointIndex,
    disjointUnionLayers_startLayer_inl, disjointUnionLayers_finishLayer_inl]
  exact Iff.rfl

/-! ## Local incidences at a collision come from the molecule -/

/-- **An edge incident to an atom of the molecule is an edge of the
molecule.**

The port witnessing the incidence sits on that edge; if the edge belonged to
the summand the port would too, and then its atom would belong to the summand
as well. -/
theorem edgeAtAtomOnSide_withAtomFreeLine_cases (atom : M.incidence.Atom)
    (side : Side) (edge : M.withAtomFreeLine.incidence.Edge)
    (hedge : M.withAtomFreeLine.incidence.EdgeAtAtomOnSide
      (atomEquiv M atom) side edge) :
    ∃ source : M.incidence.Edge,
      edge = inlEdge M.incidence (emptyLineData M.layers.bounds).incidence
          source ∧
        M.incidence.EdgeAtAtomOnSide atom side source := by
  refine disjointUnion_edge_cases M.incidence
    (emptyLineData M.layers.bounds).incidence
    (fun edge => M.withAtomFreeLine.incidence.EdgeAtAtomOnSide
        (atomEquiv M atom) side edge →
      ∃ source : M.incidence.Edge,
        edge = inlEdge M.incidence
            (emptyLineData M.layers.bounds).incidence source ∧
          M.incidence.EdgeAtAtomOnSide atom side source) ?_ ?_ edge hedge
  · intro source hsource
    refine ⟨source, rfl, ?_⟩
    rcases (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mp hsource with
      ⟨port, hportAtom, hportSide, hportEdge⟩
    obtain ⟨sourcePort, rfl, hsourcePort⟩ :=
      exists_eq_inlPort_of_portEdge_eq_inl M.incidence
        (emptyLineData M.layers.bounds).incidence hportEdge
    have hportAtom' := (disjointUnion_portAtom_inl M.incidence
      (emptyLineData M.layers.bounds).incidence sourcePort).symm.trans hportAtom
    have hportSide' := (disjointUnion_portSide_inl M.incidence
      (emptyLineData M.layers.bounds).incidence sourcePort).symm.trans hportSide
    refine (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mpr
      ⟨sourcePort, ?_, hportSide', hsourcePort⟩
    exact (inlAtom M.incidence
      (emptyLineData M.layers.bounds).incidence).injective hportAtom'
  · intro source hsource
    exfalso
    rcases (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mp hsource with
      ⟨port, hportAtom, _, hportEdge⟩
    obtain ⟨sourcePort, rfl, _⟩ :=
      exists_eq_inrPort_of_portEdge_eq_inr M.incidence
        (emptyLineData M.layers.bounds).incidence hportEdge
    exact ((atomFreeSummandAtomIsEmpty M).false
      ((emptyLineData M.layers.bounds).incidence.portAtom sourcePort)).elim

/-! ## Serial passage through an O-atom comes from the molecule -/

/-- **A serial passage in the coproduct is one in the molecule.**

The O-atom must belong to the molecule, since the summand has none; then both
edges are edges of the molecule by the previous decomposition, and the two
owning lines agree because the line naming is injective. -/
theorem oSerialNext_withAtomFreeLine_cases
    (lower upper : M.withAtomFreeLine.incidence.Edge)
    (hnext : M.withAtomFreeLine.incidence.OSerialNext lower upper) :
    ∃ sourceLower sourceUpper : M.incidence.Edge,
      lower = inlEdge M.incidence
          (emptyLineData M.layers.bounds).incidence sourceLower ∧
        upper = inlEdge M.incidence
            (emptyLineData M.layers.bounds).incidence sourceUpper ∧
          M.incidence.OSerialNext sourceLower sourceUpper := by
  obtain ⟨atom, hkind, hbottom, htop, hline⟩ := hnext
  obtain ⟨sourceAtom, rfl⟩ : ∃ sourceAtom : M.incidence.Atom,
      atom = atomEquiv M sourceAtom := ⟨(atomEquiv M).symm atom,
        ((atomEquiv M).apply_symm_apply atom).symm⟩
  obtain ⟨sourceLower, rfl, hsourceBottom⟩ :=
    edgeAtAtomOnSide_withAtomFreeLine_cases M sourceAtom .bottom lower hbottom
  obtain ⟨sourceUpper, rfl, hsourceTop⟩ :=
    edgeAtAtomOnSide_withAtomFreeLine_cases M sourceAtom .top upper htop
  refine ⟨sourceLower, sourceUpper, rfl, rfl, sourceAtom, ?_, hsourceBottom,
    hsourceTop, ?_⟩
  · exact (disjointUnion_atomKind_inl M.incidence
      (emptyLineData M.layers.bounds).incidence sourceAtom).symm.trans hkind
  · refine (inlLine M.incidence
      (emptyLineData M.layers.bounds).incidence).injective ?_
    refine ((disjointUnion_lineOfEdge_inl M.incidence
      (emptyLineData M.layers.bounds).incidence sourceLower).symm.trans
      hline).trans ?_
    exact disjointUnion_lineOfEdge_inl M.incidence
      (emptyLineData M.layers.bounds).incidence sourceUpper

/-- **The summand's edge is isolated on the left of a serial passage.** -/
theorem not_oSerialNext_inrEdge_left
    (summandEdge : (emptyLineData M.layers.bounds).incidence.Edge)
    (edge : M.withAtomFreeLine.incidence.Edge) :
    ¬ M.withAtomFreeLine.incidence.OSerialNext
      (inrEdge M.incidence (emptyLineData M.layers.bounds).incidence
        summandEdge) edge := by
  intro hnext
  obtain ⟨sourceLower, _, hlower, _, _⟩ :=
    oSerialNext_withAtomFreeLine_cases M _ _ hnext
  exact inlEdge_ne_inrEdge M.incidence
    (emptyLineData M.layers.bounds).incidence sourceLower summandEdge
    hlower.symm

/-- **The summand's edge is isolated on the right of a serial passage.** -/
theorem not_oSerialNext_inrEdge_right
    (summandEdge : (emptyLineData M.layers.bounds).incidence.Edge)
    (edge : M.withAtomFreeLine.incidence.Edge) :
    ¬ M.withAtomFreeLine.incidence.OSerialNext edge
      (inrEdge M.incidence (emptyLineData M.layers.bounds).incidence
        summandEdge) := by
  intro hnext
  obtain ⟨_, sourceUpper, _, hupper, _⟩ :=
    oSerialNext_withAtomFreeLine_cases M _ _ hnext
  exact inlEdge_ne_inrEdge M.incidence
    (emptyLineData M.layers.bounds).incidence sourceUpper summandEdge
    hupper.symm

/-! ## Maximal ov-segments -/

/-- Serial passage is preserved by the left naming. -/
theorem oSerialNext_inl (lower upper : M.incidence.Edge)
    (hnext : M.incidence.OSerialNext lower upper) :
    M.withAtomFreeLine.incidence.OSerialNext
      (inlEdge M.incidence (emptyLineData M.layers.bounds).incidence lower)
      (inlEdge M.incidence
        (emptyLineData M.layers.bounds).incidence upper) := by
  obtain ⟨atom, hkind, hserial⟩ := hnext
  refine ⟨inlAtom M.incidence (emptyLineData M.layers.bounds).incidence atom,
    ?_, disjointUnion_serialAt_inl M.incidence
      (emptyLineData M.layers.bounds).incidence hserial⟩
  exact (disjointUnion_atomKind_inl M.incidence
    (emptyLineData M.layers.bounds).incidence atom).trans hkind

/-- Serial adjacency is preserved by the left naming. -/
theorem oSerialAdjacent_inl (first second : M.incidence.Edge)
    (hadj : M.incidence.OSerialAdjacent first second) :
    M.withAtomFreeLine.incidence.OSerialAdjacent
      (inlEdge M.incidence (emptyLineData M.layers.bounds).incidence first)
      (inlEdge M.incidence
        (emptyLineData M.layers.bounds).incidence second) := by
  rcases hadj with hforward | hbackward
  · exact Or.inl (oSerialNext_inl M _ _ hforward)
  · exact Or.inr (oSerialNext_inl M _ _ hbackward)

/-- **Segment membership transports to the coproduct.** -/
theorem sameMaximalOvSegment_withAtomFreeLine (first second : M.incidence.Edge)
    (hsame : M.incidence.SameMaximalOvSegment first second) :
    M.withAtomFreeLine.incidence.SameMaximalOvSegment
      (inlEdge M.incidence (emptyLineData M.layers.bounds).incidence first)
      (inlEdge M.incidence
        (emptyLineData M.layers.bounds).incidence second) := by
  induction hsame with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (oSerialAdjacent_inl M _ _ hstep)

/-- **A segment chain leaving an edge of the molecule stays in the
molecule.**

The summand's edge is isolated, so no chain can reach it from an edge of the
molecule; every point of the chain is therefore named by the molecule. -/
theorem exists_eq_inlEdge_of_sameMaximalOvSegment
    (first : M.incidence.Edge) (target : M.withAtomFreeLine.incidence.Edge)
    (hsame : M.withAtomFreeLine.incidence.SameMaximalOvSegment
      (inlEdge M.incidence
        (emptyLineData M.layers.bounds).incidence first) target) :
    ∃ second : M.incidence.Edge,
      target = inlEdge M.incidence
          (emptyLineData M.layers.bounds).incidence second ∧
        M.incidence.SameMaximalOvSegment first second := by
  induction hsame with
  | refl => exact ⟨first, rfl, Relation.ReflTransGen.refl⟩
  | tail _ hstep ih =>
      obtain ⟨middle, rfl, hchain⟩ := ih
      rcases hstep with hforward | hbackward
      · obtain ⟨sourceLower, sourceUpper, hlower, hupper, hnext⟩ :=
          oSerialNext_withAtomFreeLine_cases M _ _ hforward
        have hmiddle : middle = sourceLower :=
          (inlEdge M.incidence
            (emptyLineData M.layers.bounds).incidence).injective hlower
        subst hmiddle
        exact ⟨sourceUpper, hupper, hchain.tail (Or.inl hnext)⟩
      · obtain ⟨sourceLower, sourceUpper, hlower, hupper, hnext⟩ :=
          oSerialNext_withAtomFreeLine_cases M _ _ hbackward
        have hmiddle : middle = sourceUpper :=
          (inlEdge M.incidence
            (emptyLineData M.layers.bounds).incidence).injective hupper
        subst hmiddle
        exact ⟨sourceLower, hlower, hchain.tail (Or.inr hnext)⟩

/-- **Segment membership is unchanged by the atom-free summand.** -/
theorem sameMaximalOvSegment_withAtomFreeLine_iff
    (first second : M.incidence.Edge) :
    M.withAtomFreeLine.incidence.SameMaximalOvSegment
        (inlEdge M.incidence (emptyLineData M.layers.bounds).incidence first)
        (inlEdge M.incidence
          (emptyLineData M.layers.bounds).incidence second) ↔
      M.incidence.SameMaximalOvSegment first second := by
  constructor
  · intro hsame
    obtain ⟨target, htarget, hchain⟩ :=
      exists_eq_inlEdge_of_sameMaximalOvSegment M first _ hsame
    have htargetEq : second = target :=
      (inlEdge M.incidence
        (emptyLineData M.layers.bounds).incidence).injective htarget
    rwa [htargetEq]
  · exact sameMaximalOvSegment_withAtomFreeLine M first second

/-- **The segment of an edge of the molecule is the image of its segment
there.**

A maximal ov-segment is represented by its edge class, so this is the class
statement corresponding to the membership equivalence. -/
theorem maximalOvSegmentEdges_inl (edge : M.incidence.Edge) :
    M.withAtomFreeLine.incidence.maximalOvSegmentEdges
        (inlEdge M.incidence
          (emptyLineData M.layers.bounds).incidence edge) =
      (M.incidence.maximalOvSegmentEdges edge).image
        (inlEdge M.incidence
          (emptyLineData M.layers.bounds).incidence) := by
  classical
  ext target
  constructor
  · intro hmem
    have hsame :=
      (M.withAtomFreeLine.incidence.mem_maximalOvSegmentEdges _ _).mp hmem
    obtain ⟨source, rfl, hchain⟩ :=
      exists_eq_inlEdge_of_sameMaximalOvSegment M edge _ hsame
    exact Finset.mem_image.mpr ⟨source,
      (M.incidence.mem_maximalOvSegmentEdges edge source).mpr hchain, rfl⟩
  · intro hmem
    obtain ⟨source, hsource, rfl⟩ := Finset.mem_image.mp hmem
    exact (M.withAtomFreeLine.incidence.mem_maximalOvSegmentEdges _ _).mpr
      (sameMaximalOvSegment_withAtomFreeLine M edge source
        ((M.incidence.mem_maximalOvSegmentEdges edge source).mp hsource))

/-- A chain out of the summand's edge never leaves it. -/
theorem eq_inrEdge_of_sameMaximalOvSegment
    (summandEdge : (emptyLineData M.layers.bounds).incidence.Edge)
    (target : M.withAtomFreeLine.incidence.Edge)
    (hsame : M.withAtomFreeLine.incidence.SameMaximalOvSegment
      (inrEdge M.incidence (emptyLineData M.layers.bounds).incidence
        summandEdge) target) :
    target = inrEdge M.incidence
      (emptyLineData M.layers.bounds).incidence summandEdge := by
  induction hsame with
  | refl => rfl
  | tail _ hstep ih =>
      rw [ih] at hstep
      rcases hstep with hforward | hbackward
      · exact absurd hforward
          (not_oSerialNext_inrEdge_left M summandEdge _)
      · exact absurd hbackward
          (not_oSerialNext_inrEdge_right M summandEdge _)

/-- **The summand's edge is a maximal ov-segment on its own.**

Together with the previous lemma this is the shape of the segment
decomposition: the coproduct's segments are those of the molecule, named
across, together with this one extra singleton. -/
theorem maximalOvSegmentEdges_inrEdge
    (summandEdge : (emptyLineData M.layers.bounds).incidence.Edge) :
    M.withAtomFreeLine.incidence.maximalOvSegmentEdges
        (inrEdge M.incidence
          (emptyLineData M.layers.bounds).incidence summandEdge) =
      {inrEdge M.incidence
        (emptyLineData M.layers.bounds).incidence summandEdge} := by
  classical
  ext target
  constructor
  · intro hmem
    refine Finset.mem_singleton.mpr ?_
    exact eq_inrEdge_of_sameMaximalOvSegment M summandEdge target
      ((M.withAtomFreeLine.incidence.mem_maximalOvSegmentEdges _ _).mp hmem)
  · intro htarget
    rw [Finset.mem_singleton.mp htarget]
    exact M.withAtomFreeLine.incidence.self_mem_maximalOvSegmentEdges _

/-! ## The crossing lines of a layer -/

/-- The summand's line never crosses a layer of the coproduct.

This needs the layer interval to have more than one point, which is exactly
where the reversed lifespan lives. -/
theorem not_lineCrossesAt_inrLine (hlt : M.layers.bounds.ellLo <
      M.layers.bounds.ellHi)
    (summandLine : (emptyLineData M.layers.bounds).incidence.Line)
    (layer : AtomLayer M.layers.bounds) :
    ¬ M.withAtomFreeLine.layers.LineCrossesAt
      (inrLine M.incidence (emptyLineData M.layers.bounds).incidence
        summandLine) layer := by
  intro hcross
  have hcross' : (disjointUnionLayers M (emptyLineData M.layers.bounds)
      rfl).LineCrossesAt
      (inrLine M.incidence (emptyLineData M.layers.bounds).incidence
        summandLine) layer := hcross
  rw [LayerData.lineCrossesAt_iff_endpointIndex,
    disjointUnionLayers_startLayer_inr,
    disjointUnionLayers_finishLayer_inr] at hcross'
  simp only [AtomLayer.cast, FinishLayer.cast, id_eq] at hcross'
  have hbound : M.layers.bounds.ellHi ≤ layer.1 ∧
      layer.1 + 1 ≤ M.layers.bounds.ellLo := hcross'
  omega

/-- **The crossing lines of a layer are the molecule's, named across.** -/
theorem linesCrossingAt_withAtomFreeLine
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi)
    (layer : AtomLayer M.layers.bounds) :
    M.withAtomFreeLine.layers.linesCrossingAt layer =
      (M.layers.linesCrossingAt layer).image
        (inlLine M.incidence
          (emptyLineData M.layers.bounds).incidence) := by
  classical
  ext target
  refine disjointUnion_line_cases M.incidence
    (emptyLineData M.layers.bounds).incidence
    (fun target => target ∈ M.withAtomFreeLine.layers.linesCrossingAt layer ↔
      target ∈ (M.layers.linesCrossingAt layer).image
        (inlLine M.incidence
          (emptyLineData M.layers.bounds).incidence)) ?_ ?_ target
  · intro source
    constructor
    · intro hmem
      refine Finset.mem_image.mpr ⟨source, ?_, rfl⟩
      refine (M.layers.mem_linesCrossingAt layer source).mpr ?_
      exact (lineCrossesAt_withAtomFreeLine M layer source).mp
        ((M.withAtomFreeLine.layers.mem_linesCrossingAt layer _).mp hmem)
    · intro hmem
      obtain ⟨other, hother, hname⟩ := Finset.mem_image.mp hmem
      have hsame : other = source :=
        (inlLine M.incidence
          (emptyLineData M.layers.bounds).incidence).injective hname
      subst hsame
      refine (M.withAtomFreeLine.layers.mem_linesCrossingAt layer _).mpr ?_
      exact (lineCrossesAt_withAtomFreeLine M layer other).mpr
        ((M.layers.mem_linesCrossingAt layer other).mp hother)
  · intro source
    constructor
    · intro hmem
      exact absurd
        ((M.withAtomFreeLine.layers.mem_linesCrossingAt layer _).mp hmem)
        (not_lineCrossesAt_inrLine M hlt source layer)
    · intro hmem
      obtain ⟨other, _, hname⟩ := Finset.mem_image.mp hmem
      exact absurd hname (inlLine_ne_inrLine M.incidence
        (emptyLineData M.layers.bounds).incidence other source)

/-! ## The occurring lines of a layer -/

/-- A line of the molecule occurs in a layer of the coproduct exactly when it
occurs in that layer of the molecule. -/
theorem lineOccursAt_withAtomFreeLine (layer : AtomLayer M.layers.bounds)
    (line : M.incidence.Line) :
    M.withAtomFreeLine.layers.LineOccursAt
        (inlLine M.incidence (emptyLineData M.layers.bounds).incidence line)
        layer ↔
      M.layers.LineOccursAt line layer := by
  show (disjointUnionLayers M (emptyLineData M.layers.bounds) rfl).LineOccursAt
      (inlLine M.incidence (emptyLineData M.layers.bounds).incidence line)
      layer ↔ M.layers.LineOccursAt line layer
  rw [LayerData.lineOccursAt_iff_endpointIndex,
    LayerData.lineOccursAt_iff_endpointIndex,
    disjointUnionLayers_startLayer_inl, disjointUnionLayers_finishLayer_inl]
  exact Iff.rfl

/-- The summand's line occurs in no layer of the coproduct. -/
theorem not_lineOccursAt_inrLine (hlt : M.layers.bounds.ellLo <
      M.layers.bounds.ellHi)
    (summandLine : (emptyLineData M.layers.bounds).incidence.Line)
    (layer : AtomLayer M.layers.bounds) :
    ¬ M.withAtomFreeLine.layers.LineOccursAt
      (inrLine M.incidence (emptyLineData M.layers.bounds).incidence
        summandLine) layer := by
  intro hoccurs
  have hoccurs' : (disjointUnionLayers M (emptyLineData M.layers.bounds)
      rfl).LineOccursAt
      (inrLine M.incidence (emptyLineData M.layers.bounds).incidence
        summandLine) layer := hoccurs
  rw [LayerData.lineOccursAt_iff_endpointIndex,
    disjointUnionLayers_startLayer_inr,
    disjointUnionLayers_finishLayer_inr] at hoccurs'
  simp only [AtomLayer.cast, FinishLayer.cast, id_eq] at hoccurs'
  have hbound : M.layers.bounds.ellHi ≤ layer.1 ∧
      layer.1 ≤ M.layers.bounds.ellLo := hoccurs'
  omega

/-- **The occurring lines of a layer are the molecule's, named across.** -/
theorem linesOccurringAt_withAtomFreeLine
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi)
    (layer : AtomLayer M.layers.bounds) :
    M.withAtomFreeLine.layers.linesOccurringAt layer =
      (M.layers.linesOccurringAt layer).image
        (inlLine M.incidence
          (emptyLineData M.layers.bounds).incidence) := by
  classical
  ext target
  refine disjointUnion_line_cases M.incidence
    (emptyLineData M.layers.bounds).incidence
    (fun target => target ∈ M.withAtomFreeLine.layers.linesOccurringAt layer ↔
      target ∈ (M.layers.linesOccurringAt layer).image
        (inlLine M.incidence
          (emptyLineData M.layers.bounds).incidence)) ?_ ?_ target
  · intro source
    constructor
    · intro hmem
      refine Finset.mem_image.mpr ⟨source, ?_, rfl⟩
      refine (M.layers.mem_linesOccurringAt layer source).mpr ?_
      exact (lineOccursAt_withAtomFreeLine M layer source).mp
        ((M.withAtomFreeLine.layers.mem_linesOccurringAt layer _).mp hmem)
    · intro hmem
      obtain ⟨other, hother, hname⟩ := Finset.mem_image.mp hmem
      have hsame : other = source :=
        (inlLine M.incidence
          (emptyLineData M.layers.bounds).incidence).injective hname
      subst hsame
      refine (M.withAtomFreeLine.layers.mem_linesOccurringAt layer _).mpr ?_
      exact (lineOccursAt_withAtomFreeLine M layer other).mpr
        ((M.layers.mem_linesOccurringAt layer other).mp hother)
  · intro source
    constructor
    · intro hmem
      exact absurd
        ((M.withAtomFreeLine.layers.mem_linesOccurringAt layer _).mp hmem)
        (not_lineOccursAt_inrLine M hlt source layer)
    · intro hmem
      obtain ⟨other, _, hname⟩ := Finset.mem_image.mp hmem
      exact absurd hname (inlLine_ne_inrLine M.incidence
        (emptyLineData M.layers.bounds).incidence other source)

/-! ## Atoms on lines, and connection through a layer -/

/-- **An atom of the molecule lies on a line of the molecule in the coproduct
exactly when it does in the molecule.** -/
theorem atomOnLine_withAtomFreeLine (atom : M.incidence.Atom)
    (line : M.incidence.Line) :
    M.withAtomFreeLine.incidence.AtomOnLine (atomEquiv M atom)
        (inlLine M.incidence
          (emptyLineData M.layers.bounds).incidence line) ↔
      M.incidence.AtomOnLine atom line := by
  constructor
  · intro hon
    rcases atomOnLine_disjointUnion_cases M.incidence
      (emptyLineData M.layers.bounds).incidence hon with
      ⟨sourceAtom, sourceLine, hatomName, hlineName, hsource⟩ |
      ⟨sourceAtom, _, _, _, _⟩
    · have hatomEq : atom = sourceAtom :=
        (inlAtom M.incidence
          (emptyLineData M.layers.bounds).incidence).injective hatomName
      have hlineEq : line = sourceLine :=
        (inlLine M.incidence
          (emptyLineData M.layers.bounds).incidence).injective hlineName
      rw [hatomEq, hlineEq]
      exact hsource
    · exact ((atomFreeSummandAtomIsEmpty M).false sourceAtom).elim
  · rintro ⟨port, hportAtom, hportLine⟩
    refine ⟨inlPort M.incidence
      (emptyLineData M.layers.bounds).incidence port, ?_, ?_⟩
    · exact (disjointUnion_portAtom_inl M.incidence
        (emptyLineData M.layers.bounds).incidence port).trans
        (congrArg (inlAtom M.incidence
          (emptyLineData M.layers.bounds).incidence) hportAtom)
    · refine Eq.trans ?_ (congrArg (inlLine M.incidence
        (emptyLineData M.layers.bounds).incidence) hportLine)
      exact (congrArg (RawIncidence.disjointUnion M.incidence
          (emptyLineData M.layers.bounds).incidence).lineOfEdge
        (disjointUnion_portEdge_inl M.incidence
          (emptyLineData M.layers.bounds).incidence port)).trans
        (disjointUnion_lineOfEdge_inl M.incidence
          (emptyLineData M.layers.bounds).incidence (M.incidence.portEdge port))

/-- **Connection through the atoms of a layer is unchanged.**

Both witnessing atoms belong to the molecule, both incidences transport, and
so does bond connectivity inside the layer. -/
theorem linesConnectedVia_withAtomFreeLine (layer : AtomLayer M.layers.bounds)
    (first second : M.incidence.Line) :
    M.withAtomFreeLine.incidence.LinesConnectedVia
        (M.withAtomFreeLine.layers.atomsAt layer)
        (inlLine M.incidence (emptyLineData M.layers.bounds).incidence first)
        (inlLine M.incidence
          (emptyLineData M.layers.bounds).incidence second) ↔
      M.incidence.LinesConnectedVia (M.layers.atomsAt layer) first second := by
  constructor
  · rintro ⟨firstAtom, secondAtom, hfirstMem, hsecondMem, hfirstOn, hsecondOn,
      hconnected⟩
    obtain ⟨sourceFirst, rfl⟩ : ∃ source, firstAtom = atomEquiv M source :=
      ⟨(atomEquiv M).symm firstAtom,
        ((atomEquiv M).apply_symm_apply firstAtom).symm⟩
    obtain ⟨sourceSecond, rfl⟩ : ∃ source, secondAtom = atomEquiv M source :=
      ⟨(atomEquiv M).symm secondAtom,
        ((atomEquiv M).apply_symm_apply secondAtom).symm⟩
    have hfirstSource : sourceFirst ∈ M.layers.atomsAt layer :=
      (mem_atomsAt_withAtomFreeLine M layer sourceFirst _ rfl).mp hfirstMem
    have hsecondSource : sourceSecond ∈ M.layers.atomsAt layer :=
      (mem_atomsAt_withAtomFreeLine M layer sourceSecond _ rfl).mp hsecondMem
    refine ⟨sourceFirst, sourceSecond, hfirstSource, hsecondSource,
      (atomOnLine_withAtomFreeLine M sourceFirst first).mp hfirstOn,
      (atomOnLine_withAtomFreeLine M sourceSecond second).mp hsecondOn, ?_⟩
    refine (sameBondComponentWithin_withAtomFreeLine_iff M layer
      ⟨sourceFirst, hfirstSource⟩ ⟨sourceSecond, hsecondSource⟩).mp ?_
    exact hconnected
  · rintro ⟨firstAtom, secondAtom, hfirstMem, hsecondMem, hfirstOn, hsecondOn,
      hconnected⟩
    refine ⟨atomEquiv M firstAtom, atomEquiv M secondAtom,
      (mem_atomsAt_withAtomFreeLine M layer firstAtom _ rfl).mpr hfirstMem,
      (mem_atomsAt_withAtomFreeLine M layer secondAtom _ rfl).mpr hsecondMem,
      (atomOnLine_withAtomFreeLine M firstAtom first).mpr hfirstOn,
      (atomOnLine_withAtomFreeLine M secondAtom second).mpr hsecondOn, ?_⟩
    exact (sameBondComponentWithin_withAtomFreeLine_iff M layer
      ⟨firstAtom, hfirstMem⟩ ⟨secondAtom, hsecondMem⟩).mpr hconnected

/-- The component naming agrees with the component of an atom. -/
theorem layerComponentEquiv_atomBondComponent
    (layer : AtomLayer M.layers.bounds)
    (atom : AtomIn M.incidence (M.layers.atomsAt layer)) :
    layerComponentEquiv M layer
        (M.incidence.atomBondComponent (M.layers.atomsAt layer) atom) =
      M.withAtomFreeLine.incidence.atomBondComponent
        (M.withAtomFreeLine.layers.atomsAt layer)
        (atomInLayerEquiv M layer atom) :=
  rfl

/-- **A line meets a component of a layer exactly when it does in the
molecule**, under the component naming. -/
theorem lineMeetsLayerComponent_withAtomFreeLine
    (layer : AtomLayer M.layers.bounds) (component : M.LayerComponent layer)
    (line : M.incidence.Line)
    (hmeets : M.LineMeetsLayerComponent layer component line) :
    M.withAtomFreeLine.LineMeetsLayerComponent layer
      (layerComponentEquiv M layer component)
      (inlLine M.incidence
        (emptyLineData M.layers.bounds).incidence line) := by
  obtain ⟨atom, ⟨hmem, hcomponent⟩, hon⟩ := hmeets
  refine ⟨atomEquiv M atom, ⟨(mem_atomsAt_withAtomFreeLine M layer atom _
    rfl).mpr hmem, ?_⟩, (atomOnLine_withAtomFreeLine M atom line).mpr hon⟩
  rw [← hcomponent, layerComponentEquiv_atomBondComponent]
  rfl

/-! ## Clause (1b) -/

/-- **Clause (1b) survives adjoining the atom-free summand.**

Every occurring line of the coproduct is one of the molecule's, so the first
alternative transports along the connection lemma and the second along the
crossing-line naming.  Every component of the coproduct is a named component of
the molecule, so the witness for the second conjunct transports too. -/
theorem definition320ClauseBAt_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi)
    (layer : AtomLayer M.layers.bounds)
    (hclause : M.Definition320ClauseBAt h layer) :
    M.withAtomFreeLine.Definition320ClauseBAt hunion layer := by
  classical
  constructor
  · intro line hline
    rw [linesOccurringAt_withAtomFreeLine M hlt layer] at hline
    obtain ⟨source, hsource, rfl⟩ := Finset.mem_image.mp hline
    rcases hclause.1 source hsource with ⟨rootLine, hroot, hconnected⟩ | hcross
    · refine Or.inl ⟨inlLine M.incidence
        (emptyLineData M.layers.bounds).incidence rootLine, ?_, ?_⟩
      · rw [linesCrossingAt_withAtomFreeLine M hlt layer]
        exact Finset.mem_image.mpr ⟨rootLine, hroot, rfl⟩
      · exact (linesConnectedVia_withAtomFreeLine M layer source
          rootLine).mpr hconnected
    · refine Or.inr ?_
      rw [linesCrossingAt_withAtomFreeLine M hlt layer]
      exact Finset.mem_image.mpr ⟨source, hcross, rfl⟩
  · intro component
    obtain ⟨rootLine, hroot, hmeets⟩ :=
      hclause.2 ((layerComponentEquiv M layer).symm component)
    refine ⟨inlLine M.incidence
      (emptyLineData M.layers.bounds).incidence rootLine, ?_, ?_⟩
    · rw [linesCrossingAt_withAtomFreeLine M hlt layer]
      exact Finset.mem_image.mpr ⟨rootLine, hroot, rfl⟩
    · have hmapped := lineMeetsLayerComponent_withAtomFreeLine M layer
        ((layerComponentEquiv M layer).symm component) rootLine hmeets
      rwa [(layerComponentEquiv M layer).apply_symm_apply] at hmapped

/-! ## The initial links -/

instance atomFreeSummandLinkIsEmpty :
    IsEmpty (emptyLineData M.layers.bounds).incidence.Link :=
  ⟨fun link => (Identity.equivFin link).elim0⟩

/-- **The coproduct has the molecule's initial links**, since the summand has
none. -/
noncomputable def linkEquiv :
    M.incidence.Link ≃ M.withAtomFreeLine.incidence.Link :=
  (Equiv.sumEmpty M.incidence.Link
      (emptyLineData M.layers.bounds).incidence.Link).symm.trans
    (disjointUnionLinkEquiv M.incidence
      (emptyLineData M.layers.bounds).incidence)

@[simp] theorem linkEquiv_apply (link : M.incidence.Link) :
    linkEquiv M link =
      inlLink M.incidence (emptyLineData M.layers.bounds).incidence link :=
  rfl

/-- **The lines of an initial link are the molecule's, named across.** -/
theorem linkLines_withAtomFreeLine (h : M.WellFormed)
    (hunion : M.withAtomFreeLine.WellFormed) (link : M.incidence.Link) :
    M.withAtomFreeLine.links.linkLines hunion.lineEndWellFormed
        (linkEquiv M link) =
      Sym2.map (inlLine M.incidence
        (emptyLineData M.layers.bounds).incidence)
        (M.links.linkLines h.lineEndWellFormed link) := by
  classical
  have hends : M.withAtomFreeLine.links.linkEnds (linkEquiv M link) =
      Sym2.map (inlBottomEnd M.incidence
        (emptyLineData M.layers.bounds).incidence)
        (M.links.linkEnds link) :=
    disjointUnionLinks_linkEnds_inl M (emptyLineData M.layers.bounds) link
  unfold InitialLinkData.linkLines
  rw [hends]
  generalize M.links.linkEnds link = ends
  induction ends using Sym2.ind with
  | _ first second =>
      rw [Sym2.map_mk]
      exact congrArg₂ Sym2.mk
        (disjointUnion_lineOfEdge_inl M.incidence
          (emptyLineData M.layers.bounds).incidence first.1)
        (disjointUnion_lineOfEdge_inl M.incidence
          (emptyLineData M.layers.bounds).incidence second.1)

/-- **A line of the molecule has an initial link in the coproduct exactly when
it has one in the molecule.** -/
theorem lineHasInitialLink_withAtomFreeLine (h : M.WellFormed)
    (hunion : M.withAtomFreeLine.WellFormed) (line : M.incidence.Line) :
    M.withAtomFreeLine.LineHasInitialLink hunion
        (inlLine M.incidence
          (emptyLineData M.layers.bounds).incidence line) ↔
      M.LineHasInitialLink h line := by
  constructor
  · rintro ⟨link, hincident⟩
    obtain ⟨source, rfl⟩ : ∃ source, link = linkEquiv M source :=
      ⟨(linkEquiv M).symm link,
        ((linkEquiv M).apply_symm_apply link).symm⟩
    refine ⟨source, ?_⟩
    have hmem : inlLine M.incidence
        (emptyLineData M.layers.bounds).incidence line ∈
        Sym2.map (inlLine M.incidence
          (emptyLineData M.layers.bounds).incidence)
          (M.links.linkLines h.lineEndWellFormed source) :=
      (linkLines_withAtomFreeLine M h hunion source) ▸ hincident
    obtain ⟨other, hother, hname⟩ := Sym2.mem_map.mp hmem
    have hsame : other = line :=
      (inlLine M.incidence
        (emptyLineData M.layers.bounds).incidence).injective hname
    rwa [hsame] at hother
  · rintro ⟨link, hincident⟩
    refine ⟨linkEquiv M link, ?_⟩
    have hmem : inlLine M.incidence
        (emptyLineData M.layers.bounds).incidence line ∈
        Sym2.map (inlLine M.incidence
          (emptyLineData M.layers.bounds).incidence)
          (M.links.linkLines h.lineEndWellFormed link) :=
      Sym2.mem_map.mpr ⟨line, hincident, rfl⟩
    rw [← linkLines_withAtomFreeLine M h hunion link] at hmem
    exact hmem

/-! ## Clause (1d) -/

/-- Connection to another crossing line transports. -/
theorem connectedToAnotherCrossingLine_withAtomFreeLine
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi)
    (layer : AtomLayer M.layers.bounds) (line : M.incidence.Line)
    (hconn : M.ConnectedToAnotherCrossingLine layer line) :
    M.withAtomFreeLine.ConnectedToAnotherCrossingLine layer
      (inlLine M.incidence
        (emptyLineData M.layers.bounds).incidence line) := by
  obtain ⟨other, hother, hne, hvia⟩ := hconn
  refine ⟨inlLine M.incidence
    (emptyLineData M.layers.bounds).incidence other, ?_, ?_, ?_⟩
  · rw [linesCrossingAt_withAtomFreeLine M hlt layer]
    exact Finset.mem_image.mpr ⟨other, hother, rfl⟩
  · intro heq
    exact hne ((inlLine M.incidence
      (emptyLineData M.layers.bounds).incidence).injective heq)
  · exact (linesConnectedVia_withAtomFreeLine M layer line other).mpr hvia

/-- Clause (1d) at the bottom layer transports. -/
theorem definition320ClauseDBottom_withAtomFreeLine (h : M.WellFormed)
    (hunion : M.withAtomFreeLine.WellFormed)
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi)
    (hclause : M.Definition320ClauseDBottom h) :
    M.withAtomFreeLine.Definition320ClauseDBottom hunion := by
  intro line hline
  rw [linesCrossingAt_withAtomFreeLine M hlt _] at hline
  obtain ⟨source, hsource, rfl⟩ := Finset.mem_image.mp hline
  rcases hclause source hsource with hconn | ⟨linked, hlinked, hvia⟩ | hself
  · exact Or.inl (connectedToAnotherCrossingLine_withAtomFreeLine M hlt _
      source hconn)
  · refine Or.inr (Or.inl ⟨inlLine M.incidence
      (emptyLineData M.layers.bounds).incidence linked, ?_, ?_⟩)
    · exact (lineHasInitialLink_withAtomFreeLine M h hunion linked).mpr hlinked
    · exact (linesConnectedVia_withAtomFreeLine M _ source linked).mpr hvia
  · exact Or.inr (Or.inr
      ((lineHasInitialLink_withAtomFreeLine M h hunion source).mpr hself))

/-- Clause (1d) above the bottom layer transports. -/
theorem definition320ClauseDAbove_withAtomFreeLine
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi)
    (layer previous : AtomLayer M.layers.bounds)
    (hclause : M.Definition320ClauseDAbove layer previous) :
    M.withAtomFreeLine.Definition320ClauseDAbove layer previous := by
  refine ⟨hclause.1, ?_⟩
  intro line hline
  rw [linesCrossingAt_withAtomFreeLine M hlt layer] at hline
  obtain ⟨source, hsource, rfl⟩ := Finset.mem_image.mp hline
  rcases hclause.2 source hsource with hconn | ⟨previousLine, hprev, hvia⟩ |
    hcross
  · exact Or.inl (connectedToAnotherCrossingLine_withAtomFreeLine M hlt layer
      source hconn)
  · refine Or.inr (Or.inl ⟨inlLine M.incidence
      (emptyLineData M.layers.bounds).incidence previousLine, ?_, ?_⟩)
    · rw [linesCrossingAt_withAtomFreeLine M hlt previous]
      exact Finset.mem_image.mpr ⟨previousLine, hprev, rfl⟩
    · exact (linesConnectedVia_withAtomFreeLine M layer source
        previousLine).mpr hvia
  · refine Or.inr (Or.inr ?_)
    rw [linesCrossingAt_withAtomFreeLine M hlt previous]
    exact Finset.mem_image.mpr ⟨source, hcross, rfl⟩

/-- **Clause (1d) survives adjoining the atom-free summand.** -/
theorem definition320ClauseDAt_withAtomFreeLine (h : M.WellFormed)
    (hunion : M.withAtomFreeLine.WellFormed)
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi)
    (layer : AtomLayer M.layers.bounds)
    (hclause : M.Definition320ClauseDAt h layer) :
    M.withAtomFreeLine.Definition320ClauseDAt hunion layer := by
  classical
  by_cases hbottom : layer = M.layers.bounds.bottom
  · have hbottom' : layer = M.withAtomFreeLine.layers.bounds.bottom := hbottom
    have hsource : M.Definition320ClauseDBottom h := Eq.mp (ite_eq_left hbottom) hclause
    exact Eq.mpr (ite_eq_left hbottom')
      (definition320ClauseDBottom_withAtomFreeLine M h hunion hlt hsource)
  · have hbottom' : ¬ layer = M.withAtomFreeLine.layers.bounds.bottom := hbottom
    have hsource : ∃ previous, M.Definition320ClauseDAbove layer previous :=
      Eq.mp (ite_eq_right hbottom) hclause
    obtain ⟨previous, habove⟩ := hsource
    exact Eq.mpr (ite_eq_right hbottom') ⟨previous,
      definition320ClauseDAbove_withAtomFreeLine M hlt layer previous habove⟩

/-! ## Interface for the cluster data

Definition 3.20's clause (1a) also bounds the cluster numbers of a layer, and
clause (1c) asks the auxiliary cluster graph of every layer to be a forest.
The structure below records exactly the four facts needed by the clause
transport theorems in this foundational dependency layer.

Downstream modules construct the ordered C-skeleton and layer-cluster
representation bridges.  In particular, the component cluster count,
cluster particle number, and cluster recollision number are proved there by
explicit equivalences.  The separate auxiliary-cluster-graph bridge proves
the forest field and packages all four results into this interface. -/

/-- Cluster data required to transport Definition 3.20 across the atom-free
coproduct.  Each field retains the paper's layer and cluster dependencies. -/
structure AtomFreeSummandPreservesClusterData (h : M.WellFormed)
    (hunion : M.withAtomFreeLine.WellFormed) : Prop where
  /-- A layer's component cluster numbers agree, component by
  component, under the transported component naming. -/
  componentClusterNumber :
    ∀ (layer : AtomLayer M.layers.bounds) (component : M.LayerComponent layer),
      M.withAtomFreeLine.layerComponentClusterNumber hunion layer
          (layerComponentEquiv M layer component) =
        M.layerComponentClusterNumber h layer component
  /-- Every cluster of a layer of the coproduct has exactly the particle
  number of one of the molecule's clusters. -/
  clusterParticleNumber :
    ∀ (layer : AtomLayer M.layers.bounds)
      (cluster : M.withAtomFreeLine.LayerCluster hunion layer),
      ∃ source : M.LayerCluster h layer,
        M.withAtomFreeLine.layerClusterParticleNumber hunion layer cluster =
          M.layerClusterParticleNumber h layer source
  /-- Every cluster of a layer of the coproduct has exactly the recollision
  number of one of the molecule's clusters. -/
  clusterRecollisionNumber :
    ∀ (layer : AtomLayer M.layers.bounds)
      (cluster : M.withAtomFreeLine.LayerCluster hunion layer),
      ∃ source : M.LayerCluster h layer,
        M.withAtomFreeLine.layerClusterRecollisionNumber hunion layer cluster =
          M.layerClusterRecollisionNumber h layer source
  /-- The layer cluster graphs of the coproduct are forests when the
  molecule's are. -/
  clusterGraphIsForest :
    ∀ layer : AtomLayer M.layers.bounds,
      M.LayerClusterGraphIsForest h layer →
        M.withAtomFreeLine.LayerClusterGraphIsForest hunion layer

/-! ## Clause (1a), conditional on the cluster-data interface -/

/-- **Clause (1a) survives adjoining the atom-free summand, conditional on
the explicitly supplied cluster-data bridge.**

The crossing-line count is transported by the injective line naming.  The
three cluster bounds use the corresponding fields of
`AtomFreeSummandPreservesClusterData`; this theorem consumes the complete
interface witness rather than constructing it at this dependency level. -/
theorem definition320ClauseAAt_withAtomFreeLine
    (parameters : Definition320Parameters)
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi)
    (hagrees : M.AtomFreeSummandPreservesClusterData h hunion)
    (layer : AtomLayer M.layers.bounds)
    (hclause : Definition320ClauseAAt parameters M h layer) :
    Definition320ClauseAAt parameters M.withAtomFreeLine hunion layer := by
  classical
  rcases hclause with ⟨hcrossing, hcomponents, hclusters⟩
  constructor
  · calc
      (M.withAtomFreeLine.layers.linesCrossingAt layer).card =
          ((M.layers.linesCrossingAt layer).image
            (inlLine M.incidence
              (emptyLineData M.layers.bounds).incidence)).card :=
        congrArg Finset.card (linesCrossingAt_withAtomFreeLine M hlt layer)
      _ = (M.layers.linesCrossingAt layer).card :=
        Finset.card_image_of_injective _
          (inlLine M.incidence
            (emptyLineData M.layers.bounds).incidence).injective
      _ ≤ parameters.particleCap layer.1 := hcrossing
  constructor
  · intro component
    let source := (layerComponentEquiv M layer).symm component
    have heq := hagrees.componentClusterNumber layer source
    have hbound := hcomponents source
    rw [(layerComponentEquiv M layer).apply_symm_apply] at heq
    rw [heq]
    exact hbound
  · intro cluster
    obtain ⟨particleSource, hparticle⟩ :=
      hagrees.clusterParticleNumber layer cluster
    obtain ⟨recollisionSource, hrecollision⟩ :=
      hagrees.clusterRecollisionNumber layer cluster
    constructor
    · rw [hparticle]
      exact (hclusters particleSource).1
    · rw [hrecollision]
      exact (hclusters recollisionSource).2

/-! ## Clause (1c), conditional on the layer-cluster data -/

/-- Bottom-layer occurring lines are carried exactly by the left line naming. -/
private def bottomLayerLineMap_withAtomFreeLine
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi) :
    M.BottomLayerLine → M.withAtomFreeLine.BottomLayerLine :=
  fun line ↦ ⟨inlLine M.incidence
    (emptyLineData M.layers.bounds).incidence line.1, by
      rw [linesOccurringAt_withAtomFreeLine M hlt]
      exact Finset.mem_image.mpr ⟨line.1, line.2, rfl⟩⟩

private theorem bottomLayerLineMap_withAtomFreeLine_injective
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi) :
    Function.Injective (bottomLayerLineMap_withAtomFreeLine M hlt) := by
  intro first second heq
  apply Subtype.ext
  apply (inlLine M.incidence
    (emptyLineData M.layers.bounds).incidence).injective
  exact congrArg Subtype.val heq

private theorem bottomLayerLineMap_withAtomFreeLine_surjective
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi) :
    Function.Surjective (bottomLayerLineMap_withAtomFreeLine M hlt) := by
  intro target
  have htarget : target.1 ∈
      M.withAtomFreeLine.layers.linesOccurringAt M.layers.bounds.bottom :=
    target.2
  have himage : target.1 ∈
      (M.layers.linesOccurringAt M.layers.bounds.bottom).image
        (inlLine M.incidence
          (emptyLineData M.layers.bounds).incidence) := by
    rw [← linesOccurringAt_withAtomFreeLine M hlt]
    exact htarget
  obtain ⟨source, hsource, hname⟩ := Finset.mem_image.mp himage
  refine ⟨⟨source, hsource⟩, ?_⟩
  apply Subtype.ext
  exact hname

/-- Exact vertex equivalence for the two bottom initial-link multigraphs. -/
private noncomputable def bottomLayerLineEquiv_withAtomFreeLine
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi) :
    M.BottomLayerLine ≃ M.withAtomFreeLine.BottomLayerLine :=
  Equiv.ofBijective (bottomLayerLineMap_withAtomFreeLine M hlt)
    ⟨bottomLayerLineMap_withAtomFreeLine_injective M hlt,
      bottomLayerLineMap_withAtomFreeLine_surjective M hlt⟩

@[simp]
private theorem bottomLayerLineEquiv_withAtomFreeLine_apply
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi)
    (line : M.BottomLayerLine) :
    (bottomLayerLineEquiv_withAtomFreeLine M hlt line).1 =
      inlLine M.incidence (emptyLineData M.layers.bounds).incidence line.1 :=
  rfl

/-- One named link joins the named bottom vertices exactly when the source
link joins the source vertices.  No `ellLo = 1` assumption is used. -/
private theorem bottomInitialLinkJoins_withAtomFreeLine_iff
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi)
    (link : M.incidence.Link) (first second : M.BottomLayerLine) :
    M.withAtomFreeLine.BottomInitialLinkJoins hunion (linkEquiv M link)
        (bottomLayerLineEquiv_withAtomFreeLine M hlt first)
        (bottomLayerLineEquiv_withAtomFreeLine M hlt second) ↔
      M.BottomInitialLinkJoins h link first second := by
  unfold BottomInitialLinkJoins
  rw [linkLines_withAtomFreeLine M h hunion link]
  change Sym2.map (inlLine M.incidence
      (emptyLineData M.layers.bounds).incidence)
        (M.links.linkLines h.lineEndWellFormed link) =
      Sym2.mk (inlLine M.incidence
          (emptyLineData M.layers.bounds).incidence first.1)
        (inlLine M.incidence
          (emptyLineData M.layers.bounds).incidence second.1) ↔ _
  rw [← Sym2.map_mk]
  exact (Sym2.map.injective
    (inlLine M.incidence
      (emptyLineData M.layers.bounds).incidence).injective).eq_iff

/-- The bottom-edge predicate is preserved and reflected without using an
`ellLo = 1` premise; it is transported on its actual subtype carrier. -/
private theorem isBottomInitialLinkEdge_withAtomFreeLine_iff
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi)
    (link : M.incidence.Link) :
    M.withAtomFreeLine.IsBottomInitialLinkEdge hunion (linkEquiv M link) ↔
      M.IsBottomInitialLinkEdge h link := by
  constructor
  · rintro ⟨first, second, hjoins⟩
    let sourceFirst := (bottomLayerLineEquiv_withAtomFreeLine M hlt).symm first
    let sourceSecond := (bottomLayerLineEquiv_withAtomFreeLine M hlt).symm second
    refine ⟨sourceFirst, sourceSecond,
      (bottomInitialLinkJoins_withAtomFreeLine_iff M h hunion hlt
        _ sourceFirst sourceSecond).mp ?_⟩
    simpa [sourceFirst, sourceSecond] using hjoins
  · rintro ⟨first, second, hjoins⟩
    exact ⟨bottomLayerLineEquiv_withAtomFreeLine M hlt first,
      bottomLayerLineEquiv_withAtomFreeLine M hlt second,
      (bottomInitialLinkJoins_withAtomFreeLine_iff M h hunion hlt
        link first second).mpr hjoins⟩

/-- Exact edge-identity equivalence for the bottom initial-link graphs. -/
private noncomputable def bottomInitialLinkEdgeEquiv_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi) :
    M.BottomInitialLinkEdge h ≃
      M.withAtomFreeLine.BottomInitialLinkEdge hunion :=
  Equiv.subtypeEquiv (linkEquiv M) fun link ↦
    (isBottomInitialLinkEdge_withAtomFreeLine_iff M h hunion hlt link).symm

@[simp]
private theorem bottomInitialLinkEdgeEquiv_withAtomFreeLine_apply
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi)
    (edge : M.BottomInitialLinkEdge h) :
    (bottomInitialLinkEdgeEquiv_withAtomFreeLine M h hunion hlt edge).1 =
      linkEquiv M edge.1 :=
  rfl

/-- The complete bottom initial-link multigraph is carrier-exactly unchanged. -/
noncomputable def bottomInitialLinkMultigraphIso_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi) :
    FiniteUndirectedMultigraphIso
      (M.bottomInitialLinkMultigraph h)
      (M.withAtomFreeLine.bottomInitialLinkMultigraph hunion) where
  vertexEquiv := bottomLayerLineEquiv_withAtomFreeLine M hlt
  edgeEquiv := bottomInitialLinkEdgeEquiv_withAtomFreeLine M h hunion hlt
  endpoints_map edge := by
    change M.withAtomFreeLine.bottomInitialLinkEndpoints hunion
        (bottomInitialLinkEdgeEquiv_withAtomFreeLine M h hunion hlt edge) =
      Sym2.map (bottomLayerLineEquiv_withAtomFreeLine M hlt)
        (M.bottomInitialLinkEndpoints h edge)
    generalize hp : M.bottomInitialLinkEndpoints h edge = endpoints
    induction endpoints using Sym2.inductionOn with
    | _ first second =>
        rw [Sym2.map_mk]
        apply (M.withAtomFreeLine.bottomInitialLinkEndpoints_eq_iff hunion
          (bottomInitialLinkEdgeEquiv_withAtomFreeLine M h hunion hlt edge)
          (bottomLayerLineEquiv_withAtomFreeLine M hlt first)
          (bottomLayerLineEquiv_withAtomFreeLine M hlt second)).mpr
        apply (bottomInitialLinkJoins_withAtomFreeLine_iff M h hunion hlt
          edge.1 first second).mpr
        exact (M.bottomInitialLinkEndpoints_eq_iff h edge first second).mp hp

/-- Foresthood of the bottom initial-link graph transports without an
`ellLo = 1` premise. -/
theorem bottomInitialLinkGraphIsForest_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi)
    (hforest : M.BottomInitialLinkGraphIsForest h) :
    M.withAtomFreeLine.BottomInitialLinkGraphIsForest hunion :=
  (bottomInitialLinkMultigraphIso_withAtomFreeLine M h hunion hlt).isForest_iff.mp
    hforest

/-- Clause (1c) transports conditionally on the already explicit layer-cluster
bridge; the bottom initial-link graph itself is transported constructively. -/
theorem definition320ClauseC_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (hlt : M.layers.bounds.ellLo < M.layers.bounds.ellHi)
    (hagrees : M.AtomFreeSummandPreservesClusterData h hunion)
    (hclause : M.Definition320ClauseC h) :
    M.withAtomFreeLine.Definition320ClauseC hunion :=
  ⟨fun layer ↦ hagrees.clusterGraphIsForest layer (hclause.1 layer),
    bottomInitialLinkGraphIsForest_withAtomFreeLine M h hunion hlt hclause.2⟩

/-! ## The full representative predicate, still conditional -/

/-- **Full conditional Definition-3.20 representative transport.**

The target labeling is arbitrary because `IsFRepresentative` does not inspect
physical labels.  The theorem nevertheless keeps the exact target molecule,
bounds, four layer quantifiers and all source parameters.  Its name records
that `AtomFreeSummandPreservesClusterData` is an explicit premise at this
dependency level.  The strict layer-width premise is essential: in a singleton layer
the new line occurs without crossing or meeting an atom, so clause (1b) would
not transport. -/
theorem isFRepresentative_withAtomFreeLine_of_atomFreeSummandPreservesClusterData
    (parameters : Definition320Parameters) (M : LabeledMolecule)
    (hunion : M.data.withAtomFreeLine.WellFormed)
    (labels : LineLabeling M.data.withAtomFreeLine.incidence ℕ)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hagrees : M.data.AtomFreeSummandPreservesClusterData
      M.wellFormed hunion)
    (hM : IsFRepresentative parameters M) :
    IsFRepresentative parameters
      { data := M.data.withAtomFreeLine
        wellFormed := hunion
        labels := labels } := by
  rcases hM with ⟨hlo, hhi, hA, hB, hC, hD⟩
  refine ⟨hlo, hhi, ?_, ?_, ?_, ?_⟩
  · intro layer
    exact definition320ClauseAAt_withAtomFreeLine M.data parameters
      M.wellFormed hunion hlt hagrees layer (hA layer)
  · intro layer
    exact definition320ClauseBAt_withAtomFreeLine M.data M.wellFormed
      hunion hlt layer (hB layer)
  · exact definition320ClauseC_withAtomFreeLine M.data M.wellFormed
      hunion hlt hagrees hC
  · intro layer
    exact definition320ClauseDAt_withAtomFreeLine M.data M.wellFormed
      hunion hlt layer (hD layer)

end MoleculeData

namespace LabeledMolecule

open RawIncidence

/-! ## A canonically fresh physical label for the added line -/

/-- A canonical natural number strictly above every source label. -/
private def freshAtomFreeLineLabel (M : LabeledMolecule) : ℕ :=
  M.labels.labelSet.sup id + 1

private theorem freshAtomFreeLineLabel_not_mem (M : LabeledMolecule) :
    freshAtomFreeLineLabel M ∉ M.labels.labelSet := by
  intro hmem
  have hle : freshAtomFreeLineLabel M ≤ M.labels.labelSet.sup id :=
    Finset.le_sup (f := id) hmem
  simp only [freshAtomFreeLineLabel] at hle
  omega

/-- Give the unique line of the atom-free summand its fresh label. -/
private def atomFreeSummandLabeling (label : ℕ) :
    LineLabeling emptyLineIncidence ℕ where
  toEmbedding := ⟨fun _ ↦ label,
    fun first second _ ↦ emptyLineIncidence_line_subsingleton first second⟩

/-- The atom-free summand with a label fresh for the source molecule. -/
private def labeledAtomFreeSummand (M : LabeledMolecule) :
    LabeledMolecule where
  data := emptyLineData M.data.layers.bounds
  wellFormed := emptyLineData_wellFormed M.data.layers.bounds
  labels := atomFreeSummandLabeling (freshAtomFreeLineLabel M)

private theorem atomFreeSummandLabelSets_disjoint (M : LabeledMolecule) :
    Disjoint M.labels.labelSet
      (labeledAtomFreeSummand M).labels.labelSet := by
  rw [Finset.disjoint_left]
  intro label hsource hsummand
  rw [LineLabeling.mem_labelSet] at hsummand
  rcases hsummand with ⟨line, hline⟩
  change freshAtomFreeLineLabel M = label at hline
  rw [← hline] at hsource
  exact freshAtomFreeLineLabel_not_mem M hsource

/-- The canonically fresh-labeled coproduct with one atom-free non-root line. -/
def withAtomFreeFreshLine (M : LabeledMolecule) : LabeledMolecule :=
  LabeledMolecule.disjointUnion M (labeledAtomFreeSummand M) rfl
    (atomFreeSummandLabelSets_disjoint M)

/-- The labeled construction has exactly the data-level atom-free coproduct. -/
@[simp]
theorem withAtomFreeFreshLine_data (M : LabeledMolecule) :
    M.withAtomFreeFreshLine.data = M.data.withAtomFreeLine :=
  rfl

/-- Every source line retains its physical label literally. -/
@[simp]
theorem withAtomFreeFreshLine_label_inl (M : LabeledMolecule)
    (line : M.data.incidence.Line) :
    M.withAtomFreeFreshLine.labels
        (inlLine M.data.incidence
          (emptyLineData M.data.layers.bounds).incidence line) =
      M.labels line := by
  exact LabeledMolecule.disjointUnion_label_inl M
    (labeledAtomFreeSummand M) rfl
      (atomFreeSummandLabelSets_disjoint M) line

/-- The source-line naming preserves and reflects the root-line predicate. -/
theorem withAtomFreeFreshLine_isRootLine_inl_iff (M : LabeledMolecule)
    (line : M.data.incidence.Line) :
    M.withAtomFreeFreshLine.data.layers.IsRootLine
        (inlLine M.data.incidence
          (emptyLineData M.data.layers.bounds).incidence line) ↔
      M.data.layers.IsRootLine line := by
  change (MoleculeData.disjointUnionLayers M.data
      (emptyLineData M.data.layers.bounds) rfl).IsRootLine
        (inlLine M.data.incidence
          (emptyLineData M.data.layers.bounds).incidence line) ↔
      M.data.layers.IsRootLine line
  unfold LayerData.IsRootLine
  rw [MoleculeData.disjointUnionLayers_finishLayer_inl]
  rfl

/-- The newly adjoined atom-free line is not a root line. -/
theorem withAtomFreeFreshLine_not_isRootLine_inr (M : LabeledMolecule)
    (line : (emptyLineData M.data.layers.bounds).incidence.Line) :
    ¬ M.withAtomFreeFreshLine.data.layers.IsRootLine
        (inrLine M.data.incidence
          (emptyLineData M.data.layers.bounds).incidence line) := by
  change ¬ (MoleculeData.disjointUnionLayers M.data
      (emptyLineData M.data.layers.bounds) rfl).IsRootLine
        (inrLine M.data.incidence
          (emptyLineData M.data.layers.bounds).incidence line)
  unfold LayerData.IsRootLine
  rw [MoleculeData.disjointUnionLayers_finishLayer_inr]
  exact emptyLineLayers_not_isRootLine M.data.layers.bounds line

/-- The fresh atom-free line is non-root, so the literal root-label set is
unchanged by the canonical labeled coproduct. -/
theorem withAtomFreeFreshLine_rootLabelSet (M : LabeledMolecule) :
    M.withAtomFreeFreshLine.labels.rootLabelSet
        M.withAtomFreeFreshLine.data.layers =
      M.labels.rootLabelSet M.data.layers := by
  ext label
  rw [LineLabeling.mem_rootLabelSet, LineLabeling.mem_rootLabelSet]
  constructor
  · rintro ⟨line, hroot, hlabel⟩
    obtain ⟨source, rfl⟩ :=
      (RawIncidence.disjointUnionLineEquiv M.data.incidence
        (emptyLineData M.data.layers.bounds).incidence).surjective line
    cases source with
    | inl sourceLine =>
        refine ⟨sourceLine,
          (withAtomFreeFreshLine_isRootLine_inl_iff M sourceLine).mp hroot, ?_⟩
        change (LabeledMolecule.disjointUnionLabeling M
              (labeledAtomFreeSummand M)
              (atomFreeSummandLabelSets_disjoint M))
              (RawIncidence.inlLine M.data.incidence
                (labeledAtomFreeSummand M).data.incidence sourceLine) =
            label at hlabel
        rw [LabeledMolecule.disjointUnionLabeling_inl] at hlabel
        exact hlabel
    | inr sourceLine =>
        exact (withAtomFreeFreshLine_not_isRootLine_inr M sourceLine hroot).elim
  · rintro ⟨line, hroot, hlabel⟩
    refine ⟨RawIncidence.inlLine M.data.incidence
      (emptyLineData M.data.layers.bounds).incidence line, ?_, ?_⟩
    · exact (withAtomFreeFreshLine_isRootLine_inl_iff M line).mpr hroot
    · change (LabeledMolecule.disjointUnionLabeling M
          (labeledAtomFreeSummand M)
          (atomFreeSummandLabelSets_disjoint M))
          (RawIncidence.inlLine M.data.incidence
            (labeledAtomFreeSummand M).data.incidence line) = label
      rw [LabeledMolecule.disjointUnionLabeling_inl]
      exact hlabel

/-- **Conditional representative transport for the canonical labeled
coproduct.**

The strict multi-layer premise is essential, and the complete cluster-data
preservation witness remains an explicit premise of this theorem. -/
theorem isFRepresentative_withAtomFreeFreshLine_of_atomFreeSummandPreservesClusterData
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hagrees : M.data.AtomFreeSummandPreservesClusterData M.wellFormed
      M.withAtomFreeFreshLine.wellFormed)
    (hM : MoleculeData.IsFRepresentative parameters M) :
    MoleculeData.IsFRepresentative parameters M.withAtomFreeFreshLine := by
  exact MoleculeData.isFRepresentative_withAtomFreeLine_of_atomFreeSummandPreservesClusterData
    parameters M M.withAtomFreeFreshLine.wellFormed
      M.withAtomFreeFreshLine.labels hlt hagrees hM

end LabeledMolecule

end Boltzmann.Molecule
