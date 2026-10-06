module

public import Boltzmann.Molecule.Cutting.Proposition1210MarkedUnionRealization
public import Boltzmann.Molecule.ActualSplitDeletionForest
public import Boltzmann.Molecule.RecollisionMultigraph
public import Boltzmann.Combinatorics.MultigraphIsoComponentSubgraphs

/-!
# Literal bond identities of the actual marked-union free cut

The native free output has new atom and edge names.  We decode every output
bond to its *literal original edge* and prove that the decoded endpoints are
the original endpoints.  Conversely, every original bond whose endpoints
are selected has that actual free-side copy.  This yields an isomorphism of
induced finite **multigraphs**, not merely of their simple connectivity
graphs.  Circuit rank and cyclic components can then be transported without
discarding parallel bonds.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Boltzmann.Combinatorics

noncomputable section
attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (wf : data.WellFormed)
  (A : Finset data.incidence.Atom) {J : Type*}
  (X : J → Finset data.incidence.Atom)

private abbrev markedY : Finset data.incidence.Atom :=
  data.incidence.p1211MarkedUnion A X

private abbrev markedF : RawIncidence :=
  (data.p1211MarkedFreeOutput wf A X).incidence

private abbrev markedWF :
    (data.p1211MarkedFreeOutput wf A X).WellFormed :=
  data.p1211MarkedFreeOutput_wellFormed wf A X

private abbrev markedOrientation :
    (markedF data wf A X).BondOrientationWellFormed :=
  (markedWF data wf A X).bondOrientation

/-- The actual decoder gives an equivalence of the two selected atom
carriers.  The source subset condition is used only for the inverse. -/
def p1211MarkedCutAtomEquiv
    (S : Finset data.incidence.Atom)
    (hS : S ⊆ markedY data A X) :
    (markedF data wf A X).AtomIn (data.p1211MarkedCutLift wf A X S) ≃
      data.incidence.AtomIn S where
  toFun a :=
    ⟨(data.toyCutOutputAtoms wf (markedY data A X) true a.1).1,
      (data.mem_p1211MarkedCutLift wf A X S a.1).mp a.2⟩
  invFun a := by
    let source : {a : data.incidence.Atom // decide (a ∈ markedY data A X) = true} :=
      ⟨a.1, (decide_eq_true_iff).mpr (hS a.2)⟩
    let target := (data.toyCutOutputAtoms wf (markedY data A X) true).symm source
    refine ⟨target, ?_⟩
    apply (data.mem_p1211MarkedCutLift wf A X S target).mpr
    change ((data.toyCutOutputAtoms wf (markedY data A X) true)
      ((data.toyCutOutputAtoms wf (markedY data A X) true).symm source)).1 ∈ S
    rw [Equiv.apply_symm_apply]
    exact a.2
  left_inv a := by
    apply Subtype.ext
    apply (data.toyCutOutputAtoms wf (markedY data A X) true).injective
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]
  right_inv a := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]

@[simp] theorem p1211MarkedCutAtomEquiv_decode
    (S : Finset data.incidence.Atom) (hS : S ⊆ markedY data A X)
    (a : (markedF data wf A X).AtomIn
      (data.p1211MarkedCutLift wf A X S)) :
    (data.p1211MarkedCutAtomEquiv wf A X S hS a).1 =
      (data.toyCutOutputAtoms wf (markedY data A X) true a.1).1 := rfl

/-- Decoding a target bond through the *actual cut copy* retains its source
bond form.  A crossing copy is a free end and therefore cannot occur here. -/
private theorem p1211MarkedCut_originalBondForm
    (bond : (markedF data wf A X).BondEdge) :
    data.incidence.edgeForm
      (data.toyCutOutputEdgeOriginal wf (markedY data A X) true bond.1) =
        .bond := by
  let M := data.incidence
  let Y := markedY data A X
  have hb := bond.2
  rw [M.toyCutOutput_edgeForm, M.toyCutRaw_edgeForm] at hb
  unfold toyCutOutputEdgeOriginal
  split at hb
  · cases hb
  · exact hb

/-- The original edge of an actual output bond is incident, on the same
physical sides, to the decoded output parent and child.  Both ends refer
to the same original edge identity, so parallel bonds stay distinct. -/
private theorem p1211MarkedCut_parentVia_original
    (bond : (markedF data wf A X).BondEdge) :
    data.incidence.ParentVia
      (data.toyCutOutputEdgeOriginal wf (markedY data A X) true bond.1)
      (data.toyCutOutputAtoms wf (markedY data A X) true
        ((markedOrientation data wf A X).parentAtom bond)).1
      (data.toyCutOutputAtoms wf (markedY data A X) true
        ((markedOrientation data wf A X).childAtom bond)).1 := by
  let M := data.incidence
  let F := markedF data wf A X
  let Y := markedY data A X
  let hF := markedOrientation data wf A X
  have via := hF.parentVia_endpoints bond
  obtain ⟨p, hpAtom, hpSide, hpEdge⟩ :=
    (F.edgeAtAtomOnSide_iff (hF.parentAtom bond) .bottom bond.1).mp via.2.1
  obtain ⟨q, hqAtom, hqSide, hqEdge⟩ :=
    (F.edgeAtAtomOnSide_iff (hF.childAtom bond) .top bond.1).mp via.2.2
  have rp := data.toyCutOutput_port_incidence wf Y true p
  have rq := data.toyCutOutput_port_incidence wf Y true q
  refine ⟨data.p1211MarkedCut_originalBondForm wf A X bond, ?_, ?_⟩
  · apply (M.edgeAtAtomOnSide_iff _ _ _).mpr
    refine ⟨(data.toyCutOutputPorts wf Y true p).1, ?_, ?_, ?_⟩
    · exact rp.1.symm.trans
        (congrArg (fun a => (data.toyCutOutputAtoms wf Y true a).1) hpAtom)
    · exact rp.2.1.symm.trans hpSide
    · exact rp.2.2.symm.trans
        (congrArg (data.toyCutOutputEdgeOriginal wf Y true) hpEdge)
  · apply (M.edgeAtAtomOnSide_iff _ _ _).mpr
    refine ⟨(data.toyCutOutputPorts wf Y true q).1, ?_, ?_, ?_⟩
    · exact rq.1.symm.trans
        (congrArg (fun a => (data.toyCutOutputAtoms wf Y true a).1) hqAtom)
    · exact rq.2.1.symm.trans hqSide
    · exact rq.2.2.symm.trans
        (congrArg (data.toyCutOutputEdgeOriginal wf Y true) hqEdge)

/-- Literal original bond identity, with form certificate extracted from
the actual free-side edge. -/
def p1211MarkedCutBondOriginal
    (bond : (markedF data wf A X).BondEdge) : data.incidence.BondEdge :=
  ⟨data.toyCutOutputEdgeOriginal wf (markedY data A X) true bond.1,
    data.p1211MarkedCut_originalBondForm wf A X bond⟩

theorem p1211MarkedCutBondOriginal_parent
    (bond : (markedF data wf A X).BondEdge) :
    (data.toyCutOutputAtoms wf (markedY data A X) true
      ((markedOrientation data wf A X).parentAtom bond)).1 =
      wf.bondOrientation.parentAtom
        (data.p1211MarkedCutBondOriginal wf A X bond) :=
  wf.bondOrientation.eq_parentAtom_of_parentVia
    (data.p1211MarkedCut_parentVia_original wf A X bond)

theorem p1211MarkedCutBondOriginal_child
    (bond : (markedF data wf A X).BondEdge) :
    (data.toyCutOutputAtoms wf (markedY data A X) true
      ((markedOrientation data wf A X).childAtom bond)).1 =
      wf.bondOrientation.childAtom
        (data.p1211MarkedCutBondOriginal wf A X bond) :=
  wf.bondOrientation.eq_childAtom_of_parentVia
    (data.p1211MarkedCut_parentVia_original wf A X bond)

/-- On each induced atom set, decoding is an *injective map of actual bond
identities* with both endpoints preserved.  The reverse map is constructed
below; this direction already suffices for forest preservation. -/
def p1211MarkedCutBondInEmbedding
    (S : Finset data.incidence.Atom)
    (_hS : S ⊆ markedY data A X) :
    (markedF data wf A X).BondIn (markedOrientation data wf A X)
      (data.p1211MarkedCutLift wf A X S) ↪
        data.incidence.BondIn wf.bondOrientation S where
  toFun bond := ⟨data.p1211MarkedCutBondOriginal wf A X bond.1, by
    have hEnds := ((markedF data wf A X).mem_bondsWithin
      (markedOrientation data wf A X)
      (data.p1211MarkedCutLift wf A X S) bond.1).mp bond.2
    rw [data.incidence.mem_bondsWithin]
    constructor
    · rw [← data.p1211MarkedCutBondOriginal_parent wf A X bond.1]
      exact (data.mem_p1211MarkedCutLift wf A X S _).mp hEnds.1
    · rw [← data.p1211MarkedCutBondOriginal_child wf A X bond.1]
      exact (data.mem_p1211MarkedCutLift wf A X S _).mp hEnds.2⟩
  inj' first second equal := by
    apply Subtype.ext
    apply Subtype.ext
    exact Boltzmann.Molecule.ActualSplitDeletionForest.edgeOriginal_injective
      data wf (markedY data A X) true
        (congrArg (fun bond : data.incidence.BondIn wf.bondOrientation S =>
          bond.1.1) equal)

/-- The same decoder preserves and reflects source adjacency on every
selected subset.  This quotient equivalence counts isolated atoms too. -/
def p1211MarkedCut_bondGraphIso
    (S : Finset data.incidence.Atom)
    (hS : S ⊆ markedY data A X) :
    (markedF data wf A X).bondSimpleGraph
        (data.p1211MarkedCutLift wf A X S) ≃g
      data.incidence.bondSimpleGraph S where
  toEquiv := data.p1211MarkedCutAtomEquiv wf A X S hS
  map_rel_iff' := by
    intro a b
    rw [RawIncidence.bondSimpleGraph_adj, RawIncidence.bondSimpleGraph_adj,
      (data.p1211MarkedCutAtomEquiv wf A X S hS).injective.ne_iff]
    symm
    change (a ≠ b ∧
      ((markedF data wf A X).Parent a.1 b.1 ∨
        (markedF data wf A X).Parent b.1 a.1)) ↔
      (a ≠ b ∧
        (data.incidence.Parent
          (data.toyCutOutputAtoms wf (markedY data A X) true a.1).1
          (data.toyCutOutputAtoms wf (markedY data A X) true b.1).1 ∨
         data.incidence.Parent
          (data.toyCutOutputAtoms wf (markedY data A X) true b.1).1
          (data.toyCutOutputAtoms wf (markedY data A X) true a.1).1))
    rw [data.toyCutOutput_parent wf (markedY data A X) true a.1 b.1,
      data.toyCutOutput_parent wf (markedY data A X) true b.1 a.1]

/-- The full induced-component quotient is transported through the actual
cut's parent graph; the edge embedding above keeps its multiplicity data. -/
def p1211MarkedCut_componentEquiv
    (S : Finset data.incidence.Atom)
    (hS : S ⊆ markedY data A X) :
    (markedF data wf A X).BondComponent
        (data.p1211MarkedCutLift wf A X S) ≃
      data.incidence.BondComponent S :=
  Quotient.congr (data.p1211MarkedCut_bondGraphIso wf A X S hS).toEquiv (by
    intro a b
    change (markedF data wf A X).SameBondComponentWithin
        (data.p1211MarkedCutLift wf A X S) a b ↔
      data.incidence.SameBondComponentWithin S
        ((data.p1211MarkedCut_bondGraphIso wf A X S hS).toEquiv a)
        ((data.p1211MarkedCut_bondGraphIso wf A X S hS).toEquiv b)
    rw [← (markedF data wf A X).bondSimpleGraph_reachable_iff,
      ← data.incidence.bondSimpleGraph_reachable_iff]
    exact (SimpleGraph.Iso.reachable_iff
      (φ := data.p1211MarkedCut_bondGraphIso wf A X S hS)).symm)

/-- Every target bond on `lift S` is a different original bond on `S`,
while atoms and components are in bijection.  Consequently its exact
circuit rank is at most the original induced circuit rank. -/
theorem p1211MarkedCut_recollisionNumber_le
    (S : Finset data.incidence.Atom)
    (hS : S ⊆ markedY data A X) :
    (markedF data wf A X).recollisionNumber
        (markedOrientation data wf A X)
        (data.p1211MarkedCutLift wf A X S) ≤
      data.incidence.recollisionNumber wf.bondOrientation S := by
  let F := markedF data wf A X
  let T := data.p1211MarkedCutLift wf A X S
  let hF := markedOrientation data wf A X
  have atoms : T.card = S.card := by
    rw [← F.card_atomIn, ← data.incidence.card_atomIn]
    exact Fintype.card_congr (data.p1211MarkedCutAtomEquiv wf A X S hS)
  have components : F.bondComponentNumber T =
      data.incidence.bondComponentNumber S := by
    unfold RawIncidence.bondComponentNumber
    exact Fintype.card_congr (data.p1211MarkedCut_componentEquiv wf A X S hS)
  have bonds : F.bondNumberWithin hF T ≤
      data.incidence.bondNumberWithin wf.bondOrientation S := by
    rw [← F.card_bondIn, ← data.incidence.card_bondIn]
    exact Fintype.card_le_of_injective
      (data.p1211MarkedCutBondInEmbedding wf A X S hS)
      (data.p1211MarkedCutBondInEmbedding wf A X S hS).injective
  change (F.bondNumberWithin hF T : ℤ) - (T.card : ℤ) +
      (F.bondComponentNumber T : ℤ) ≤
    (data.incidence.bondNumberWithin wf.bondOrientation S : ℤ) - (S.card : ℤ) +
      (data.incidence.bondComponentNumber S : ℤ)
  rw [atoms, components]
  omega

/-- The source forest on a selected `U` is a forest in the actual free
output.  This includes the exclusion of parallel bonds and loops because
the comparison counts literal bond identities. -/
theorem p1211MarkedCut_forest
    (U : Finset data.incidence.Atom)
    (hU : U ⊆ markedY data A X)
    (forest : data.incidence.IsForestIn wf.bondOrientation U) :
    (markedF data wf A X).IsForestIn (markedOrientation data wf A X)
      (data.p1211MarkedCutLift wf A X U) := by
  have hle := data.p1211MarkedCut_recollisionNumber_le wf A X U hU
  have hnonneg := (markedF data wf A X).recollisionNumber_nonneg
    (markedOrientation data wf A X) (data.p1211MarkedCutLift wf A X U)
  unfold RawIncidence.IsForestIn at forest ⊢
  omega


/-- Every original bond internal to a marked subset has its same-side copy
in the *actual* free output.  The proof names both source ports and lifts
them through the native output-port equivalence; it does not recover an
edge merely from a simple-graph adjacency claim. -/
theorem p1211MarkedCutBondInEmbedding_surjective
    (S : Finset data.incidence.Atom)
    (hS : S ⊆ markedY data A X) :
    Function.Surjective (data.p1211MarkedCutBondInEmbedding wf A X S hS) := by
  let M := data.incidence
  let F := markedF data wf A X
  let Y := markedY data A X
  let hM := wf.bondOrientation
  let hF := markedOrientation data wf A X
  let T := data.p1211MarkedCutLift wf A X S
  let ports := data.toyCutOutputPorts wf Y true
  let atoms := data.toyCutOutputAtoms wf Y true
  intro bond
  have ends := (M.mem_bondsWithin hM S bond.1).mp bond.2
  have via := hM.parentVia_endpoints bond.1
  obtain ⟨p, hpAtom, hpSide, hpEdge⟩ :=
    (M.edgeAtAtomOnSide_iff _ _ _).mp via.2.1
  obtain ⟨q, hqAtom, hqSide, hqEdge⟩ :=
    (M.edgeAtAtomOnSide_iff _ _ _).mp via.2.2
  let p' : F.Port := ports.symm ⟨p, by
    rw [hpAtom]
    exact (decide_eq_true_iff).mpr (hS ends.1)⟩
  let q' : F.Port := ports.symm ⟨q, by
    rw [hqAtom]
    exact (decide_eq_true_iff).mpr (hS ends.2)⟩
  have hpd : (ports p').1 = p :=
    congrArg Subtype.val (ports.apply_symm_apply _)
  have hqd : (ports q').1 = q :=
    congrArg Subtype.val (ports.apply_symm_apply _)
  have rp := data.toyCutOutput_port_incidence wf Y true p'
  have rq := data.toyCutOutput_port_incidence wf Y true q'
  have hpSide' : F.portSide p' = .bottom :=
    rp.2.1.trans ((congrArg M.portSide hpd).trans hpSide)
  have hqSide' : F.portSide q' = .top :=
    rq.2.1.trans ((congrArg M.portSide hqd).trans hqSide)
  have hpInc : F.EdgeAtAtomOnSide (F.portAtom p') .bottom (F.portEdge p') :=
    (F.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p', rfl, hpSide', rfl⟩
  have hpq : F.portEdge p' = F.portEdge q' := by
    apply (data.toyCutOutput_portEdge_eq_iff wf Y true p' q').mpr
    exact (congrArg M.portEdge hpd).trans
      ((hpEdge.trans hqEdge.symm).trans (congrArg M.portEdge hqd).symm)
  have hqInc : F.EdgeAtAtomOnSide (F.portAtom q') .top (F.portEdge p') :=
    (F.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q', rfl, hqSide', hpq.symm⟩
  have viaF : F.ParentVia (F.portEdge p') (F.portAtom p') (F.portAtom q') :=
    F.parentVia_of_edgeAtAtomOnSide
      (markedWF data wf A X).linePathWellFormed hpInc hqInc
  let cutBond : F.BondEdge := ⟨F.portEdge p', viaF.1⟩
  have decodedP : (atoms (F.portAtom p')).1 = hM.parentAtom bond.1 :=
    rp.1.trans ((congrArg M.portAtom hpd).trans hpAtom)
  have decodedQ : (atoms (F.portAtom q')).1 = hM.childAtom bond.1 :=
    rq.1.trans ((congrArg M.portAtom hqd).trans hqAtom)
  have hpIn : hF.parentAtom cutBond ∈ T := by
    rw [← hF.eq_parentAtom_of_parentVia viaF]
    apply (data.mem_p1211MarkedCutLift wf A X S _).mpr
    rw [decodedP]
    exact ends.1
  have hqIn : hF.childAtom cutBond ∈ T := by
    rw [← hF.eq_childAtom_of_parentVia viaF]
    apply (data.mem_p1211MarkedCutLift wf A X S _).mpr
    rw [decodedQ]
    exact ends.2
  have inT : cutBond ∈ F.bondsWithin hF T :=
    (F.mem_bondsWithin hF T cutBond).mpr ⟨hpIn, hqIn⟩
  let lifted : F.BondIn hF T := ⟨cutBond, inT⟩
  refine ⟨lifted, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact rp.2.2.trans ((congrArg M.portEdge hpd).trans hpEdge)

/-- Exact multigraph edge equivalence.  Its forward map is the literal
original-edge decoder and its inverse is the actual retained edge copy. -/
def p1211MarkedCutBondInEquiv
    (S : Finset data.incidence.Atom)
    (hS : S ⊆ markedY data A X) :
    (markedF data wf A X).BondIn (markedOrientation data wf A X)
        (data.p1211MarkedCutLift wf A X S) ≃
      data.incidence.BondIn wf.bondOrientation S :=
  Equiv.ofBijective (data.p1211MarkedCutBondInEmbedding wf A X S hS)
    ⟨(data.p1211MarkedCutBondInEmbedding wf A X S hS).injective,
      data.p1211MarkedCutBondInEmbedding_surjective wf A X S hS⟩

/-- The actual free cut induces exactly the original bond **multigraph**
on every selected subset of the marked union, with edge identities intact. -/
def p1211MarkedCut_inducedBondMultigraphIso
    (S : Finset data.incidence.Atom)
    (hS : S ⊆ markedY data A X) :
    FiniteUndirectedMultigraphIso
      ((markedF data wf A X).inducedBondMultigraph
        (markedOrientation data wf A X)
        (data.p1211MarkedCutLift wf A X S))
      (data.incidence.inducedBondMultigraph wf.bondOrientation S) where
  vertexEquiv := data.p1211MarkedCutAtomEquiv wf A X S hS
  edgeEquiv := data.p1211MarkedCutBondInEquiv wf A X S hS
  endpoints_map := by
    intro bond
    change Sym2.mk _ _ = Sym2.map
      (data.p1211MarkedCutAtomEquiv wf A X S hS) (Sym2.mk _ _)
    rw [Sym2.map_mk]
    apply congrArg₂ Sym2.mk
    · apply Subtype.ext
      exact (data.p1211MarkedCutBondOriginal_parent wf A X bond.1).symm
    · apply Subtype.ext
      exact (data.p1211MarkedCutBondOriginal_child wf A X bond.1).symm

/-- Exact circuit rank, retaining parallel edges, for every actual marked
subset. -/
theorem p1211MarkedCut_recollisionNumber_eq
    (S : Finset data.incidence.Atom)
    (hS : S ⊆ markedY data A X) :
    (markedF data wf A X).recollisionNumber
        (markedOrientation data wf A X)
        (data.p1211MarkedCutLift wf A X S) =
      data.incidence.recollisionNumber wf.bondOrientation S := by
  rw [← (markedF data wf A X).inducedBondMultigraph_circuitRank_eq_recollisionNumber,
    ← data.incidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber]
  exact (data.p1211MarkedCut_inducedBondMultigraphIso wf A X S hS).circuitRank_eq

/-- The quotient map carries the component of a selected actual output atom
to the component of its decoded source atom. -/
@[simp] theorem p1211MarkedCut_componentEquiv_atom
    (S : Finset data.incidence.Atom)
    (hS : S ⊆ markedY data A X)
    (a : (markedF data wf A X).AtomIn
      (data.p1211MarkedCutLift wf A X S)) :
    data.p1211MarkedCut_componentEquiv wf A X S hS
      ((markedF data wf A X).atomBondComponent
        (data.p1211MarkedCutLift wf A X S) a) =
      data.incidence.atomBondComponent S
        (data.p1211MarkedCutAtomEquiv wf A X S hS a) := rfl

/-- The actual cut lift of a source induced component is the entire
corresponding actual output component, including isolated vertices. -/
theorem p1211MarkedCut_lift_componentOfClass
    (S : Finset data.incidence.Atom)
    (hS : S ⊆ markedY data A X)
    (component : (markedF data wf A X).BondComponent
      (data.p1211MarkedCutLift wf A X S)) :
    data.p1211MarkedCutLift wf A X
      (data.incidence.componentOfClass S
        (data.p1211MarkedCut_componentEquiv wf A X S hS component)) =
      (markedF data wf A X).componentOfClass
        (data.p1211MarkedCutLift wf A X S) component := by
  let F := markedF data wf A X
  let M := data.incidence
  let T := data.p1211MarkedCutLift wf A X S
  let atoms := data.toyCutOutputAtoms wf (markedY data A X) true
  let ae := data.p1211MarkedCutAtomEquiv wf A X S hS
  let ce := data.p1211MarkedCut_componentEquiv wf A X S hS
  ext a
  rw [data.mem_p1211MarkedCutLift,
    M.mem_componentOfClass, F.mem_componentOfClass]
  constructor
  · rintro ⟨haS, hclass⟩
    have haT : a ∈ T :=
      (data.mem_p1211MarkedCutLift wf A X S a).mpr haS
    refine ⟨haT, ce.injective ?_⟩
    have sameAtom : ae ⟨a, haT⟩ = ⟨(atoms a).1, haS⟩ :=
      Subtype.ext rfl
    rw [data.p1211MarkedCut_componentEquiv_atom wf A X S hS,
      sameAtom]
    exact hclass
  · rintro ⟨haT, hclass⟩
    have haS : (atoms a).1 ∈ S :=
      (data.mem_p1211MarkedCutLift wf A X S a).mp haT
    refine ⟨haS, ?_⟩
    have mapped := congrArg ce hclass
    have sameAtom : ae ⟨a, haT⟩ = ⟨(atoms a).1, haS⟩ :=
      Subtype.ext rfl
    rw [data.p1211MarkedCut_componentEquiv_atom wf A X S hS,
      sameAtom] at mapped
    exact mapped

/-- Cyclicity of each *actual* lower component is exactly that of the
corresponding original induced component. -/
theorem p1211MarkedCut_component_isCyclic_iff
    (S : Finset data.incidence.Atom)
    (hS : S ⊆ markedY data A X)
    (component : (markedF data wf A X).BondComponent
      (data.p1211MarkedCutLift wf A X S)) :
    (markedF data wf A X).IsCyclic (markedOrientation data wf A X)
        ((markedF data wf A X).componentOfClass
          (data.p1211MarkedCutLift wf A X S) component) ↔
      data.incidence.IsCyclic wf.bondOrientation
        (data.incidence.componentOfClass S
          (data.p1211MarkedCut_componentEquiv wf A X S hS component)) := by
  have subset : data.incidence.componentOfClass S
      (data.p1211MarkedCut_componentEquiv wf A X S hS component) ⊆
        markedY data A X :=
    (data.incidence.componentOfClass_subset S _).trans hS
  change 0 < (markedF data wf A X).recollisionNumber
      (markedOrientation data wf A X)
      ((markedF data wf A X).componentOfClass
        (data.p1211MarkedCutLift wf A X S) component) ↔
    0 < data.incidence.recollisionNumber wf.bondOrientation
      (data.incidence.componentOfClass S
        (data.p1211MarkedCut_componentEquiv wf A X S hS component))
  rw [← data.p1211MarkedCut_lift_componentOfClass wf A X S hS component,
    data.p1211MarkedCut_recollisionNumber_eq wf A X _ subset]

/-- Literal-bond multigraph transport gives the exact number of cyclic
components on the lower side of the actual marked-union free output. -/
theorem p1211MarkedCut_cyclicComponentNumber_eq
    (D : Finset data.incidence.Atom)
    (hD : D ⊆ markedY data A X) :
    (markedF data wf A X).cyclicComponentNumber
        (markedOrientation data wf A X)
        (data.p1211MarkedCutLift wf A X D) =
      data.incidence.cyclicComponentNumber wf.bondOrientation D := by
  let F := markedF data wf A X
  let T := data.p1211MarkedCutLift wf A X D
  let ce := data.p1211MarkedCut_componentEquiv wf A X D hD
  have equiv :
      {component : F.BondComponent T //
        F.IsCyclic (markedOrientation data wf A X)
          (F.componentOfClass T component)} ≃
      {component : data.incidence.BondComponent D //
        data.incidence.IsCyclic wf.bondOrientation
          (data.incidence.componentOfClass D component)} :=
    Equiv.subtypeEquiv ce fun component =>
      data.p1211MarkedCut_component_isCyclic_iff wf A X D hD component
  simpa only [RawIncidence.cyclicComponentNumber, Fintype.card_subtype]
    using Fintype.card_congr equiv

/-- Ready-to-use specialization to Proposition 12.11's actual thin-layer
upper and lower sets.  The upper forest comes from the existing printed
thin-layer lemma; lower cyclic counting is transported by the literal bond
equivalence.  There is no target forest or cyclic-count premise. -/
theorem p1211MarkedCut_actual_thin_bond_transport
    (Rf : data.layers.Refinement) (gamma : ℕ)
    (hwf : Rf.WellFormed wf.bondOrientation gamma)
    (A : Finset data.incidence.Atom) {J : Type*}
    (X : J → Finset data.incidence.Atom)
    (zetaBot zeta zetaPlus : ThinLayer data.layers.bounds) :
    let Y := data.incidence.p1211MarkedUnion A X
    let U := Y ∩ Rf.atomsAtThin zetaPlus
    let D := Y ∩ Rf.atomsThinIcc zetaBot zeta
    let F := (data.p1211MarkedFreeOutput wf A X).incidence
    F.IsForestIn (data.p1211MarkedFreeOutput_wellFormed wf A X).bondOrientation
        (data.p1211MarkedCutLift wf A X U) ∧
      F.cyclicComponentNumber
          (data.p1211MarkedFreeOutput_wellFormed wf A X).bondOrientation
          (data.p1211MarkedCutLift wf A X D) =
        data.incidence.cyclicComponentNumber wf.bondOrientation D := by
  dsimp only
  constructor
  · apply data.p1211MarkedCut_forest wf A X
    · exact Finset.inter_subset_left
    · exact data.incidence.p1211_yUp_isForest Rf wf.bondOrientation
        gamma hwf (data.incidence.p1211MarkedUnion A X) zetaPlus
  · exact data.p1211MarkedCut_cyclicComponentNumber_eq wf A X _
      Finset.inter_subset_left


end
end Boltzmann.Molecule.MoleculeData
