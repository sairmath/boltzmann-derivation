module

public import Boltzmann.Molecule.Cutting.UpRunSequence
public import Boltzmann.Molecule.InitialLinkFactor
public import Boltzmann.Molecule.InitialLink
public import Boltzmann.Molecule.Layering
public import Boltzmann.Molecule.Definition73AllEdgePhaseAttachment

/-!
# Definition 9.4: normal, bad and good elementary molecules

Locked source: arXiv:2408.07818v3, Definition 9.4, printed pages 83–84, and
Definition 8.12, printed pages 71–72.

> "Suppose `M′` is formed from a full molecule `M` by an operation sequence
> (Definition 8.10) and picking one sub-case at each splitting, and `M′`
> contains only elementary molecules.  The initial link structure `L` between
> the bottom ends of `M′` are inherited from that of `M` (as the operations do
> not affect any bottom end).  Note also that in the splitting steps, by
> selecting a sub-case each time, we may have made certain extra restrictions
> to the support of `Q` in (7.6).
>   (1) The following molecules are normal: (a) Any `{2}` molecule. (b) Any
>       `{3}` molecule, except those described in (3a) below. (c) Any `{33A}`
>       molecule, except those described in (3b) below.
>   (2) The following molecules are bad: (a) Any `{4}` molecule. (b) By
>       convention, we also view any empty end as bad.
>   (3) The following molecules are good:
>       (a) Any `{3}` molecule `X = {n}` with fixed end `e1`, where either the
>           extra restriction includes one of the following conditions:
>           `|tn − tn′| ≤ ε^υ` or `|v_ei − v_ej| ≤ ε^υ` or `|x_e − x_e′| ≤ ε^{1−υ}`
>           or `|x_ei − x_ej| ≤ ε^{1−υ}`  (9.46)
>           or `(ei, ej) ∈ L`, or `(e, e′) ∈ L`.  Here in (9.46) we assume that
>           (i) `n′` is an atom in a molecule `Y` with `Y ≺cut X`, and `e′` is a
>           free end or bond at `n′`; (ii) `e` is a free end at `n` and
>           `ei ≠ ej` are two ends at `n`; (iii) if `n` is O-atom, then `e′` is
>           not serial with `e1`, and `ei` not serial with `ej`.
>       (b) Any `{33A}` molecule `X = {n1, n2}` with fixed ends `(e1, e7)`,
>           where either the extra restriction includes one of the following
>           conditions: `|x_e1 − x_e7| ≥ ε^{1−υ}` or `|v_e1 − v_e7| ≥ ε^{1−υ}` or
>           `|t_n1 − t_n2| ≥ ε^υ`  (9.47), or `ℓ[n1] ≠ ℓ[n2]`.
>       (c) Any `{33B}` molecule `X = {n1, n2}` of two C-atoms with fixed ends
>           `(e1, e7)`, where the extra restriction includes both of the
>           following conditions: `|v_ei − v_ej| ≥ ε^υ` and `|t_n1 − t_n2| ≥ ε^υ`
>           (9.48).  Here `(ei, ej)` are two different ends at the same atom.
>       (d) Any `{44}` molecule `X = {n1, n2}`, where the extra restriction
>           includes both of the following conditions: `|x_e1 − x_e7| ≤ ε^{1−υ}`
>           and `|v_e1 − v_e7| ≤ ε^{1−υ}`  (9.49).  Here `(e1, e7)` are two free
>           ends at `n1` and `n2` respectively, such that `M` becomes a `{33A}`
>           molecule after turning these two free ends into fixed ends.
>       (e) Any `{4}` molecule `X = {n}`, where either the extra restriction
>           includes one of the following conditions: `|v_ei − v_ej| ≤ ε^υ` or
>           `|x_e − x_e′| ≤ ε^{1−υ}` or `|x_ei − x_ej| ≤ ε^{1−υ}`  (9.50), or
>           `(ei, ej) ∈ L`, or `(e, e′) ∈ L`.  Here in (9.50) we assume that
>           (i) `n′` is an atom in a molecule `Y` with `Y ≺cut X`, and `e′` is a
>           free end or bond at `n′`; (ii) `e` is a free end at `n`; (iii)
>           `(ei, ej)` are two different ends at `n`, and are non-serial when `n`
>           is O-atom.
>       (f) Finally, by convention, we also view an empty end `e` as good, if
>           `(e, e′) ∈ L` for some `e′`."

## Reading

* Variables.  Definition 8.12 identifies the variable of every edge created
  by cutting with the variable of an original edge of the same maximal
  ov-segment, and the proof of Proposition 8.14 notes that all `z_e` along one
  ov-segment coincide.  On a component every port keeps its original edge
  identity, so the variable of an end or bond of `M′` at a port is read as the
  variable `z_e` of that port's original edge, and the link conditions
  `(e, e′) ∈ L` are read through the same identification: the two edges carry
  the variables of two initially linked bottom ends (Figure 44).  This is the
  only content of Definition 8.12 used here.
* "The extra restriction includes the condition" is read as: the condition
  holds throughout the support restriction of the chosen sub-case.
* `Y ≺cut X` is read on the `≺cut`-ordered component list: `Y` is one of the
  components listed before `X`.
* Clause (3a)(iii) says "`e′` is not serial with `e1`"; `e′` sits at another
  atom, so the serial condition can only concern the free end `e` at `n` and
  the fixed end `e1`, and is read that way.
* Clause (3d)'s "becomes a `{33A}` molecule after turning these two free ends
  into fixed ends" is spelled out on ports: after fixing `e1`, `e7` and cutting
  one atom as free, the other atom carries exactly two non-fixed ports and its
  fixed ends satisfy the side condition of Definition 8.11(1).
* Empty ends carry no atom and belong to no component; their classification
  (2b), (3f) is stated on edges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-! ## Thresholds and links -/

/-- The variables `z_E` and `t_M` of Definition 7.3, on all original edges. -/
abbrev Definition94Variables (d : ℕ) (M : RawIncidence) :=
  Definition73AllEdgeRealAssociatedVariables d M

/-- `ε^{1−υ}` of (9.46)–(9.49). -/
noncomputable def nearThreshold (d : ℕ) (epsilon : ℝ) : ℝ :=
  Real.rpow epsilon (1 - initialLinkUpsilon d)

/-- `ε^υ` of (9.46)–(9.48) and (9.50). -/
noncomputable def farThreshold (d : ℕ) (epsilon : ℝ) : ℝ :=
  initialLinkFarFactor d epsilon

/-- Two edges of `M′` carry initially linked variables: by Definition 8.12
the variable of an edge is the variable of an original edge of its maximal
ov-segment, and the link structure between bottom ends is inherited. -/
def LinksEdges (links : InitialLinkData M) (e e' : M.Edge) : Prop :=
  ∃ (b b' : M.Edge) (link : M.Link) (hb : M.IsBottomEnd b) (hb' : M.IsBottomEnd b'),
    links.linkEnds link = Sym2.mk ⟨b, hb⟩ ⟨b', hb'⟩ ∧
      M.SameMaximalOvSegment e b ∧ M.SameMaximalOvSegment e' b'

/-- **The data Definition 9.4 reads.**  The sub-case restriction, the
inherited initial links, the layers, the dimension and `ε`. -/
structure GoodnessContext (d : ℕ) (M : RawIncidence) where
  /-- `ε`. -/
  epsilon : ℝ
  /-- The accumulated support restriction of the chosen sub-case. -/
  restriction : Set (Definition94Variables d M)
  /-- The initial links of `M`, inherited by `M′`. -/
  links : InitialLinkData M
  /-- The layers of `M`. -/
  layers : LayerData M

namespace GoodnessContext

variable {d : ℕ} (ctx : GoodnessContext d M)

/-- `|x_e − x_e'| ≤ ε^{1−υ}` throughout the restriction. -/
def PositionsNear (e e' : M.Edge) : Prop :=
  ∀ z ∈ ctx.restriction, dist (z.1 e).1 (z.1 e').1 ≤ nearThreshold d ctx.epsilon

/-- `|x_e − x_e'| ≥ ε^{1−υ}` throughout the restriction. -/
def PositionsFar (e e' : M.Edge) : Prop :=
  ∀ z ∈ ctx.restriction, nearThreshold d ctx.epsilon ≤ dist (z.1 e).1 (z.1 e').1

/-- `|v_e − v_e'| ≤ ε^υ` throughout the restriction. -/
def VelocitiesNear (e e' : M.Edge) : Prop :=
  ∀ z ∈ ctx.restriction, dist (z.1 e).2 (z.1 e').2 ≤ farThreshold d ctx.epsilon

/-- `|v_e − v_e'| ≤ ε^{1−υ}` throughout the restriction, as in (9.49). -/
def VelocitiesNearWeak (e e' : M.Edge) : Prop :=
  ∀ z ∈ ctx.restriction, dist (z.1 e).2 (z.1 e').2 ≤ nearThreshold d ctx.epsilon

/-- `|v_e − v_e'| ≥ ε^υ` throughout the restriction. -/
def VelocitiesFar (e e' : M.Edge) : Prop :=
  ∀ z ∈ ctx.restriction, farThreshold d ctx.epsilon ≤ dist (z.1 e).2 (z.1 e').2

/-- `|v_e − v_e'| ≥ ε^{1−υ}` throughout the restriction, as in (9.47). -/
def VelocitiesFarStrong (e e' : M.Edge) : Prop :=
  ∀ z ∈ ctx.restriction, nearThreshold d ctx.epsilon ≤ dist (z.1 e).2 (z.1 e').2

/-- `|t_n − t_n'| ≤ ε^υ` throughout the restriction. -/
def TimesNear (n n' : M.Atom) : Prop :=
  ∀ z ∈ ctx.restriction, |z.2 n - z.2 n'| ≤ farThreshold d ctx.epsilon

/-- `|t_n − t_n'| ≥ ε^υ` throughout the restriction. -/
def TimesFar (n n' : M.Atom) : Prop :=
  ∀ z ∈ ctx.restriction, farThreshold d ctx.epsilon ≤ |z.2 n - z.2 n'|

end GoodnessContext

namespace CutComponent

/-! ## Ports of a component -/

/-- A port of one of the component's atoms carrying a free end. -/
def IsFreePort (X : M.CutComponent) (p : M.Port) : Prop :=
  M.portAtom p ∈ X.atoms ∧ X.portForm p = .nonemptyEnd .free

/-- A port of one of the component's atoms carrying a fixed end. -/
def IsFixedPort (X : M.CutComponent) (p : M.Port) : Prop :=
  M.portAtom p ∈ X.atoms ∧ X.portForm p = .nonemptyEnd .fixed

/-- A port of one of the component's atoms carrying an end, free or fixed. -/
def IsEndPort (X : M.CutComponent) (p : M.Port) : Prop :=
  M.portAtom p ∈ X.atoms ∧ ∃ status, X.portForm p = .nonemptyEnd status

/-- A port of one of the component's atoms carrying a free end or a bond. -/
def IsLivePort (X : M.CutComponent) (p : M.Port) : Prop :=
  M.portAtom p ∈ X.atoms ∧ X.portForm p ≠ .nonemptyEnd .fixed

/-- Two different ends at an atom, not serial when the atom is an O-atom
(clauses (3a)(ii)–(iii), (3c), (3e)(iii)). -/
def EndPairAt (X : M.CutComponent) (n : M.Atom) (ei ej : M.Port) : Prop :=
  M.portAtom ei = n ∧ M.portAtom ej = n ∧ ei ≠ ej ∧ X.IsEndPort ei ∧ X.IsEndPort ej ∧
    (M.atomKind n = .O → ¬ M.SerialPortsAt ei ej)

/-- After turning the free end `f` at `k` into a fixed end and cutting the
other atoms of the component as free, the port `p` of `k` carries a fixed end.

The fixed side is read from the actual cut `X.remainder (X.atoms.erase k)`
(Definition 8.3(2a,b)), the same remainder through which
`CutComponent.IsThirtyThreeA` decides `{33A}`. The cut breaks every affected
maximal ov-segment, so at an O-atom it also fixes the originally free serial
bottom port of a lane whose top bond met a removed atom; the former reader,
which only fixed bonds (bottom bonds at an O-atom), missed that port.
The cut, the physical Q, the constants and the near thresholds are unchanged. -/
def FixedAfterFixing (X : M.CutComponent) (k : M.Atom) (f p : M.Port) : Prop :=
  p = f ∨ (X.remainder (X.atoms.erase k)).portForm p = .nonemptyEnd .fixed

/-- After fixing `f` at `k` and cutting the other atom as free, `k` is a `{2}`
molecule in the sense of Definition 8.11(1). -/
def IsTwoAfterFixing (X : M.CutComponent) (k : M.Atom) (f : M.Port) : Prop :=
  ((M.portsAtAtom k).filter fun p => ¬ X.FixedAfterFixing k f p).card = 2 ∧
    (M.atomKind k = .C →
      (∀ p ∈ M.portsAtAtom k, X.FixedAfterFixing k f p → M.portSide p = .top) ∨
        (∀ p ∈ M.portsAtAtom k, X.FixedAfterFixing k f p → M.portSide p = .bottom)) ∧
    (M.atomKind k = .O →
      ∀ p ∈ M.portsAtAtom k, X.FixedAfterFixing k f p →
        ∀ q ∈ M.portsAtAtom k, X.FixedAfterFixing k f q → p ≠ q → ¬ M.SerialPortsAt p q)

/-- The `{44}` molecule becomes a `{33A}` molecule after turning the free
ends `e1` at `n1` and `e7` at `n2` into fixed ends: cutting one atom as free
leaves the other as a `{2}` molecule. -/
def BecomesThirtyThreeA (X : M.CutComponent) (n1 n2 : M.Atom) (e1 e7 : M.Port) : Prop :=
  X.IsTwoAfterFixing n2 e7 ∨ X.IsTwoAfterFixing n1 e1

end CutComponent

/-! ## Definition 9.4 -/

namespace GoodnessContext

variable {d : ℕ} (ctx : GoodnessContext d M)

/-- Clause (3a)(i): an atom `n′` of an earlier component `Y ≺cut X` with a
free end or bond `e′` at it. -/
def EarlierLivePort (earlier : M.CutMolecule) (n' : M.Atom) (e' : M.Port) : Prop :=
  ∃ Y ∈ earlier, n' ∈ Y.atoms ∧ M.portAtom e' = n' ∧ Y.IsLivePort e'

/-- **Definition 9.4(3a).**  A good `{3}` molecule. -/
def IsGoodThree (earlier : M.CutMolecule) (X : M.CutComponent) : Prop :=
  X.IsThree ∧ ∃ n : M.Atom, X.atoms = {n} ∧ ∃ e1 : M.Port, X.IsFixedPort e1 ∧ M.portAtom e1 = n ∧
    ((∃ n' e', EarlierLivePort earlier n' e' ∧
        (ctx.TimesNear n n' ∨
          ∃ e : M.Port, X.IsFreePort e ∧ M.portAtom e = n ∧
            (M.atomKind n = .O → ¬ M.SerialPortsAt e e1) ∧
            (ctx.PositionsNear (M.portEdge e) (M.portEdge e') ∨
              LinksEdges ctx.links (M.portEdge e) (M.portEdge e')))) ∨
      ∃ ei ej : M.Port, X.EndPairAt n ei ej ∧
        (ctx.VelocitiesNear (M.portEdge ei) (M.portEdge ej) ∨
          ctx.PositionsNear (M.portEdge ei) (M.portEdge ej) ∨
          LinksEdges ctx.links (M.portEdge ei) (M.portEdge ej)))

/-- **Definition 9.4(3b).**  A good `{33A}` molecule. -/
def IsGoodThirtyThreeA (X : M.CutComponent) : Prop :=
  X.IsThirtyThreeA ∧ ∃ n1 n2 : M.Atom, n1 ≠ n2 ∧ X.atoms = {n1, n2} ∧
    ∃ e1 e7 : M.Port, X.IsFixedPort e1 ∧ M.portAtom e1 = n1 ∧
      X.IsFixedPort e7 ∧ M.portAtom e7 = n2 ∧
      (ctx.PositionsFar (M.portEdge e1) (M.portEdge e7) ∨
        ctx.VelocitiesFarStrong (M.portEdge e1) (M.portEdge e7) ∨
        ctx.TimesFar n1 n2 ∨
        ctx.layers.atomLayer n1 ≠ ctx.layers.atomLayer n2)

/-- **Definition 9.4(3c).**  A good `{33B}` molecule. -/
def IsGoodThirtyThreeB (X : M.CutComponent) : Prop :=
  X.IsThirtyThreeB ∧ ∃ n1 n2 : M.Atom, n1 ≠ n2 ∧ X.atoms = {n1, n2} ∧
    M.atomKind n1 = .C ∧ M.atomKind n2 = .C ∧
    (∃ a ∈ X.atoms, ∃ ei ej : M.Port, X.EndPairAt a ei ej ∧
      ctx.VelocitiesFar (M.portEdge ei) (M.portEdge ej)) ∧
    ctx.TimesFar n1 n2

/-- **Definition 9.4(3d).**  A good `{44}` molecule. -/
def IsGoodFortyFour (X : M.CutComponent) : Prop :=
  X.IsFortyFour ∧ ∃ n1 n2 : M.Atom, n1 ≠ n2 ∧ X.atoms = {n1, n2} ∧
    ∃ e1 e7 : M.Port, X.IsFreePort e1 ∧ M.portAtom e1 = n1 ∧
      X.IsFreePort e7 ∧ M.portAtom e7 = n2 ∧
      X.BecomesThirtyThreeA n1 n2 e1 e7 ∧
      ctx.PositionsNear (M.portEdge e1) (M.portEdge e7) ∧
      ctx.VelocitiesNearWeak (M.portEdge e1) (M.portEdge e7)

/-- **Definition 9.4(3e).**  A good `{4}` molecule. -/
def IsGoodFour (earlier : M.CutMolecule) (X : M.CutComponent) : Prop :=
  X.IsFour ∧ ∃ n : M.Atom, X.atoms = {n} ∧
    ((∃ n' e', EarlierLivePort earlier n' e' ∧
        ∃ e : M.Port, X.IsFreePort e ∧ M.portAtom e = n ∧
          (ctx.PositionsNear (M.portEdge e) (M.portEdge e') ∨
            LinksEdges ctx.links (M.portEdge e) (M.portEdge e'))) ∨
      ∃ ei ej : M.Port, X.EndPairAt n ei ej ∧
        (ctx.VelocitiesNear (M.portEdge ei) (M.portEdge ej) ∨
          ctx.PositionsNear (M.portEdge ei) (M.portEdge ej) ∨
          LinksEdges ctx.links (M.portEdge ei) (M.portEdge ej)))

/-- **Definition 9.4(3).**  A good elementary molecule, among the components
listed before it. -/
def IsGood (earlier : M.CutMolecule) (X : M.CutComponent) : Prop :=
  ctx.IsGoodThree earlier X ∨ ctx.IsGoodThirtyThreeA X ∨ ctx.IsGoodThirtyThreeB X ∨
    ctx.IsGoodFortyFour X ∨ ctx.IsGoodFour earlier X

/-- **Definition 9.4(1).**  A normal elementary molecule. -/
def IsNormal (earlier : M.CutMolecule) (X : M.CutComponent) : Prop :=
  X.IsTwo ∨ (X.IsThree ∧ ¬ ctx.IsGoodThree earlier X) ∨
    (X.IsThirtyThreeA ∧ ¬ ctx.IsGoodThirtyThreeA X)

/-- **Definition 9.4(2a).**  A bad elementary molecule. -/
def IsBad (X : M.CutComponent) : Prop :=
  X.IsFour

/-- **Definition 9.4(2b) and (3f).**  An empty end is bad, and good when it is
initially linked. -/
def IsGoodEmptyEnd (e : M.Edge) : Prop :=
  M.edgeForm e = .emptyEnd ∧ ∃ e' : M.Edge, LinksEdges ctx.links e e'

/-- Every component of a current molecule is good, normal or bad, each read
among the components listed before it. -/
def OnlyGoodNormalBad (mol : M.CutMolecule) : Prop :=
  ∀ i : ℕ, ∀ X : M.CutComponent, mol[i]? = some X →
    ctx.IsGood (mol.take i) X ∨ ctx.IsNormal (mol.take i) X ∨ IsBad X

/-- The number of good components of a current molecule, `#good` of (9.51).
-/
noncomputable def goodCount (mol : M.CutMolecule) : ℕ := by
  classical
  exact ((List.range mol.length).filter fun i =>
    ∃ X, mol[i]? = some X ∧ ctx.IsGood (mol.take i) X).length

/-- The number of `{4}` components of a current molecule. -/
noncomputable def fourCount (mol : M.CutMolecule) : ℕ := by
  classical
  exact (mol.filter fun X => X.IsFour).length

/-- The number of empty ends of the molecule, `#ee`. -/
noncomputable def emptyEndCount (M : RawIncidence) : ℕ := by
  classical
  exact (M.edgeFinset.filter fun e => M.edgeForm e = .emptyEnd).card

/-- `#bad = #{4} + #ee` of Definition 9.4(2), as used in the proof of
Proposition 12.3. -/
noncomputable def badCount (mol : M.CutMolecule) : ℕ :=
  fourCount mol + emptyEndCount M

/-- Good elementary molecules have one of the five shapes of Definition
9.4(3). -/
theorem IsGood.isElementary {earlier : M.CutMolecule} {X : M.CutComponent}
    (h : ctx.IsGood earlier X) : X.IsElementary := by
  rcases h with h | h | h | h | h
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.1.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.1.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h.1)))
  · exact Or.inr (Or.inr (Or.inl h.1))

theorem IsNormal.isElementary {earlier : M.CutMolecule} {X : M.CutComponent}
    (h : ctx.IsNormal earlier X) : X.IsElementary := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.1.1)))

theorem IsBad.isElementary {X : M.CutComponent} (h : IsBad X) : X.IsElementary :=
  Or.inr (Or.inr (Or.inl h))

/-- A current molecule whose components are all good, normal or bad contains
only elementary molecules. -/
theorem OnlyGoodNormalBad.onlyElementary {mol : M.CutMolecule}
    (h : ctx.OnlyGoodNormalBad mol) : ∀ X ∈ mol, X.IsElementary := by
  intro X hX
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hX
  rcases h i X (List.getElem?_eq_some_iff.mpr ⟨hi, hget⟩) with hg | hn | hb
  · exact IsGood.isElementary ctx hg
  · exact IsNormal.isElementary ctx hn
  · exact IsBad.isElementary hb

end GoodnessContext

end Boltzmann.Molecule.RawIncidence
