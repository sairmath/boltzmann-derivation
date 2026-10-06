module

public import Boltzmann.Molecule.Section14SingleAtomLeafFactoryGeometry
public import Boltzmann.Estimates.Section14ActualTwoEndGaussian

/-!
# Explicit-kernel single-atom whole-{2} leaf bounds: one-sided and pinned O (node B5r, part b)

Locked arXiv:2408.07818v3, Definition 8.11(1) (printed p. 71), Proposition 9.1(1),
(9.2)--(9.4) (printed pp. 75--77), Section 14.3 (printed p. 169). A single-atom whole-{2}
leaf of a sided spine whose two fixed ends lie on one side is integrated with the one-sided
kernel

  `K = MixedFixedRootComposition.fixedSideKernel target twf (canonicalFamily twf) side d ε`

at EVERY fixed tuple. The published `section14_actual_terminal_two_end_gaussian_normal` only
produces an existentially chosen source for a terminal of an actual cut tree. Here, for an
ARBITRARY single-atom well-formed target without empty edges whose fixed ends lie on `side`:

* the fixed ends are exactly the ends on `side`;
* the signed end energy vanishes on regular contact, for every presentation family;
* `K` reads back every fixed tuple;
* for every presentation family, the allocated end-Gaussian factor (side `.bottom`, as
  published) is `K fixed`-integrable with normalized signed and absolute bounds one.

The source is evaluated directly at `K fixed` by the existing zero/Dirac one-atom
evaluations of the retained top/bottom kernels (no schedule or family change is needed).
The two-sided O {2} leaf (one top and one bottom fixed end, B4's O-site leaf with a fixed top
end) is covered for B4's pinned kernel `pinnedOKernel` by
`section14_single_atom_pinned_two_leaf_bound`: the pinned kernel is the explicit mixed-fixed
kernel of a TOP0/BOTTOM1 family at every tuple. Not claimed: the joint-law disintegration
conjunct of the published statement; leaves with three or four fixed ends.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed ActualNativeFreeSpine
open Section14FixedTopCutStepLaw Section14SingleAtomLeafFactory
open ActualOneAtomMixedOFixedSource ActualOneAtomMixedOFixedEvaluation
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance 900] Fintype.ofFinite

private theorem leaf_measurable_factor (data : MoleculeData) (tau : PositiveLayerWidth)
    (epsilon beta : ℝ) (atom : data.incidence.Atom)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) {d : ℕ} :
    Measurable (section14ThreeEndGaussianFactor (d := d) data tau epsilon beta atom .bottom p) := by
  unfold section14ThreeEndGaussianFactor
  apply Measurable.ite
  · exact ((measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage
      measurable_snd).inter ((p atom).measurableSet_definition73RegularContactStateSet epsilon)
  · fun_prop
  · exact measurable_const

private theorem leaf_factor_bounds (data : MoleculeData) (tau : PositiveLayerWidth)
    (epsilon beta : ℝ) (atom : data.incidence.Atom)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) {d : ℕ}
    (zeroEnergy : ∀ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
      (∀ other, state ∈ (p other).definition73RegularContactStateSet epsilon) →
      ((∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
        ∑ edge ∈ data.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) = 0)
    (only : ∀ other : data.incidence.Atom, other = atom)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    0 ≤ section14ThreeEndGaussianFactor data tau epsilon beta atom .bottom p state ∧
      |section14ThreeEndGaussianFactor data tau epsilon beta atom .bottom p state| ≤ 1 := by
  unfold section14ThreeEndGaussianFactor
  split_ifs with supported
  · rw [zeroEnergy state (fun other => by rw [only other]; exact supported.2),
      mul_zero, Real.exp_zero]
    constructor
    · positivity
    · rw [abs_of_nonneg (div_nonneg zero_le_one (by positivity))]
      apply (div_le_one (by positivity)).mpr
      exact le_add_of_nonneg_right (norm_nonneg _)
  · exact ⟨le_refl _, by norm_num⟩

private theorem leaf_normalize_factor_l1 {M : RawIncidence} {d : ℕ}
    (epsilon : ℝ) (positive : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (mu : Measure (Definition73AllEdgeRealAssociatedVariables d M))
    (finite : Integrable Q mu)
    (signed : |definition73AssociatedEpsilonFactor d M epsilon * ∫ state, Q state ∂mu| ≤ 1)
    (nonnegative : ∀ state, 0 ≤ Q state) :
    Integrable Q mu ∧
      |definition73AssociatedEpsilonFactor d M epsilon * ∫ state, Q state ∂mu| ≤ 1 ∧
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state| ∂mu) ≤ 1 := by
  refine ⟨finite, signed, ?_⟩
  have integralAbs : (∫ state, |Q state| ∂mu) = ∫ state, Q state ∂mu := by
    apply integral_congr_ae
    exact ae_of_all _ fun state => abs_of_nonneg (nonnegative state)
  have conversion := ofReal_integral_eq_lintegral_ofReal finite.abs
    (ae_of_all _ fun _ => abs_nonneg _)
  rw [integralAbs] at conversion
  have factor : 0 ≤ definition73AssociatedEpsilonFactor d M epsilon := (zpow_pos positive _).le
  rw [← conversion, ← ENNReal.ofReal_mul factor]
  exact ENNReal.ofReal_le_one.mpr ((le_abs_self _).trans signed)

private theorem leaf_mixed_energy_zero {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (path : M.LinePathWellFormed) (p : M.Definition73AtomBranchPresentation atom)
    (bottom : ∀ edge, M.IsBottomEnd edge ↔ edge = p.bottomEdgeAtSlot 0 ∨ edge = p.bottomEdgeAtSlot 1)
    (fixed : ∀ edge, edge ∈ M.fixedEndEdges ↔ edge = p.topEdgeAtSlot 0 ∨ edge = p.bottomEdgeAtSlot 1)
    (kind : M.atomKind atom = .O) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (contact : state ∈ p.definition73RegularContactStateSet epsilon) :
    ((∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
      ∑ edge ∈ M.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) = 0 := by
  have bottoms : M.bottomEndEdges = {p.bottomEdgeAtSlot 0, p.bottomEdgeAtSlot 1} := by
    ext edge
    simpa only [RawIncidence.IsBottomEnd, Finset.mem_insert, Finset.mem_singleton] using bottom edge
  have fixedSet : M.fixedEndEdges = {p.topEdgeAtSlot 0, p.bottomEdgeAtSlot 1} := by
    ext edge
    simpa only [Finset.mem_insert, Finset.mem_singleton] using fixed edge
  have bottomDifferent : p.bottomEdgeAtSlot 0 ≠ p.bottomEdgeAtSlot 1 :=
    fun same => (by decide : (0 : Fin 2) ≠ 1) (p.bottomEdgeAtSlot_injective path same)
  have fixedDifferent := top_zero_ne_bottom_one path p fixed
  have serial : p.outgoingPhasePair state.1 = p.incomingPhasePair state.1 := by
    simpa only [kind, definition73SerialOutput] using contact.2.2
  have first : (state.1 (p.topEdgeAtSlot 0)).2 = (state.1 (p.bottomEdgeAtSlot 0)).2 :=
    congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) serial
  rw [bottoms, fixedSet, Finset.sum_pair bottomDifferent, Finset.sum_pair fixedDifferent, first]
  ring

/-- **(b).** An arbitrary single-atom whole-{2} target without empty edges whose fixed ends
lie on side `side`: exact fixed carrier, zero signed end energy on regular contact (every
family), readback and the coefficient-one end-Gaussian bounds on the exposed one-sided kernel
`K` at every fixed tuple, for every presentation family. -/
theorem section14_single_atom_two_leaf_bound
    (target : MoleculeData) (twf : target.WellFormed)
    (noEmpty : ∀ edge : target.incidence.Edge, target.incidence.edgeForm edge ≠ .emptyEnd)
    (shape : target.incidence.PieceIsTwo Finset.univ Finset.univ)
    (atom : target.incidence.Atom) (side : Side) (sided : FixedEndsOnSide target side) :
    (∀ edge : target.incidence.Edge,
      edge ∈ target.incidence.fixedEndEdges ↔ target.incidence.IsEndOnSide side edge) ∧
    (∀ (family : target.incidence.Definition73AtomBranchPresentationFamily) (d : ℕ)
        (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d target.incidence),
      (∀ other, state ∈ (family other).definition73RegularContactStateSet epsilon) →
        ((∑ edge ∈ target.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
          ∑ edge ∈ target.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) = 0) ∧
    ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      (∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
        ∀ᵐ state ∂fixedSideKernel target twf (canonicalFamily twf) side d epsilon fixed,
          definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
      ∀ (family : target.incidence.Definition73AtomBranchPresentationFamily)
        (tau : PositiveLayerWidth) (beta : ℝ),
        let Q := section14ThreeEndGaussianFactor target tau epsilon beta atom .bottom family
        ∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
          Integrable Q (fixedSideKernel target twf (canonicalFamily twf) side d epsilon fixed) ∧
          |definition73AssociatedEpsilonFactor d target.incidence epsilon *
            ∫ state, Q state
              ∂fixedSideKernel target twf (canonicalFamily twf) side d epsilon fixed| ≤ 1 ∧
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
            (∫⁻ state, ENNReal.ofReal |Q state|
              ∂fixedSideKernel target twf (canonicalFamily twf) side d epsilon fixed) ≤ 1 := by
  classical
  have fixedIff := fixed_iff_endOnSide_of_two target twf noEmpty shape side sided
  obtain ⟨chosen, allAtoms, _atAtom⟩ := shape
  have onlyAtom (other : target.incidence.Atom) : other = atom :=
    onlyAtom_of_univ_eq_singleton allAtoms atom other
  have one : target.incidence.atomCount = 1 := by
    have cardinal : Fintype.card target.incidence.Atom = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨atom, onlyAtom⟩
    simpa only [Identity.card] using cardinal
  have energyZero : ∀ (family : target.incidence.Definition73AtomBranchPresentationFamily)
      (d : ℕ) (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d target.incidence),
      (∀ other, state ∈ (family other).definition73RegularContactStateSet epsilon) →
        ((∑ edge ∈ target.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
          ∑ edge ∈ target.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) = 0 := by
    intro family d epsilon state contact
    cases side with
    | top =>
        have fixedSet : target.incidence.fixedEndEdges = target.incidence.topEndEdges := by
          ext edge
          exact fixedIff edge
        have balance := ActualWholeEndEnergyBalance.sum_topEnd_energy_eq_sum_bottomEnd_energy
          target.incidence twf.linePathWellFormed family (fun edge => (state.1 edge).2)
          (fun other => ActualRegularLocalEnergy.local_energy_eq_of_regularContact
            (family other) epsilon state (contact other))
        rw [fixedSet, balance, sub_self]
    | bottom =>
        have fixedSet : target.incidence.fixedEndEdges = target.incidence.bottomEndEdges := by
          ext edge
          exact fixedIff edge
        rw [fixedSet, sub_self]
  refine ⟨fixedIff, energyZero, ?_⟩
  intro d _hd epsilon he
  refine ⟨fixedSideKernel_ae_readback target twf (canonicalFamily twf) side sided d epsilon, ?_⟩
  intro family tau beta Q fixed
  have bounds := leaf_factor_bounds (d := d) target tau epsilon beta atom family
    (energyZero family d epsilon) onlyAtom
  cases side with
  | top =>
      have result := ActualTwoFixedTopEvaluation.integrable_and_abs_integral_le
        (canonicalSchedule twf) twf.linePathWellFormed (canonicalFamily twf) one fixedIff epsilon
        (fun edge => fixed ⟨edge.1.1, edge.2⟩) Q
        (leaf_measurable_factor (d := d) target tau epsilon beta atom family) 1
        (fun state => (bounds state).2)
      rw [fixedSideKernel_top_eq]
      exact leaf_normalize_factor_l1 epsilon he Q _ result.1 result.2
        (fun state => (bounds state).1)
  | bottom =>
      have result := ActualTwoFixedBottomEvaluation.integrable_and_abs_integral_le
        (canonicalSchedule twf) (canonicalFamily twf) one fixedIff epsilon
        (fun edge => fixed ⟨edge.1.1, edge.2⟩) twf.linePathWellFormed Q
        (leaf_measurable_factor (d := d) target tau epsilon beta atom family) 1
        (fun state => (bounds state).2)
      have kernelRead : fixedSideKernel target twf (canonicalFamily twf) .bottom d epsilon fixed =
          retainedFixedBottomKernel (canonicalSchedule twf) (canonicalFamily twf) epsilon
            (fun edge => fixed ⟨edge.1.1, edge.2⟩) := by
        simp only [fixedSideKernel, Kernel.comap_apply]
      rw [kernelRead]
      exact leaf_normalize_factor_l1 epsilon he Q _ result.1 result.2
        (fun state => (bounds state).1)

/-- **(b), pinned O.** An arbitrary single-atom whole-{2} target without empty edges with a
fixed top end and a fixed bottom end (B4's O-site leaf with a fixed top end, the pinned branch of
`oSiteLeafKernel`): the atom is O, the signed end energy vanishes on regular contact (every
family), and B4's pinned kernel `pinnedOKernel` reads back every fixed tuple and has the
coefficient-one end-Gaussian bounds at every fixed tuple, for every presentation family. The
pinned kernel is the explicit mixed-fixed kernel (`pinnedOKernel_apply_eq_mixedFixedKernel`),
evaluated by the existing zero/Dirac O evaluation. -/
theorem section14_single_atom_pinned_two_leaf_bound
    (target : MoleculeData) (twf : target.WellFormed)
    (noEmpty : ∀ edge : target.incidence.Edge, target.incidence.edgeForm edge ≠ .emptyEnd)
    (shape : target.incidence.PieceIsTwo Finset.univ Finset.univ)
    (atom : target.incidence.Atom)
    (hasTop : ∃ edge : target.incidence.Edge,
      edge ∈ target.incidence.fixedEndEdges ∧ target.incidence.IsTopEnd edge)
    (hasBottom : ∃ edge : target.incidence.Edge,
      edge ∈ target.incidence.fixedEndEdges ∧ target.incidence.IsBottomEnd edge) :
    target.incidence.atomKind atom = .O ∧
    (∀ (family : target.incidence.Definition73AtomBranchPresentationFamily) (d : ℕ)
        (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d target.incidence),
      (∀ other, state ∈ (family other).definition73RegularContactStateSet epsilon) →
        ((∑ edge ∈ target.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
          ∑ edge ∈ target.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) = 0) ∧
    ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      (∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
        ∀ᵐ state ∂pinnedOKernel target twf d epsilon fixed,
          definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
      ∀ (family : target.incidence.Definition73AtomBranchPresentationFamily)
        (tau : PositiveLayerWidth) (beta : ℝ),
        let Q := section14ThreeEndGaussianFactor target tau epsilon beta atom .bottom family
        ∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
          Integrable Q (pinnedOKernel target twf d epsilon fixed) ∧
          |definition73AssociatedEpsilonFactor d target.incidence epsilon *
            ∫ state, Q state ∂pinnedOKernel target twf d epsilon fixed| ≤ 1 ∧
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
            (∫⁻ state, ENNReal.ofReal |Q state| ∂pinnedOKernel target twf d epsilon fixed) ≤ 1 := by
  classical
  obtain ⟨chosen, allAtoms, atChosen⟩ := shape
  have onlyAtom (other : target.incidence.Atom) : other = atom :=
    onlyAtom_of_univ_eq_singleton allAtoms atom other
  have one : target.incidence.atomCount = 1 := by
    have cardinal : Fintype.card target.incidence.Atom = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨atom, onlyAtom⟩
    simpa only [Identity.card] using cardinal
  have atomRead : (canonicalSchedule twf).atomAt (Fin.cast one.symm (0 : Fin 1)) = atom :=
    onlyAtom _
  subst atomRead
  have shapeAt : target.incidence.PieceIsTwoAt Finset.univ Finset.univ
      ((canonicalSchedule twf).atomAt (Fin.cast one.symm (0 : Fin 1))) :=
    onlyAtom chosen ▸ atChosen
  obtain ⟨topEdge, topMember, topEnd⟩ := hasTop
  obtain ⟨bottomEdge, bottomMember, bottomEnd⟩ := hasBottom
  have topForm := (target.incidence.mem_fixedEndEdges _).mp topMember
  have bottomForm := (target.incidence.mem_fixedEndEdges _).mp bottomMember
  obtain ⟨upper, upperMember, upperSide⟩ : ∃ port ∈ target.incidence.portsOfEdge topEdge,
      target.incidence.portSide port = .top := by
    rcases ((target.incidence.isTopEnd_iff _).mp topEnd).2 with empty | witness
    · rw [topForm] at empty
      cases empty
    · exact witness
  obtain ⟨lower, lowerMember, lowerSide⟩ : ∃ port ∈ target.incidence.portsOfEdge bottomEdge,
      target.incidence.portSide port = .bottom := by
    rcases ((target.incidence.isBottomEnd_iff _).mp bottomEnd).2 with empty | witness
    · rw [bottomForm] at empty
      cases empty
    · exact witness
  have upperFixed :
      target.incidence.edgeForm (target.incidence.portEdge upper) = .nonemptyEnd .fixed := by
    rw [(target.incidence.mem_portsOfEdge _ _).mp upperMember]
    exact topForm
  have lowerFixed :
      target.incidence.edgeForm (target.incidence.portEdge lower) = .nonemptyEnd .fixed := by
    rw [(target.incidence.mem_portsOfEdge _ _).mp lowerMember]
    exact bottomForm
  obtain ⟨hO, presentation, _upperRead, _lowerRead, fixedCarrier⟩ :=
    ActualMixedFixedPortPresentation.exists_presentation_of_whole_two_mixed_fixed_ports
      target.incidence twf.linePathWellFormed twf.atomsHaveTwoTopPorts twf.atomsHaveTwoBottomPorts
      _ onlyAtom shapeAt upper lower (onlyAtom _) (onlyAtom _) upperSide lowerSide upperFixed
      lowerFixed
  let base : target.incidence.Definition73AtomBranchPresentationFamily := fun other =>
    (RawIncidence.Definition73AtomBranchPresentation.nonempty target.incidence
      twf.linePathWellFormed twf.atomsHaveTwoBottomPorts other).some
  let mixedFamily : target.incidence.Definition73AtomBranchPresentationFamily :=
    Function.update base ((canonicalSchedule twf).atomAt (Fin.cast one.symm (0 : Fin 1)))
      presentation
  have atActual :
      mixedFamily ((canonicalSchedule twf).atomAt (Fin.cast one.symm (0 : Fin 1))) =
        presentation :=
    Function.update_self _ presentation base
  have fixed_shape : ∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
      edge = (mixedFamily ((canonicalSchedule twf).atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
      edge = (mixedFamily ((canonicalSchedule twf).atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1 := by
    intro edge
    rw [atActual]
    exact fixedCarrier edge
  have bottom_shape : ∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
      edge = (mixedFamily ((canonicalSchedule twf).atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (mixedFamily ((canonicalSchedule twf).atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1 :=
    fun edge => OrientedTwoAtomCutCarriers.single_atom_bottom_shape twf.linePathWellFormed
      twf.parentAcyclic _ onlyAtom noEmpty (mixedFamily _) edge
  have energyZero : ∀ (family : target.incidence.Definition73AtomBranchPresentationFamily)
      (d : ℕ) (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d target.incidence),
      (∀ other, state ∈ (family other).definition73RegularContactStateSet epsilon) →
        ((∑ edge ∈ target.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
          ∑ edge ∈ target.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) = 0 := by
    intro family d epsilon state contact
    have mixedContact := (allRegular_iff_of_presentations twf.linePathWellFormed family
      mixedFamily epsilon state).mp contact
    exact leaf_mixed_energy_zero twf.linePathWellFormed (mixedFamily _) bottom_shape fixed_shape
      hO epsilon state (mixedContact _)
  refine ⟨hO, energyZero, ?_⟩
  intro d _hd epsilon he
  have kernelEq (fixed : Definition73FixedPhaseConfiguration d target.incidence) :
      pinnedOKernel target twf d epsilon fixed =
        mixedFixedKernel (canonicalSchedule twf) twf.linePathWellFormed mixedFamily one
          bottom_shape fixed_shape epsilon fixed :=
    pinnedOKernel_apply_eq_mixedFixedKernel target twf (canonicalSchedule twf) mixedFamily one
      bottom_shape fixed_shape d epsilon fixed
  refine ⟨?_, ?_⟩
  · intro fixed
    rw [kernelEq fixed]
    exact ActualOneAtomMixedOFixedReadback.mixedFixedKernel_ae_readback (canonicalSchedule twf)
      twf.linePathWellFormed mixedFamily one bottom_shape fixed_shape hO epsilon fixed
  · intro family tau beta Q fixed
    have bounds := leaf_factor_bounds (d := d) target tau epsilon beta _ family
      (energyZero family d epsilon) onlyAtom
    have result := integrable_and_abs_integral_le (canonicalSchedule twf) twf.linePathWellFormed
      mixedFamily one bottom_shape fixed_shape hO epsilon fixed Q
      (leaf_measurable_factor (d := d) target tau epsilon beta _ family) 1
      (fun state => (bounds state).2)
    rw [kernelEq fixed]
    exact leaf_normalize_factor_l1 epsilon he Q _ result.1 result.2
      (fun state => (bounds state).1)

end
end Boltzmann.HardSphere
