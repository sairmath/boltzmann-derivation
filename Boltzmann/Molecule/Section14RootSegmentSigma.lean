module

public import Boltzmann.Molecule.Section14RootSegmentStar
public import Boltzmann.Molecule.Cutting.Prop122Down
public import Boltzmann.Molecule.Cutting.Prop122Three
public import Boltzmann.Molecule.Cutting.UpSigma
public import Boltzmann.Molecule.EdgeEquivOfPortKernel

/-!
# The actual root-segment split preserves the DOWN counting potential

The established E-star bijection preserves bonds plus free ends. Empty
edges are retained separately, and all original atoms are unchanged.
Thus the literal initial sigmaCount is preserved. With one fixed root and
original atom connectivity its value is minus the original recollision
number. This supplies the positive-rho 33A witness in Point 5 through the
published DOWN counting identity, without assuming a cycle survives.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical RetainedFixedTopDisintegration
open scoped BigOperators
noncomputable section

private theorem initial_boFr_count (M : RawIncidence) (path : M.LinePathWellFormed) :
    M.boFrCount Finset.univ = (M.starEdges.card : ℤ) - (M.emptyEndEdges.card : ℤ) := by
  have ports : M.livePortsIn Finset.univ = M.starEdges.biUnion M.portsOfEdge := by
    ext port
    rw [M.mem_livePortsIn, Finset.mem_biUnion, M.portForm_univ]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro notFixed
      refine ⟨M.portEdge port, ?_, (M.mem_portsOfEdge _ _).mpr rfl⟩
      apply (M.mem_starEdges _).mpr
      cases form : M.edgeForm (M.portEdge port) with
      | bond => exact Or.inl rfl
      | emptyEnd => exact Or.inr (Or.inr rfl)
      | nonemptyEnd status => cases status with
        | free => exact Or.inr (Or.inl rfl)
        | fixed => exact False.elim (notFixed form)
    · rintro ⟨edge, star, member⟩
      have attached := (M.mem_portsOfEdge edge port).mp member
      rw [attached]
      rcases (M.mem_starEdges edge).mp star with form | form | form <;> simp [form]
  have cardPorts : (M.livePortsIn Finset.univ).card = ∑ edge ∈ M.starEdges, (M.portsOfEdge edge).card := by
    rw [ports]
    apply Finset.card_biUnion
    intro first _ second _ different
    apply Finset.disjoint_left.mpr
    intro port firstMember secondMember
    exact different (((M.mem_portsOfEdge first port).mp firstMember).symm.trans
      ((M.mem_portsOfEdge second port).mp secondMember))
  have localCount (edge : M.Edge) (member : edge ∈ M.starEdges) :
      (M.portsOfEdge edge).card + (if M.edgeForm edge = .emptyEnd then 1 else 0) =
        1 + (if M.edgeForm edge = .bond then 1 else 0) := by
    rcases (M.mem_starEdges edge).mp member with bond | free | empty
    · rw [path.bondOrientation.bondsHaveTwoPorts edge bond]
      simp [bond]
    · rw [path.nonemptyEndArity edge .free free]
      simp [free]
    · rw [path.emptyEndArity edge empty]
      simp [empty]
  have emptyFilter : M.starEdges.filter (fun edge => M.edgeForm edge = .emptyEnd) = M.emptyEndEdges := by
    ext edge
    simp only [Finset.mem_filter, M.mem_starEdges, M.mem_emptyEndEdges]
    tauto
  have bondFilter : M.starEdges.filter (fun edge => M.edgeForm edge = .bond) = M.bondEdges := by
    ext edge
    simp only [Finset.mem_filter, M.mem_starEdges, M.mem_bondEdges]
    tauto
  have count := Finset.sum_congr rfl localCount
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← cardPorts] at count
  have emptySum : (∑ edge ∈ M.starEdges, if M.edgeForm edge = .emptyEnd then 1 else 0) = M.emptyEndEdges.card := by
    rw [← Finset.sum_filter, emptyFilter]
    simp
  have bondSum : (∑ edge ∈ M.starEdges, if M.edgeForm edge = .bond then 1 else 0) = M.bondEdges.card := by
    rw [← Finset.sum_filter, bondFilter]
    simp
  rw [emptySum, bondSum] at count
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at count
  have live : (M.livePortsIn Finset.univ).card = M.degreeSum Finset.univ := M.card_livePortsIn Finset.univ
  rw [live] at count
  unfold RawIncidence.boFrCount
  rw [M.bondCount_univ_eq_card_bondEdges]
  omega

private theorem empty_card (M : RawIncidence) (root : FixedTopEdge M) :
    (incidence root).emptyEndEdges.card = M.emptyEndEdges.card := by
  have notSplit (edge : M.Edge) (empty : edge ∈ M.emptyEndEdges) : ¬ SplitAt root edge := by
    intro split
    have form := (M.mem_emptyEndEdges edge).mp empty
    have bond := split.1
    rw [form] at bond
    cases bond
  symm
  apply Finset.card_bij (fun edge member => edgeNaming root (.inl ⟨edge, notSplit edge member⟩))
  · intro edge member
    apply ((incidence root).mem_emptyEndEdges _).mpr
    change (raw root).edgeForm (edgeNaming root (.inl _)) = .emptyEnd
    rw [raw_edgeForm_named]
    exact (M.mem_emptyEndEdges edge).mp member
  · intro first _ second _ equal
    exact congrArg Subtype.val (Sum.inl.inj ((edgeNaming root).injective equal))
  · intro edge member
    obtain ⟨original | ⟨original, side⟩, rfl⟩ := (edgeNaming root).surjective edge
    · have empty : original.val ∈ M.emptyEndEdges := by
        apply (M.mem_emptyEndEdges _).mpr
        have form := ((incidence root).mem_emptyEndEdges _).mp member
        change (raw root).edgeForm (edgeNaming root (.inl original)) = .emptyEnd at form
        rwa [raw_edgeForm_named] at form
      exact ⟨original.val, empty, rfl⟩
    · have form := ((incidence root).mem_emptyEndEdges _).mp member
      change (raw root).edgeForm (edgeNaming root (.inr (original, side))) = .emptyEnd at form
      rw [raw_edgeForm_named] at form
      cases side <;> cases form

/-- The actual bond split preserves the literal initial counting potential.
The proof reuses its established E-star bijection and keeps empty edges. -/
theorem incidence_sigmaCount (M : RawIncidence) (root : FixedTopEdge M)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) :
    (incidence root).sigmaCount Finset.univ = M.sigmaCount Finset.univ := by
  unfold RawIncidence.sigmaCount
  rw [initial_boFr_count (incidence root) (incidence_linePathWellFormed root path acyclic),
    initial_boFr_count M path, star_card, empty_card]
  rfl

/-- The original one-fixed-root potential is minus its original raw rho.
Together with split invariance this detects cycles broken by Point 4. -/
theorem incidence_sigmaCount_eq_neg_original_rho (M : RawIncidence) (root : FixedTopEdge M)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (connected : M.IsOvConnected Finset.univ) :
    (incidence root).sigmaCount Finset.univ = - M.recollisionNumber path.bondOrientation Finset.univ := by
  rw [incidence_sigmaCount M root path acyclic]
  have fixed : M.fixedEndEdges = {root.1.1} := by
    ext edge
    rw [M.mem_fixedEndEdges, Finset.mem_singleton]
    constructor
    · exact uniqueFixed edge
    · intro equal
      rw [equal]
      exact (M.mem_fixedEndEdges _).mp root.2
  have partition : M.starEdges.card + 1 = Fintype.card M.Edge := by
    rw [← Finset.card_singleton root.1.1, ← fixed,
      ← Finset.card_union_of_disjoint (disjoint_starEdges_fixedEndEdges M),
      starEdges_union_fixedEndEdges, RawIncidence.edgeFinset, Finset.card_univ]
  have edgeCount := M.card_edge_eq_two_mul_card_atom_add_card_line path top bottom
  have bondCount := M.card_bondEdges_add_card_line path top bottom
  have rootNonempty : M.edgeForm root.1.1 ≠ .emptyEnd := by
    rw [(M.mem_fixedEndEdges _).mp root.2]
    intro impossible
    cases impossible
  obtain ⟨port, _⟩ := (M.edge_ne_emptyEnd_iff_exists_port path root.1.1).mp rootNonempty
  have components : M.bondComponentNumber Finset.univ = 1 :=
    le_antisymm (M.bondComponentNumber_univ_le_one_of_isOvConnected path connected)
      (M.one_le_bondComponentNumber_univ ⟨M.portAtom port, Finset.mem_univ _⟩)
  have bonds : M.bondCount = M.bondEdges.card := rfl
  unfold RawIncidence.sigmaCount
  rw [initial_boFr_count M path]
  unfold RawIncidence.recollisionNumber
  rw [M.bondNumberWithin_univ, bonds, components, Finset.card_univ]
  omega

end
end Boltzmann.Molecule.Section14RootSegment
