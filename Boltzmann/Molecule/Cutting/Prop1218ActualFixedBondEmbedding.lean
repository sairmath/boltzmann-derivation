module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedLaterGeometry

/-!
# Literal original bonds of the actual retained fixed output

Every native bond on the retained side is an untouched original bond
whose entire original segment survives in the current state. Decode its
literal two ports to embed native bond identities, preserving both
oriented endpoints even when the original incidence has parallel edges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents
open OvSegment OvSegment.GeneralCutRaw OvSegment.GeneralCutLinePath OvSegment.AffectedSegmentPorts

private theorem fixed_bond_original_ports
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let ports := generalCutOutputPortEquiv data wf Sᶜ false
    ∀ p q : F.incidence.Port,
      F.incidence.edgeForm (F.incidence.portEdge p) = .bond →
      F.incidence.portEdge p = F.incidence.portEdge q →
      M.portEdge (ports p).val = M.portEdge (ports q).val ∧
      M.edgeForm (M.portEdge (ports p).val) = .bond ∧
      M.SegmentIntact S (M.portEdge (ports p).val) := by
  intro M F ports p q bond same
  let N := generalCutIncidence wf.linePathWellFormed wf.parentAcyclic Sᶜ
  let R := generalCutOutputRealization data wf Sᶜ false
  obtain ⟨corr, _, forms, _, _, sameBond, _, _⟩ :=
    p1218_stageFour_fixed_state_port_correspondence data wf regular S
  have portFacts (r : F.incidence.Port)
      (isBond : F.incidence.edgeForm (F.incidence.portEdge r) = .bond) :
      M.SegmentIntact S (M.portEdge (ports r).val) ∧
      M.edgeForm (M.portEdge (ports r).val) = .bond := by
    have original : M.portForm S (ports r).val = .bond := by
      have law := (forms r).symm.trans isBond
      rwa [sameBond r isBond] at law
    exact (M.portForm_eq_bond_iff S (ports r).val).mp original
  have first := portFacts p bond
  have second := portFacts q (by rw [← same]; exact bond)
  have untouched (r : F.incidence.Port)
      (intact : M.SegmentIntact S (M.portEdge (ports r).val)) :
      ¬ OriginalPortAffected wf.linePathWellFormed Sᶜ (ports r).val := by
    intro affected
    obtain ⟨a, member, outside⟩ :=
      ((ActualNestedConsumedMask.affected_iff wf.linePathWellFormed Sᶜ
        (M.portEdge (ports r).val)).mp affected.2).1
    exact (Finset.mem_compl.mp outside) (intact member)
  have incident (r : F.incidence.Port) :
      F.incidence.portEdge r = R.edgeEquiv (R.portEquiv.symm r).edge := by
    simpa only [Equiv.apply_symm_apply] using R.portEdge_map (R.portEquiv.symm r)
  have raw : N.portEdge (ports p).val = N.portEdge (ports q).val := by
    have law := congrArg (fun e => (R.edgeEquiv.symm e).val) same
    rw [incident p, incident q, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at law
    exact law
  change (generalCutRaw wf.linePathWellFormed wf.parentAcyclic Sᶜ).portEdge (ports p).val =
    (generalCutRaw wf.linePathWellFormed wf.parentAcyclic Sᶜ).portEdge (ports q).val at raw
  rw [generalCutRaw_portEdge_untouched wf.linePathWellFormed wf.parentAcyclic Sᶜ
      (ports p).val (untouched p first.1),
    generalCutRaw_portEdge_untouched wf.linePathWellFormed wf.parentAcyclic Sᶜ
      (ports q).val (untouched q second.1)] at raw
  have named := (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic Sᶜ).injective raw
  exact ⟨congrArg Subtype.val (Sum.inl.inj named), first.2, first.1⟩

/-- The actual fixed-output bond carrier embeds into the original bond
carrier with both oriented endpoints and the literal decoded edge retained. -/
theorem p1218_actual_fixed_bond_embedding
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed)
    (S : Finset data.incidence.Atom) :
    let free := generalCutOutputData data wf Sᶜ false
    let wfFree := generalCutOutputData_wellFormed data wf Sᶜ false
    let native := wfFree.linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let ports := generalCutOutputPortEquiv data wf Sᶜ false
    ∃ bonds : free.incidence.BondEdge ↪ data.incidence.BondEdge,
      (∀ b, (atoms (native.parentAtom b)).val = hbond.parentAtom (bonds b)) ∧
      (∀ b, (atoms (native.childAtom b)).val = hbond.childAtom (bonds b)) ∧
      (∀ b, (bonds b).val =
        data.incidence.portEdge (ports (native.portOnSide b .bottom)).val) ∧
      (∀ b, data.incidence.SegmentIntact S (bonds b).val) := by
  classical
  intro free wfFree native atoms ports
  let M := data.incidence
  obtain ⟨_, owner, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  have portFacts (b : free.incidence.BondEdge) :
      M.portEdge (ports (native.portOnSide b .bottom)).val =
        M.portEdge (ports (native.portOnSide b .top)).val ∧
      M.edgeForm (M.portEdge (ports (native.portOnSide b .bottom)).val) = .bond ∧
        M.SegmentIntact S (M.portEdge (ports (native.portOnSide b .bottom)).val) := by
    apply fixed_bond_original_ports data wf regular S
    · rw [native.portEdge_portOnSide]
      exact b.property
    · rw [native.portEdge_portOnSide, native.portEdge_portOnSide]
  let original : free.incidence.BondEdge → M.BondEdge := fun b =>
    ⟨M.portEdge (ports (native.portOnSide b .bottom)).val, (portFacts b).2.1⟩
  have originalBottom (b : free.incidence.BondEdge) :
      M.portSide (ports (native.portOnSide b .bottom)).val = .bottom :=
    (sides _).symm.trans (native.portSide_portOnSide b .bottom)
  have originalTop (b : free.incidence.BondEdge) :
      M.portSide (ports (native.portOnSide b .top)).val = .top :=
    (sides _).symm.trans (native.portSide_portOnSide b .top)
  have via (b : free.incidence.BondEdge) : M.ParentVia (original b).val
      (atoms (native.parentAtom b)).val (atoms (native.childAtom b)).val := by
    refine ⟨(original b).property, ?_, ?_⟩
    · apply (M.edgeAtAtomOnSide_iff _ _ _).mpr
      exact ⟨(ports (native.portOnSide b .bottom)).val,
        owner _, originalBottom b, rfl⟩
    · apply (M.edgeAtAtomOnSide_iff _ _ _).mpr
      exact ⟨(ports (native.portOnSide b .top)).val,
        owner _, originalTop b, (portFacts b).1.symm⟩
  have injective : Function.Injective original := by
    intro b c equal
    have sameEdge : M.portEdge (ports (native.portOnSide b .bottom)).val =
        M.portEdge (ports (native.portOnSide c .bottom)).val := congrArg Subtype.val equal
    have samePort : (ports (native.portOnSide b .bottom)).val =
        (ports (native.portOnSide c .bottom)).val :=
      (hbond.eq_portOnSide (original b) .bottom rfl (originalBottom b)).trans
        (hbond.eq_portOnSide (original b) .bottom sameEdge.symm (originalBottom c)).symm
    have nativePort := ports.injective (Subtype.ext samePort)
    apply Subtype.ext
    exact (native.portEdge_portOnSide b .bottom).symm.trans
      ((congrArg free.incidence.portEdge nativePort).trans (native.portEdge_portOnSide c .bottom))
  exact ⟨⟨original, injective⟩, fun b => hbond.eq_parentAtom_of_parentVia (via b),
    fun b => hbond.eq_childAtom_of_parentVia (via b), fun _ => rfl, fun b => (portFacts b).2.2⟩

end Boltzmann.Molecule.RawIncidence
