# C531: Actual component events and normalized initial-source integrability

Base: verified C530, now `b4cd3d40a31ce52a8a36491682916d720767ff10`.
The preceding authorized identity migration changed only commit metadata:
the C530 code tree remains `78b27178c497c4993b77dfa9e28d3321960d25e7`.
Other authors and worker branches were retained. This proof checkpoint
does not authorize another push.

## Source and exact scope

Locked arXiv:2408.07818v3, SHA-256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The complete relevant context is Definitions 3.22--3.23, Remark 3.24 and
Proposition 3.25 on pages 32--34; Definition 5.14 and Proposition 5.16,
printed pages 49--53; the initial expansion in Section 5.5 on pages
54--56 and the opening of Section 5.6 on page 56; and Definition 7.3,
Remark 7.4, Proposition 7.5 and Remarks 7.6--7.7,
pages 64--67. Equations (7.5)--(7.8) retain the whole strict parent/layer
time domain, the literal minus shift and the original epsilon factor.

The first result concerns the actual complete-component decomposition of
Definition 5.14. An original bottom configuration admits a regular
extension in the full strict domain if and only if each actual component
bottom does. Forward witnesses are restrictions of the same original state;
reverse witnesses are assembled through the proved inverse state chart.
The family includes the residual part, all single-root parts and every
original empty end. There is no supplied witness-compatibility premise,
fullness, positive diameter, common schedule or global total time order.

Consequently, the original ordinary volume restricted to this actual event
pushes forward to the product of component-event restricted volumes.
Local event integrability gives original event integrability of a product
observable and the exact signed integral product. This is not the false
identification of the full singular associated measure with ordinary
volume, nor the assumption of stronger global phase-space integrability.

The second result derives, rather than assumes, literal-input integrability
for the genuine first layer. At actual zero bottom times the literal weight
is bounded by the product of the original normalized initial density.
The admissible initial-link relation yields a factor at most one for
`0 < epsilon <= 1`, and the finite product density has ordinary integral one.
The actual event integral is therefore at most one. C530 transports this
to the original full regular associated measure and retains its exact
Definition-7.3 epsilon factor. The actual layer-one exact-F consumer derives
zero bottom times from the source layer bounds, including empty ends, and
uses only the source approximation's initial-value clause.

## Declaration inventory

The [source manifest](REGULAR_BOTTOM_EVENTS_C531_SHA256.txt) freezes three
modules, eight explicit public theorems and two excluded private helpers.
No earlier source definition or theorem is changed.

In `Boltzmann.HardSphere`:

- `definition514_mem_regularTimeExtensionBottomSet_iff_components`
- `definition514RegularTimeExtensionBottomSet_eq_components`
- `definition514RegularBottomVolume_map_eq_components`
- `definition514RegularBottomEvent_integrable_and_integral_prod`
- `definition57ExactFAtRoot_one_bottomEndStartTime_eq_zero`
- `definition57ExactFAtRoot_one_literalRegular_integrable_and_le`

In `Boltzmann.Molecule`:

- `definition73LiteralBottomEvent_integrable_and_le_one_of_initial`

In `Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization`:

- `definition73FullRegularAssociatedIntegral_initial_integrable_and_le`

## Explicit residual dependencies

The product event is the regular-extension event, not yet the physical
molecule indicator. Cross-component initial links are not discarded or
claimed to factor: the product theorem concerns explicitly component-local
observables. Existing exact cross-link decompositions remain necessary for
the whole literal input.

The normalized source estimate is an initial-layer result. It does not
derive positive-time global L1 for an arbitrary approximation and does not
close the iterative kinetic estimates. Fullness is retained in the original
full-real measure consumer; it is absent from the event product theorem.
The event product allows every real epsilon and every natural dimension;
only the normalized-source bound uses the displayed positivity/smallness.

Unrestricted Delta, prescribed governing-history acceptance, the physical
indicator identity, full Proposition 7.5, physical Proposition 5.16,
weighted (5.88), Proposition 3.25 and Theorem 1 remain open. Section 6's
three principal estimates still depend on later sections. New Alexander/BFK
and Section 15 work remain with their external owners.

## Verification status

The three ignored prototypes ACTUALLY passed strict checks in sessions
51093 (events), 76851 (restricted-volume product) and 74891 (initial source),
all with `--trust=0 -DwarningAsError=true -DautoImplicit=false` and empty
successful diagnostics. The event/source modules are promoted unchanged;
the product module changes only its import from prototype to production.

Independent semantic review confirms the exact event/measure carriers,
genuine initial-source derivation and retained boundaries. Its source-page
wording correction distinguishes Section 5.5 from the opening of Section 5.6.
The original-product enumeration mismatch is resolved by an explicit
equality of finite enumerations, not by changing a carrier or measure.

Fresh production session 58690 ACTUALLY exited zero: build 106.110 seconds,
then all three actual-path strict checks, umbrella and global audit in
150.839 seconds. Every strict command used trust zero, warnings as errors
and autoImplicit false. Source and umbrella diagnostics are empty; the
eight new audit entries use only propext, Classical.choice and Quot.sound.

Strict index: `a31bec9171d54d6efd08d88cfac9a33a8ab1c026`.
Manifest SHA256:
`2879ba837a91d6a5117da58d159fe67ffaea25fcc9701ce863833387652fba92`.
Parent command receipts SHA256:
`6cb099b22ea59a1d7d9786a04e6342a8ab4fcf9d7c22ae30b68d0077fa55a6e6`.
Five strict receipts SHA256:
`89fd9f6d45f60ab2f05d36cb8eb05e1dcb377e5d510342f0b2175c07c655f725`.
Compiler/Lake environment receipt SHA256:
`3c5b68844ef7fcc7e2180d788e20ed796e38d4d8e6c420c81f2fd71d5ce3e5a1`.
Build log SHA256:
`0ff38ee3c3e297280cd69b6220ba47b683c6ccd6545bee591dac8ab370f012ee`.
Global strict audit log SHA256:
`8dbbe4b783f7f271d36a3fadef94e4fe79a39b3376c9252c328f304053b7cf67`.

Independent intended-index QA passed: exact twelve intended paths,
all 3586 earlier production modules unchanged, 3589 imports and eight
exact-once additions to both registries. The two private helpers are
excluded. Sources total 504 lines and 27071 bytes. The main protected
`docs/PARALLEL_WORK_SPLIT.md` hash remains
`70cb189f3580945414c8610708f89dafda7471b731998423048734b77451effe`.

The final documentation-only delta retains all verified code/registry
identities. Unchanged full gates must pass on that final intended index
before the local checkpoint; their actual final exit and log hash belong
to the commit receipt. Pending checks are not recorded as passes.
