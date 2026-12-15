# Taylor–Blu interface audit release

Date: 2026-12-15  
Base commit: `4db4bf951404b36631eab8311508cfb712268273`  
Toolchain: Lean 4.36.0; repository-pinned Mathlib  
Authors: Taylor Westfall-McCoy and Blu

## Exact endpoints

- `WithinComposition.computableWithinG_comp`: object-dependent composition with actual intermediate transfer cost.
- `RedBitMachine.redBitMachine_encoded`: exact public indexed reduction bit.
- `ExplicitTabulator.explicitEncoded_eq_red`: exact public explicit reduction data.
- `ExplicitMaterializer.materialize_encoded`: exact public `EA` reduction encoding.
- `MaterializerBound.materialize_polynomial`: one polynomial work envelope in `|x| + k^4 + 1`.
- `SIMT2Compatibility.sequence_lift`: generic arbitrary-sequence invariant lift.
- `RepairedRelation.initial_related_bool`: exact raw-Boolean parent input relation.
- `RepairedLoadCode.loadAndParseHeader_encCode`: predecessor endpoint for the first two phases, from literal `encCode c ++ x` through `seekPc`.
- `RepairedSeekPc.loadParseSeek_encCode`: three real phases from literal `encCode c ++ x` through `decodeInstruction`, with exact uniform zipper semantics and exact cost.
- `L896OneSeedFalsifier.one_seed_forced_propagation_falsifier`: exact checked boundary of the deterministic one-seed forced rule on an upstream reduction-generated satisfiable body.
- `BinaryPathConsistency.join_run_eq`: every finite binary path-revision schedule preserves the natural join exactly; `join_iterate_run_eq` covers every finite repetition of a fixed pass.

## L-lib-896 companion result

`L896OneSeedFalsifier.lean` imports the upstream `L_lib_896` reduction, credited
to `sunrulin123`, without modifying or reimplementing it. It proves:

- the exact source is the clause `not x0 or not x1 or not x2`;
- the generated compact body has 8 ternary variables and 29 bans;
- highest incident-ban degree with smallest-index tie breaking selects pivot 0;
- seeds 1 and 2 close by contradiction;
- seed 0 follows the recorded seven-removal upstream-ordered trace and reaches
  `[[0], [0], [0,1], [0,1], [0,1], [0,1], [0,1,2], [1,2]]`;
- every deletion licensed by a singleton plus a ban is absent at the residual,
  stated through a declarative forced-move relation independent of scan order;
- `[0,0,0,0,1,0,0,1]` remains inside that residual and satisfies the upstream
  `valid` relation.

Taylor observed approximately two minutes of end-to-end discovery latency on
`Taylors-Mac-Studio`; this is a contemporaneous observation, not an instrumented
benchmark. A later clean Lean check of the completed companion took 1.95 seconds
wall time (`user 1.04 s`, `sys 1.18 s`) on the same Studio. The first number is
discovery latency; the second is proof replay after the result was known.

The release contains no statement, identifier, proof body, hash, or route from the two Taylor–Blu lemmas held under the platform isolation boundary.

## Source identities

```text
7997f8cc488aee44820c10790504bd84293d3a9fd40d059e8362c53e92f1487d  lean/PEqualNP/InterfaceAudit.lean
97b84d9445215ca694b6468676fa0f6b48fc1a73c8872f4ed7e18a4784881d0f  lean/PEqualNP/InterfaceAudit/BinaryCompare.lean
e21b14937b30bac8c0f5cb0aaacf50e247140663b1e3979fc199cf7e367b49ff  lean/PEqualNP/InterfaceAudit/BinaryDivision.lean
f12bf6a8dad70460cab105aedf23948910964c11a084340dcc657304cdbc0c2c  lean/PEqualNP/InterfaceAudit/BinaryRound.lean
68480048bfeaf2784c4622ad742c951f3d3884332a3c81f3d731f073b210b5d0  lean/PEqualNP/InterfaceAudit/BinarySubtract.lean
86a57f3fa85b29218fb716b21967ec7fbd511e6474860a03d270b0c364dc90af  lean/PEqualNP/InterfaceAudit/BoundedUnary.lean
f4010307b68bc5b8dfb5ac6d2bcda0acb8623ce5ae90031109ff08c8855dd82d  lean/PEqualNP/InterfaceAudit/CompatibilityBridge.lean
b4b482ec6dcac2e3facf69db5d5de1f02ce602a6ce23e18c3be1a7c2e03ba7e4  lean/PEqualNP/InterfaceAudit/CompatibilityCell.lean
f04be664041920b1b6dca8cf2141c6175acd078c512f73c8ec5a230905a791d2  lean/PEqualNP/InterfaceAudit/CompatibilityScan.lean
7c894d00e997b5c740cd7a514698dc877a365b9c3926418c0d32c9b1afa04d74  lean/PEqualNP/InterfaceAudit/CoordinatePeel.lean
ef67040b24d64e0718fbbb48076a2e6a31270f7970dfdd35192f5286d2793ddf  lean/PEqualNP/InterfaceAudit/EncodeNatParser.lean
b576c1d2a7d7f2754f6289b5d80bd6b1ba6169903b2d5e27630bb4839ade64b0  lean/PEqualNP/InterfaceAudit/ExplicitMaterializer.lean
2f576ea0b094ae878b063817d17d9fc00cff099811729c531e0e79a0941176ef  lean/PEqualNP/InterfaceAudit/ExplicitTabulator.lean
aa18ac15ad4d331819c6ba3ec105baeee714c77cd428b505e8a968dd800b67a9  lean/PEqualNP/InterfaceAudit/GraphAddress.lean
d830ece871cd51272c72c3d7648e5c93d7d862584228b2252fa7f862eb8475e4  lean/PEqualNP/InterfaceAudit/GraphGeometry.lean
26f991f4bd5633643c810d82215931412c48e7c8c8d789be3d0515ca9e9bde2f  lean/PEqualNP/InterfaceAudit/LogClock.lean
c4cb2d316338a66392feb067e731d478da2d66d114ecd3acebdf64f25c9808c5  lean/PEqualNP/InterfaceAudit/MaterializerBound.lean
fceb923761d4d28a289aa17c6338739f08c1b5708a57f38bcb569ea73d317fef  lean/PEqualNP/InterfaceAudit/ParameterClock.lean
2efe9f5890364baf5408e32d69779d69fe3ebc65ae16f8805eb523a1d4fbd9c9  lean/PEqualNP/InterfaceAudit/RawLookup.lean
a4f1fc9f4896865b1eb6ad222c1a69619db926ccfba72c73f246f14795b47c56  lean/PEqualNP/InterfaceAudit/RedBitMachine.lean
e7dc924c875688ee2dc8b95c5512c84aba971c3b238d9f8d868a39263b2ac5de  lean/PEqualNP/InterfaceAudit/RedSemantics.lean
b8951be3e373e27ecf8173e1f34d7256c42f6c13209cfe1b31224891656a04a9  lean/PEqualNP/InterfaceAudit/RegenerativeState.lean
92850409a5b40885001ce287861ce54614d3c1f3f7ec7726602632f33d7555ef  lean/PEqualNP/InterfaceAudit/TernaryDigit.lean
86283566fb022afc71f0a1b45b55efc6c1790ec20031d96847e1e17563a6141d  lean/PEqualNP/InterfaceAudit/WidthReturn.lean
994c5a07bf83e237049637eaeda0099af2cf197b01cb0cf884fbc02590423023  lean/PEqualNP/InterfaceAudit/WithinComposition.lean
164f00c2fc1b4b784ecfa3b6c6b7718f6797aa68b32cff4b1c3b71b538f31bb6  lean/PEqualNP/InterfaceAudit/SIMT2Compatibility/InlineEncodingBridge.lean
dce6733eec800e6f0fc105d8b8c3785168f779bbdccf3d19966b4ac94384e16f  lean/PEqualNP/InterfaceAudit/SIMT2Compatibility/RepairedInterpreterAnatomy.lean
b03033a6126598618c533a6809ea74796ce9b784ac2ff5801340e78217d0d112  lean/PEqualNP/InterfaceAudit/SIMT2Compatibility/RepairedInterpreterRelation.lean
f804497587058affe0c081c8b99ce9e22e8fbf3fab7f8ae252e2770d3f92369d  lean/PEqualNP/InterfaceAudit/SIMT2Compatibility/RepairedLoadCode.lean
8fb12ec4eb355f384cfb2599ac4ded02777122bed848cc5d1cd89ef274192d1d  lean/PEqualNP/InterfaceAudit/SIMT2Compatibility/SequenceLift.lean
622326fb1020a52543b4363210944c30b5fbad568267d15a7e01dd284d90132a  lean/PEqualNP/InterfaceAudit/Experiments/L896OneSeedFalsifier.lean
d67ee83a19e72fc1483e680a70e4f18e6655e3f460f9ceed8338fed954e5e455  lean/PEqualNP/InterfaceAudit/Experiments/BinaryPathConsistency.lean
23faa2f2addddaefcb8b1668095d305760e4782cab6d227ab80ac1c367391bb8  lean/PEqualNP/InterfaceAudit/SIMT2Compatibility/RepairedSeekPc.lean
95cf1509e892c964b51fb66a6ffd667bfd99eb45260ce161e1f66dee743083bd  notes/TAYLOR-BLU-RESTRICTION-COVERAGE.md
7d387a1e287c37ff4ee73736076226682feec45ee89f20bdbb1f103c612cc9b5  notes/TAYLOR-BLU-REPRODUCIBILITY-AUDIT-2026-12-15.md
```

