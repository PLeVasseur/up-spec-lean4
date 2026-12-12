# Eclipse uProtocol — Lean 4 Formal Specification & Proofs (`up-spec-lean4`)

A human-readable, machine-checked **Lean 4** specification and proof suite modeling
the intended protocol semantics and ASIL B safety invariants of Eclipse uProtocol
(`up-spec` baseline tree OID `c3ac9583e4410d10fb414bd87de44a0c53325c8e`).

## Goals
1. **Human-readable specification:** Every module pairs concise prose docstrings,
   explicit `up-spec` file & `oft-sid` traceability tags, clean inductive state machines,
   and named theorems an engineer can read alongside the AsciiDoc specification.
2. **Machine-checked zero-`sorry` proofs:** Built with `Lean 4.36.0` / `lake build`
   using only standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).
3. **Executable bug-finding feedback loop:** Every ambiguity, missing precondition,
   impossible transition, or cross-layer contradiction discovered while formalizing
   the AsciiDoc text is logged explicitly (`-- SPEC-GAP:` comments + structured findings).

## Module Architecture
| Module | Scope | `up-spec` Sources |
| --- | --- | --- |
| `UPProtocol.Prelude` | Core enums (`UCode`, `UMessageType`, `UPriority`), monotonic time & unified deadline tie | `up-core-api/uprotocol/v1/*.proto` |
| `UPProtocol.Basics` | `UUri`, `UUIDv7`, `UAttributes`, `UMessage`, `Ownership`, `StartupSealing`, `HeapClasses` | `basics/**` |
| `UPProtocol.Transport` | `UTransport`, payload-path crossings, ZeroCopy & Owned lifecycles, SOME/IP, LoLa, iceoryx2 | `up-l1/utransport*`, `up-l1/payload-paths/**`, `up-l1/bindings/**` |
| `UPProtocol.Wires` | E2E profile v1, replay-window precedence, CRC/Data-ID, Native & Serialized wires, XCDR2 | `up-l1/wires/**` |
| `UPProtocol.Execution` | uP-L2 RPC execution, uStreamer gates & loss accounting, uP-L3 uSubscription v3/v4, uDiscovery, uTwin | `up-l2/**`, `up-l3/**` |
| `UPProtocol.Safety` | Strict-Mode lattice, ASIL B profile, AoU timing bounds, pending cleanup, end-to-end FFI theorem | `safety/**` |

## Building & Verifying
```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build
```
