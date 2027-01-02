# Platform contract

Start with [the installation examples](../UPProtocol/Examples/Platform/Contract.lean).
Each binds a family, selects a descriptor from a registry, admits a site, and supplies
successful and failing observations to a modeled binding. The last step applies the same
checked package installer used by the safety examples. The eight concrete fixtures demonstrate
consistency of the premises. Their geometry, costs and observations are illustrative.

## Who checks each premise

The eight rows follow the architecture's Layer 0 traceability matrix. A theorem establishes
a statement about its inputs. The other two columns describe evidence an implementation
and deployment must still supply.

| ID and model | Lean result | Implementation checks | Required site evidence |
| --- | --- | --- | --- |
| A · [Arch](../UPProtocol/Spec/Platform/Arch.lean) | [Placement and ABI](../UPProtocol/Thm/Platform/Arch.lean) bound objects, preserve alignment residues and require agreement on a unique descriptor. | Compare byte vectors, cast boundaries and both refinement tiers against extracted functions. | Bind target, native registry, mapping, stack measurement and initialized extent to the actual image. |
| C · [Clock](../UPProtocol/Spec/Platform/Clock.lean) | [Sampling and waits](../UPProtocol/Thm/Platform/Clock.lean) distinguish failure from zero, hold elapsed time on rollback and accept a wire TTL tie. | Inject absence, source changes, rollback and adjacent deadline readings. | Check source health, conversion, suspension, drift, rate, wrap extension and service bounds. |
| E · [Entropy](../UPProtocol/Spec/Platform/Entropy.lean) | [Provider and setup laws](../UPProtocol/Thm/Platform/Entropy.lean) reject short draws and stale revisions. Runtime uses the original issuer and its period laws. | Check byte order, widths, repeated setup, resets and stale restoration. | Establish provider quality, one issuer and durable advancement before exposure. |
| M · [Memory](../UPProtocol/Spec/Platform/Memory.lean) | [Slot and lease laws](../UPProtocol/Thm/Platform/Memory.lean) cover products, backing lines, read-only pins and writer exclusion. | Test read-only mappings, aliasing, provenance, torn captures and initialization. | Establish backing identity, disjoint physical lines for distinct IDs, pin lifetime, sealed writer set or coherent snapshot and physical return. |
| O · [Ordering](../UPProtocol/Spec/Platform/Ordering.lean) | [Ordering laws](../UPProtocol/Thm/Platform/Ordering.lean) bind scope, generation, completion and quiescence. | Exercise rollover, reentrant wakes and last-callback interleavings. | Verify shareability, actual barrier instructions, process atomics and joined callbacks. |
| D · [Dma](../UPProtocol/Spec/Platform/Dma.lean) | [Device laws](../UPProtocol/Thm/Platform/Dma.lean) require confirmed completion, prohibit early CPU reads and retain quarantine. | Exercise delayed IRQ, missing maintenance and descriptor aliasing. | Validate bus addresses, device completion, line operations, interrupt sources and reset protocol. |
| F · [Faults](../UPProtocol/Spec/Platform/Faults.lean) | [Prefix proofs](../UPProtocol/Thm/Platform/Faults.lean) preserve commitments, spent values and accounting. A separate theorem bounds rotation turns. | Test loss, cancellation, abandonment, refusal, wake and crash cuts. | Establish supervision, durable recovery, independent cleanup, service opportunities and execution costs. |
| G · [Contract](../UPProtocol/Spec/Platform/Contract.lean) | [Installed gates](../UPProtocol/Thm/Platform/Contract.lean) imply successful preparation, qualification and the unchanged linked-image gate. | Reject missing, mismatched and stale evidence at setup. | Establish matching package, allocation, placement, scheduler, build inventories, abort, overflow and exclusion of test hooks. |

## Binding a site

The five profile IDs constrain only width and byte order. A Cortex-M/R installation still
needs interrupt and timer evidence. TriCore/AURIX needs its alias map and peripheral ordering.
AArch64 RTOS/QNX needs cross-process synchronization, priority and peer-death evidence.
Linux POSIX needs sealed mappings and supervised restart. The big-endian PowerPC32 and
s390x64 installations require distinct ABIs and byte vectors. No family chooses a default
cache line, page size or atomic capability.

The registry encoding must fit in 16 bits and narrow to the native ID of the installed
channel. A registry that agrees only with itself cannot select the serialized wrapper.
At admission the site must return the requested grant under its reader key, and the
grant's mapping ID must equal that key. For an installed view the lease therefore
names the package's reader region. A reader under key 21 cannot borrow the DMA
data grant's ID 31, even when their cache lines are separate.
The lease identifies its backing, mapping, generation and published slot. The initialized
prefix starts at the mapping origin and must cover the full slot extent. Physical
placement alone can accept an oversized arena. Both the package match and the view
require the published index to be below the installed slot count. In the three-slot
arena, slot 1 has both return paths and slot 2 has no reservation in the two-cell
package. The index check does not establish that a cell is free. A snapshot additionally
needs an actual coherent acquisition.

For native channels, `typedRead` requires the installed receive grant and ABI. At stride
64, an eight-byte value in slot 1 needs a prefix of 72 bytes. The route reservation
starts its slots at the first aligned address after the entire header. With a 72-byte
header at offset zero and two 16-byte slots aligned to 16, the arena begins at 80
and needs 112 bytes in all. The provider must guarantee the route alignment.

The Cortex snapshot fixture also installs separate data and descriptor grants. For
noncoherent DMA the device handoff requires a clean of each range before the system
barrier and doorbell. After the IRQ a pair of barriers brackets invalidation of both
ranges. Both public noncoherent predicates require ordered inclusive line ranges,
a common installation, the same complete attempt and the same shareability domain.
The backing and range may differ. Completion and exposure each recheck the plan.
The deployment must show that the observed trace belongs to the same physical transfer.

In v0.11.2, placement checks the measured cache line and the installation generation.
The QNX fixture uses separate 128-byte strides. [bootWait](../UPProtocol/Spec/Safety/Deadlines.lean)
projects an already anchored boot deadline into the wait loop. Rechecking requires the
same clock domain, including the distinction between boot and awake elapsed time.

Platform admission requires every requested source to have a positive maximum
duration covered by its reading range. A separate call to `openWait` checks the
backend, millisecond coordinate, requested duration and absolute deadline. It stores
the entire source in an `AdmittedWait` alongside the original safety loop. Each
`recheck` takes that state and the current source. A source, generation, scale or
range change yields `.clockFail` even on a forward, ready tick. An absent or invalid
reading and monotonic rollback have the same effect. Wall adjustments may go backward.
The resulting event goes through `Safety.stepWait`. Failure preserves the held clock
and expires a still-active call. A completed outcome stays committed. Checks, wakes
and timer resumptions follow the loop phase. Every successor keeps the original
descriptor. A new `openWait` starts a separate history with its own deadline.

Setup checks the backend's capabilities. Bounded finalization requires the event
sequence to pass `Safety.admittedWaitTrace` from the initial loop. For example, an
unready check at the deadline can enter `.atDeadline`. Another unready `recheck`
at equality returns a check event and leaves the loop unchanged. That event fails
`Safety.admittedWaitStep`, so the trace cannot repeat it. A ready check at equality
finishes successfully and a later tick expires the wait.

The [RPC adapter](../UPProtocol/Spec/Safety/RpcClock.lean) projects one captured event through the
existing RPC normalization. This adapter lives outside Platform because the RPC profile
depends on a concrete wire format. The entire Platform graph excludes that dependency.
The old native header order stays intact through two inverse maps. A neutral object can
end precisely at the address limit. The iceoryx2 receiver applies its stricter bound on
the one-past payload address.

Compare the platform's [`canonicalFrame`](../UPProtocol/Spec/Platform/Memory.lean#L121)
with the profile's [`mapped`](../UPProtocol/Spec/Profile/Transport/Iceoryx2.lean#L122).
The platform checks the frame using `iceLimits t g`. It requires positive base
addresses and disjoint half-open intervals for the 40-byte header and the region.
The two intervals may touch. The region length must fit the projected object limit,
including any gap and trailing padding.

The profile's [`mapped`](../UPProtocol/Spec/Profile/Transport/Iceoryx2.lean#L128) requires
non-null bases (`0 < headerBase`, `0 < base`), 8-byte header alignment, a nonempty region
within `objectMax`, strict one-past-MAX bounds (`headerBase + 40 ≤ addressMax` and
`base + region.length ≤ addressMax`, matching Rust `checked_add` allocation limits), and
disjoint half-open intervals (`headerBase + 40 ≤ base ∨ base + region.length ≤ headerBase`).
Neutral `canonicalFrame` retains the hardware-inclusive `≤ addressMax + 1` bound for
non-Rust targets; the model has no theorem transferring frame acceptance between these
checks. A valid header still needs a stable initialized capture.

The owner retains a pending ticket across suspension. A sweep can revoke it before
judgment. Once settled, even a decoding refusal retains the accepted counter change.
A lost acknowledgement is uncertain. Successful publication can have no recipients.
Both notification and physical debt survive a forgotten caller. Restart derives its
receipt from the settled owner at the observed cut. It requires both debts to be zero,
matching durable state and a quiescent fence for the installed generation. This gives
no exactly-once guarantee for volatile receivers, especially with unbounded message lifetime.

The progress bound counts service turns. It assumes a stable set, continuous readiness,
positive quota and actual rotating service. A scheduler must independently provide fair
owner, queue, timer, wake and return service, bounded returning polls and destructors,
and advancing time or a reported fault. Intermittent readiness needs reserved turns.
Successful drain also requires physical completion. A service bound in milliseconds
requires measured costs.

## Using the bridge

Import [AeneasBridge](../UPProtocol/Proof/Platform/AeneasBridge.lean) directly in a consumer
proof. This separate Lake root depends only on the pure target arithmetic module.
The bridge is written in Lean 4 with no external dependencies. Each consumer repository
binds `Matches` to `Aeneas.Std.UScalarTy.Usize.numBits` and the list lemmas to
`Aeneas.Std.Slice` in its own `proofs/` workspace.
Rewrite scalar operations to their natural-number equations and provide width,
representation and configuration correspondence for the extracted functions. The eleven
arithmetic lemmas cover modulus, maxima, slice length, wrapping addition and casts.
Tier A compares two implementations of one specification on the intersection of their
admitted inputs. Tier B retains target-dependent refusal order. The equality-based examples are proof templates.
They compare mathematical width models and do not contain an extracted function. Extraction-specific correspondence, generated code and physical
binding evidence remain separate obligations. No external proof package is required here.

PRODUCTION = NO-GO · SILICON_QUALIFICATION = NO-GO · ASIL-B = NO-GO · QEMU_EMULATED_ONLY · PRODUCT_QUALIFICATION_PASS = false
