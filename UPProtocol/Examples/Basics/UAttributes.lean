-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Basics.UAttributes

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Basics.UAttributes`

Relocated from `UPProtocol.Thm.Basics.UAttributes` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Basics

/-- A binary API cannot recover the presence of explicit zero. -/
theorem ttl_presence_loss : (none : Option Scalar32) ≠ some 0 ∧
    wireTtl none = wireTtl (some 0) := by decide

/-- `originatePriority` and `rpcPriority` distinguish API omission, explicit zero and an
out-of-domain priority. -/
theorem priority_edges : (5 : Int32) ≤ 8 ∧ rpcPriority 8 = false ∧
    originatePriority none = 5 ∧ originatePriority (some .unspecified) = 0 := by decide

-- Check the canonical traceparent parser and distinguish lost acknowledgements from
-- pre-handover failures on valid input. The byte round-trip and checked
-- submission vectors live with each serialized wire format under `UPProtocol.Thm.Wires`.
private def samplePub (tr : Option String) : UMessage :=
  { attributes := some {
      kind := .publish
      id := some ⟨0x03E87000, 0x8000000000000001⟩
      source := some ⟨"device1", 1, 1, 1, 0x8001⟩
      traceparent := tr } }

private def sampleDown : RefusalCode := ⟨.unavailable, by decide⟩

private def preHandoverTrace : SendTrace :=
  executeSend (samplePub none) none true (some (sampleDown, 1)) .preHandover

private def lostAckTrace : SendTrace :=
  executeSend (samplePub none) none true (some (sampleDown, 1)) .postHandover

#guard canSend (samplePub none) = true

#guard preHandoverTrace.handedOver = false && lostAckTrace.handedOver = true

#guard preHandoverTrace.decision == send (samplePub none) none true (some (sampleDown, 1))

#guard lostAckTrace.decision == send (samplePub none) none true (some (sampleDown, 1))

#guard lostAckTrace.decision == .runtime sampleDown 1

#guard executeSend ⟨none, none⟩ none true (some (sampleDown, 1)) .postHandover == ⟨.invalid, false⟩

#guard traceValueWithPolicy (fun _ ext => ext.isNone)
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01" = true

#guard traceValueWithPolicy (fun _ ext => ext.isNone)
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-" = false

#guard traceValueWith (fun cs => cs.isEmpty)
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01" = true

#guard traceValueWith (fun cs => cs.isEmpty)
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-" = true

#guard traceValueWith (fun cs => cs == ['a', '-', 'b'])
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a-b" = true

#guard traceValue "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-ext" = false

#guard traceValue "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a\nb" = false

#guard traceValue "00-00000000000000000000000000000000-00f067aa0ba902b7-01" = false

#guard traceValue "00-4bf92f3577b34da6a3ce929d0e0e4736-0000000000000000-01" = false

#guard (sendWith (fun _ ext => ext.isNone)
  (samplePub (some "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"))
  none true none).code = .ok

#guard (sendWith (fun _ ext => ext.isNone)
  (samplePub (some "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-"))
  none true none).code = .invalidArgument

#guard (send (samplePub (some "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-ext"))
  none true none).code = .invalidArgument

#guard (send (samplePub (some "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a\nb"))
  none true none).code = .invalidArgument

#guard (send (samplePub (some "00-00000000000000000000000000000000-00f067aa0ba902b7-01"))
  none true none).code = .invalidArgument

end Basics

end UPProtocol
