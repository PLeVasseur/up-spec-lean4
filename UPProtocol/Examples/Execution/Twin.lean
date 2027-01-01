-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Execution.Twin

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Execution.Twin`

Relocated from `UPProtocol.Thm.Execution.Twin` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Execution

namespace Twin

private def event (t : Nat) : Publication :=
  { topic := ⟨"b", 4, 1, 1, 32768⟩,
    id := ⟨(t * 65536 + 28672).toUInt64, 9223372036854775808⟩ }

/-- An older event can arrive last, even when every arrival respects the initial lower bound. -/
theorem delayed_overwrites :
    let a := event 10
    let b := event 12
    let d := event 11
    [b, d].foldl receive empty a.topic = some d ∧
    [a, b, d].foldl receive empty a.topic = some d ∧
    a.id.created ≤ d.id.created ∧ d.id.created < b.id.created := by decide

/-- Two valid arrivals for one topic diverge only in the disposition of the second write. -/
theorem replacement_trace :
    let p := event 12
    let q := event 11
    let put := step [p.topic]
    let first := put empty (.ingress p .stored)
    let a : Access := ⟨"a", [p.topic], 0, true, none⟩
    first p.topic = some p ∧ put first (.ingress q .stored) p.topic = some q ∧
    get a (put first (.ingress q .failed)) p.topic =
      ⟨p.topic, { code := .notFound }, none⟩ := by decide

/--  (`badBatch`, `badKey`, `correctBatch`):
1. A batch mixing a permitted cached topic with a method URI returns whole-call `InvalidArgument`.
2. Wildcard (`major = 255`) and zero-instance (`instanceId = 0`) batches return `InvalidArgument`.
3. Positive control: concrete topics `[topic, topic2]` return `[.ok,.permissionDenied]`. -/
theorem batch_rejects_invalid_keys_whole_call :
    let topic : Uri := ⟨"b", 7, 1, 1, 32768⟩
    let meth : Uri := ⟨"b", 7, 1, 1, 1⟩
    let wild : Uri := { topic with major := 255 }
    let zeroInst : Uri := { topic with instanceId := 0 }
    let access : Access := ⟨"a", [topic], 0, false, none⟩
    let ev : Publication := ⟨topic, ⟨28672, 9223372036854775808⟩, .cs1, 0, some (7, [])⟩
    let isInv : Except UCode (List Response) → Bool := fun x =>
      match x with | .error .invalidArgument => true | _ => false
    isInv (batch true access (receive empty ev) [topic, meth]) = true ∧
    isInv (batch false access empty [wild]) = true ∧
    isInv (batch true access empty [zeroInst]) = true ∧
    (batch false access (receive empty ev) [topic, { topic with resource := 32769 }]).toOption.map
      (fun rs => rs.map (fun r => r.status.code)) = some [.ok, .permissionDenied] := by decide

#guard let p := event 12
       let c := receive empty p
       let test := fun q => ingestChecked [p.topic] c q .failed 20 p.topic == some p
       test (event 11) && test { event 14 with ttl := 1 } &&
         test { event 15 with id := ⟨0,0⟩ } &&
         ingestChecked [p.topic] c { event 19 with ttl := 1 } .failed 20 p.topic == none

end Twin

end Execution

end UPProtocol
