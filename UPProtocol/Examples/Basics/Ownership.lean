-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Basics.Ownership

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Basics.Ownership`

Relocated from `UPProtocol.Thm.Basics.Ownership` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Basics

namespace Ownership

/-- After failure no lease or return exists yet, but a queued frame still blocks reuse
(`req~utransport-zerocopy-send-failure-no-early-regrant~1`). -/
theorem queued_after_failure :
    let key : Key := ⟨1, 2⟩
    let msg : UMessage := ⟨some {
      kind := .publish, id := some ⟨28672, 2^63⟩,
      source := some ⟨"", 1, 1, 1, 32768⟩, encoding := some 0 }, some [42]⟩
    let visible := [Event.grant 2, .write 2 1 msg, .expose 2 1 1, .finish 1 .unavailable]
    canSend msg ∧
    (run key {} visible).any (fun s => s.live.isEmpty && s.pending.isEmpty && !reusable s) ∧
    (run key {} (visible ++ [.deliver 9])).any
      (fun s => decide (read? s 9 ⟨key, 1, 0, 9⟩ = some msg)) ∧
    (run key {} (visible ++ [.discard, .grant 5])).isSome := by decide

/-- After send failure with one queued frame and no lease, asynchronous
`.evict` transfers the queued hold to a unique pending return without any fictitious delivery,
rejects early `.grant`, and enables `.grant` once `.complete` finishes; synchronous `.discard`
still enables `.grant` immediately. -/
theorem evict_after_failure_regression :
    let key : Key := ⟨1, 2⟩
    let msg : UMessage := ⟨some {
      kind := .publish, id := some ⟨28672, 2^63⟩,
      source := some ⟨"", 1, 1, 1, 32768⟩, encoding := some 0 }, some [42]⟩
    let visible := [Event.grant 2, .write 2 1 msg, .expose 2 1 1, .finish 1 .unavailable]
    let tok : Token := ⟨key, 1, 0, 0⟩
    (run key {} (visible ++ [.evict])).any
      (fun s => s.queued == 0 && s.live.isEmpty && s.pending == [tok] &&
        !reusable s && (read? s 0 tok).isNone) ∧
    (run key {} (visible ++ [.evict, .grant 5])).isNone ∧
    (run key {} (visible ++ [.evict, .complete tok, .grant 5])).isSome ∧
    (run key {} (visible ++ [.discard, .grant 5])).isSome := by decide

end Ownership

end Basics

end UPProtocol
