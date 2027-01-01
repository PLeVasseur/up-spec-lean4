-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Transport.ZeroCopy

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Transport.ZeroCopy`

Relocated from `UPProtocol.Thm.Transport.ZeroCopy` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Transport

namespace ZeroCopy

#guard let r : Route := { number := 91, source := ⟨"",1,1,1,32769⟩, storage := .zeroCopy,
                           delivery := .borrowed, slots := 1 }
       let c : Capability := { storage := .zeroCopy }
       let m : Message := { id := ⟨0,0⟩, kind := .publish, source := r.source }
       let t : Ticket := ⟨⟨91,0,1⟩,0⟩
       let p : Pool := { bound := (r,c), cells := [⟨1,.shared m⟩],
                         port := { queued := [t], active := true, sink := some 5 } }
       (admitRoute r c).any fun owner =>
         (admitRoute { r with number := 92, delivery := .pull } c).any fun other =>
           let take := Event.receive 0 false .normal
           let stop := Event.control .close none
           consistent owner p && stepChecked other p take == (.code .notFound,p) &&
             step other p take == p && stepChecked other p stop == (.code .notFound,p) &&
             step other p stop == p && (stepChecked owner p stop).2.returns == 1 &&
             (step owner p (.receive 0 true .normal)).port.running == some ⟨5,t⟩

/-- Regression (`req~wire-native-in-place~1`): on a fixed 4-byte native Zero-Copy
grant (layout 3, alignment 4), `advance` commits the first `.write [1,2,3,4]`, refuses a second
`.write [5,6,7,8]` in the same tenure as `.unchanged`, still permits tail/complement/length
updates, and publishes `[1,2,3,4]`; a fresh grant in generation 2 accepts `[5,6,7,8]`; and a
serialized route retains multi-write edits before consumption. -/
theorem native_write_once_history_regression :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let id : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let m0 : Message := { id := id, kind := .publish, source := src, encoding := some 0 }
    let nRt : Route :=
      { number := 31, source := src, storage := .zeroCopy, wire := .native 3 4 4,
        maxBytes := 4, alignment := 4, slots := 1, fixed := true, encoding := 0 }
    let nCap : Capability :=
      { storage := .zeroCopy, maxBytes := 4, alignment := 4, slots := 1, layouts := [3] }
    let nh : Handle := ⟨nRt, nCap, by decide⟩
    let p0 : Pool := (initial nh).getD { bound := (nRt, nCap), cells := [] }
    let k1 : Key := ⟨31, 0, 1⟩
    let p1 := advance nh p0 (.grant 4 m0)
    let p2 := advance nh p1 (.edit k1 (.write [1, 2, 3, 4]))
    let p3 := advance nh p2 (.edit k1 (.write [5, 6, 7, 8]))
    let p4 := ([.edit k1 .initializeTail, .edit k1 (.fill []),
      .edit k1 (.length (some 4)), .send k1 31 .normal] : List Event).foldl (advance nh) p3
    let t1 : Ticket := ⟨k1, 0⟩
    let pDrained := ([.receive 0 false .normal, .drop t1, .complete t1] : List Event).foldl
      (advance nh) p4
    let k2 : Key := ⟨31, 0, 2⟩
    let pFresh := ([.grant 4 m0, .edit k2 (.write [5, 6, 7, 8])] : List Event).foldl
      (advance nh) pDrained
    let sRt : Route :=
      { number := 32, source := src, storage := .zeroCopy, wire := .serialized,
        maxBytes := 4, alignment := 4, slots := 1, encoding := 9 }
    let sCap : Capability := { storage := .zeroCopy, maxBytes := 4, alignment := 4, slots := 1 }
    let sh : Handle := ⟨sRt, sCap, by decide⟩
    let sm0 : Message := { id := id, kind := .publish, source := src, encoding := some 9 }
    let sp0 : Pool := (initial sh).getD { bound := (sRt, sCap), cells := [] }
    let sk : Key := ⟨32, 0, 1⟩
    let sp2 := ([.grant 4 sm0, .edit sk (.write [1, 2]),
      .edit sk (.write [3, 4, 5])] : List Event).foldl (advance sh) sp0
    outcome nh p2 (.edit k1 (.write [5, 6, 7, 8])) = .unchanged ∧
    p3 = p2 ∧
    lookup nh p4 k1 = some (.shared { m0 with payload := some [1, 2, 3, 4] }) ∧
    (match lookup nh pFresh k2 with
      | some (.writer w) => w.nativeWritten && w.sample.message.payload == some [5, 6, 7, 8]
      | _ => false) = true ∧
    (match lookup sh sp2 sk with
      | some (.writer w) => !w.nativeWritten && w.sample.message.payload == some [3, 4, 5]
      | _ => false) = true := by
  decide +kernel

/-- Grant status distinguishes a fresh tenure, over-size refusal and a depleted pool.
A failed send consumes its writer and a stale retry reports a different failure. -/
theorem checked_step_regression :
    let src : Uri := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩
    let r : Route := { number := 32, source := src, storage := .zeroCopy, maxBytes := 4,
                       alignment := 4, slots := 1, encoding := 9 }
    let c : Capability := { storage := .zeroCopy, maxBytes := 4, alignment := 4, slots := 1 }
    let h : Handle := ⟨r, c, by decide⟩
    let m : Message := { id := ⟨0x03E87000,0x8000000000000001⟩, source := src, kind := .publish }
    let p : Pool := { bound := (r, c), cells := [{}] }
    let k : Key := ⟨32, 0, 1⟩
    let grantOne := stepChecked h p (.grant 4 m)
    let failed := stepChecked h grantOne.2 (.send k 33 .normal)
    grantOne.1 = .granted k ∧
      stepChecked h p (.grant 5 m) = (.code .invalidArgument, p) ∧
      (stepChecked h grantOne.2 (.grant 4 m)).1 = .code .resourceExhausted ∧
      failed.1 = .code .invalidArgument ∧ failed.2.returns = 1 ∧
      stepChecked h failed.2 (.send k 32 .normal) = (.code .failedPrecondition, failed.2) := by
  decide +kernel

end ZeroCopy

end Transport

end UPProtocol
