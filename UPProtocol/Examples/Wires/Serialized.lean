-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Wires.Serialized

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Wires.Serialized`

Relocated from `UPProtocol.Thm.Wires.Serialized` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Wires

namespace Serialized
open E2E
open Replay

/-- The fieldless frame passes all six checks but a declared allocation can still fail. -/
theorem fieldless_allocation_boundary :
    let e : XCDR2.Endpoint := ⟨[],[],8⟩
    let bs : Bytes := [0,9,0,0,0,0,0,0]
    XCDR2.decode e bs = some [] ∧ readXcdr e bs false = .error .allocationFailed :=
  ⟨rfl,rfl⟩

variable {α : Type}

-- Check identifier exclusivity and operational ceilings.
private def errOf {ε α : Type} : Except ε α → Option ε
  | .error e => some e
  | .ok _ => none

private def p12Dep : Rpc.Deployment :=
  ⟨some 0xf0e2, [(0xf006, ⟨0xf0e2, 3, 2, none, none⟩)]⟩

private def p12Comp : Composition XCDR2.Value :=
  ⟨xcdrContract ⟨[], [], 8⟩ 0xf0e2 false false, p12Dep, 0xf006, .request, 56, 56, none, none,
    ⟨p12Dep, [(0xf006, 56)], []⟩⟩

-- P12: sharing native 0xF0E2 with XCDR2 inner 0xF0E2 is refused at setup.
#guard errOf (setupCheck p12Comp) == some .deploymentInvalid

#guard !setup p12Comp

-- XV10 negative controls & unrelated deployments independence:
private def baseDep : Rpc.Deployment :=
  ⟨some 0xf0e2, [(0xf003, ⟨0xf001, 1, 1, none, none⟩), (0xf005, ⟨0xf004, 3, 2, none, none⟩)]⟩

#guard xcdrIdentifierValid baseDep [] 0xf004 2

#guard !xcdrIdentifierValid baseDep [] 0xf0e2 2

            -- collides with native
#guard !xcdrIdentifierValid baseDep [] 0xf001 2

            -- collides with counted (another format)
#guard !xcdrIdentifierValid baseDep [] 0xf005 2

            -- collides with outer serialized ID
#guard !xcdrIdentifierValid baseDep [] 0xf004 1

            -- collides with XCDR2 version 2
#guard !xcdrIdentifierValid baseDep [⟨0xf004, 9, 1⟩] 0xf004 2

 -- conflicting additional assignment
-- No agreement assigns the version, so neither version 2 nor 3 passes.
#guard !xcdrIdentifierValid ⟨none, []⟩ [] 0xf004 2 && !xcdrIdentifierValid ⟨none, []⟩ [] 0xf004 3

-- A matching standalone agreement passes; a conflicting standalone pair fails.
#guard xcdrIdentifierValid ⟨none, []⟩ [⟨0xf004, 3, 2⟩] 0xf004 2

#guard !xcdrIdentifierValid ⟨none, []⟩ [⟨0xf004, 3, 2⟩] 0xf004 3

#guard !xcdrIdentifierValid ⟨none, []⟩ [⟨0xf004, 3, 2⟩, ⟨0xf004, 3, 3⟩] 0xf004 3

-- A retained standalone entry for another identifier does not supply the missing assignment.
#guard !xcdrIdentifierValid ⟨none, []⟩ [⟨0xf00a, 3, 2⟩] 0xf004 2

-- Unrelated deployments may bind the same private ID 0xF004 to distinct formats independently.
private def otherDep : Rpc.Deployment :=
  ⟨none, [(0xf010, ⟨0xf004, 2, 1, none, none⟩)]⟩

#guard setup
  ⟨xcdrContract ⟨[], [], 8⟩ 0xf004 false false, baseDep, 0xf005, .request, 56, 56, none, none,
    ⟨baseDep, [(0xf005, 56)], []⟩⟩

private def otherRaw : Contract Bytes := bytesContract ⟨.raw, 0xf002, 1, false, false⟩

private def otherComp (k : Contract Bytes) : Composition Bytes :=
  ⟨k, otherDep, 0xf010, .request, 100, 100, none, none, ⟨otherDep, [(0xf010, 100)], []⟩⟩

-- Rebinding a valid contract's identifier invalidates its setup evidence.
#guard errOf (setupCheck (otherComp { otherRaw with encoding := 0xf004 })) == some .innerInvalid

#guard errOf (setupCheck (otherComp { otherRaw with grammar := 3 })) == some .innerInvalid

#guard errOf (setupCheck (otherComp { otherRaw with version := 2 })) == some .innerInvalid

-- Reserved, out-of-range and non-private inner identifiers are refused before `sendProtected`.
#guard [0, 0x1234, 0xe001, 0xffff, 65536].all fun i =>
  let dep : Rpc.Deployment := ⟨none, [(0xf010, ⟨i, 2, 1, none, none⟩)]⟩
  !setup (⟨{ otherRaw with encoding := i }, dep, 0xf010, .request, 100, 100, none, none,
    ⟨dep, [(0xf010, 100)], []⟩⟩ : Composition Bytes)

private def ffffDep : Rpc.Deployment := ⟨none, [(0xf006, ⟨0xffff, 2, 1, none, none⟩)]⟩

#guard ((sendProtected (⟨{ otherRaw with encoding := 0xffff }, ffffDep, 0xf006, .request, 100,
  100, none, none, ⟨ffffDep, [(0xf006, 100)], []⟩⟩ : Composition Bytes)
  ⟨0x10, 0, 0, 1, false⟩ [1] true).2).toOption == none

-- P13 / S02: DeploymentPolicy pins P_max per outer ID while allowing distinct local routeBounds.
private def rawFmt : Format := ⟨.raw, 0xf002, 1, false, false⟩

private def rawDep : Rpc.Deployment := ⟨none, [(0xf006, ⟨0xf002, 2, 1, none, none⟩)]⟩

private def rawPol : DeploymentPolicy := ⟨rawDep, [(0xf006, 100)], []⟩

private def rawComp100 : Composition Bytes :=
  ⟨bytesContract rawFmt, rawDep, 0xf006, .request, 100, 100, none, none, rawPol⟩

private def rawComp48 : Composition Bytes :=
  ⟨bytesContract rawFmt, rawDep, 0xf006, .request, 48, 100, none, none, rawPol⟩

private def rawCompLocal60 : Composition Bytes :=
  ⟨bytesContract rawFmt, rawDep, 0xf006, .request, 100, 60, none, none, rawPol⟩

#guard (setupUnderPolicy rawPol rawComp100).isOk

#guard errOf (setupUnderPolicy rawPol rawComp48) == some .ceilingPolicyMismatch

#guard (setupUnderPolicy rawPol rawCompLocal60).isOk

#guard rawComp100.declaredMaxLength == none

#guard rawCompLocal60.outerCeiling == 60

-- The operational setup, emitters and receivers all require the policy ceiling.
-- The 48/100 pair under one policy registering `(0xF006, 100)`: only 100 operates.
#guard setup rawComp100 && !setup rawComp48 && setup rawCompLocal60

#guard errOf (setupCheck rawComp48) == some .ceilingPolicyMismatch

-- Missing, duplicate and mismatched ceilings are refused; distinct local bounds `B` are allowed.
#guard errOf (setupCheck {rawComp100 with policy := ⟨rawDep, [], []⟩}) ==
  some .ceilingPolicyMismatch

#guard errOf (setupCheck {rawComp100 with policy := ⟨rawDep, [(0xf006, 100), (0xf006, 48)], []⟩})
  == some .deploymentInvalid

#guard errOf (setupCheck {rawComp100 with policy := ⟨rawDep, [(0xf006, 48)], []⟩}) ==
  some .ceilingPolicyMismatch

#guard errOf (setupCheck {rawComp100 with policy := ⟨p12Dep, [(0xf006, 100)], []⟩}) ==
  some .deploymentInvalid

-- WR9A isolated setup-refusal guards (arithmetic overflow, 2^32 - 1 Length, P_max, equality, B):
private def boundedContract (m : Nat) : Contract Bytes :=
  bytesContractUpTo rawFmt m

private def boundedComp (m pmax b : Nat) : Composition Bytes :=
  ⟨boundedContract m, rawDep, 0xf006, .topic, pmax, b, none, none, ⟨rawDep, [(0xf006, pmax)], []⟩⟩

#guard errOf (setupCheck (boundedComp 65504 200000 200000) (some 65535)) ==
  some .extentArithmeticOverflow

#guard errOf (setupCheck (boundedComp (2^32 - 32) (2^32 - 1) (2^32 - 1)) (some (2^64 - 1))) ==
  some .lengthFieldOverflow

#guard errOf (setupCheck (boundedComp 69 100 200) none) == some .exceedsCompositionMax

#guard (setupCheck (boundedComp 68 100 200) none).isOk

#guard (setupCheck (boundedComp (2^32 - 33) (2^32 - 1) (2^32 - 1)) (some (2^64 - 1))).isOk

-- B < P_max with M + H <= P_max is NOT misclassified as a P_max failure:
#guard (setupCheck (boundedComp 68 100 60) none).isOk

#guard (boundedComp 68 100 60).declaredMaxLength == some 100

#guard (boundedComp 68 100 60).attainableOutputMax == 60

-- Response reservations and admitted bounds cover every body branch.
private def countedFmt : Format := ⟨.counted, 0xf001, 1, false, false⟩

-- Counting includes the length word, even under a small route ceiling.
private def countedRequest (k : Contract Bytes) : Composition Bytes :=
  ⟨k, baseDep, 0xf003, .request, 100, 100, none, none, ⟨baseDep, [(0xf003, 100)], []⟩⟩

private def fullCount := countedRequest (bytesContract countedFmt)

private def smallCount := countedRequest (bytesContractUpTo countedFmt 48)

#guard fullCount.inner.maximum == some 4294967299 && fullCount.declaredMaxLength == some 4294967347

#guard errOf (structuralCheck fullCount) == some .lengthFieldOverflow

#guard errOf (setupCheck fullCount) == some .lengthFieldOverflow

#guard setup smallCount && smallCount.declaredMaxLength == some 100

#guard smallCount.inner.grammarMax == fullCount.inner.grammarMax

#guard ((sendProtected smallCount ⟨1,0,8,0,false⟩ (List.replicate 48 7) true).2.toOption.map
  List.length) == some 100

#guard (smallCount.inner.encode (List.replicate 49 7)).isNone

#guard ((render .counted (List.replicate 49 7)).bind smallCount.inner.decode).isNone

private def respDep (e c : Option Format) : Rpc.Deployment :=
  ⟨none, [(0xf006, ⟨0xf002, 2, 1, e.map Format.grammarId, c.map Format.grammarId⟩)]⟩

private def resp (e c : Option Format) (inMax : Option Nat := none) : Composition Bytes :=
  ⟨{ bytesContract rawFmt with maximum := some 8, maxInput := inMax }, respDep e c, 0xf006,
    .response, 100, 100, e, c, ⟨respDep e c, [(0xf006, 100)], []⟩⟩

private def errReply : Reply := ⟨1, 1, ⟨0, 1⟩, 1, .invalidArgument, 0⟩

private def okReply : Reply := ⟨1, 1, ⟨0, 1⟩, 0, .ok, 0⟩

#guard setup (resp (some rawFmt) none) && setup (resp none none) &&
  setup (resp (some countedFmt) none)

-- The mathematical success maximum stays `M + H = 56`; the physical maxima reach the ceiling.
#guard (resp (some rawFmt) none).declaredMaxLength == some 56

#guard reservation (resp (some rawFmt) none) == 100

#guard (resp (some rawFmt) none).admittedInputMax == 100

#guard (resp (some countedFmt) none).admittedInputMax == 100

-- Header-only detail: `H` alone, so the success branch decides.
#guard reservation (resp none none) == 56 && (resp none none).admittedInputMax == 56

-- Asymmetric evolved input (`maxInput = 16`) versus writer output (`maximum = 8`).
#guard (resp none none (some 16)).admittedInputMax == 64 &&
  (resp none none (some 16)).attainableOutputMax == 56

-- A raw nine-byte error detail sends 57 bytes; the exact cap 100 passes; cap + 1 is refused.
#guard ((Serialized.emitReply (resp (some rawFmt) none) errReply
  (.detail (some (List.replicate 9 0))) true).toOption.map List.length) == some 57

#guard ((Serialized.emitReply (resp (some rawFmt) none) errReply
  (.detail (some (List.replicate 52 0))) true).toOption.map List.length) == some 100

#guard errOf (Serialized.emitReply (resp (some rawFmt) none) errReply
  (.detail (some (List.replicate 53 0))) true) == some .extent

#guard ((Serialized.emitReply (resp none none) errReply (.detail none) true).toOption.map
  List.length) == some 48

-- The actual grammar checks still apply: a nine-byte success value exceeds `M = 8`.
#guard errOf (Serialized.emitReply (resp (some rawFmt) none) okReply
  (.value (List.replicate 9 0)) true) == some .extent

-- Response path: the one-byte Value pair under one policy registering
-- `(0xF006, 100)` through setup, emit and receive. Only the registered ceiling operates.
private def rawResp (pmax : Nat) : Composition Bytes :=
  ⟨bytesContract rawFmt, respDep none none, 0xf006, .response, pmax, 100, none, none,
    ⟨respDep none none, [(0xf006, 100)], []⟩⟩

private def cl : Rpc.Client :=
  { tenure := ⟨1, 7, 0⟩, plan := ⟨⟨.response, 1, none, .explicitNone⟩, [], .unconfigured⟩,
    clientID := 1, sent := ⟨0, 1⟩, deadline := 20 }

private def onePkt : Rpc.Packet := ⟨List.replicate 49 0, ⟨"s", 1, 1, 1, 1⟩, none, 0xf006, true⟩

#guard setup (rawResp 100) && !setup (rawResp 48)

#guard errOf (setupCheck (rawResp 48)) == some .ceilingPolicyMismatch

#guard (Serialized.emitReply (rawResp 100) okReply (.value [1]) true).isOk

#guard errOf (Serialized.emitReply (rawResp 48) okReply (.value [1]) true) == some .encoding

#guard errOf (checkReply cl (rawResp 48) onePkt true) == some .setup

#guard errOf (checkReply cl (rawResp 100) onePkt true) != some .setup

-- The named tuple check precedes body dispatch in the serialized producer.
#guard errOf (Serialized.emitReply (resp (some rawFmt) none) {okReply with result := 4}
  (.value [1]) true) == some (.fieldOutOfRange .result)

#guard errOf (Serialized.emitReply (resp (some rawFmt) none) {errReply with status := .ok}
  (.detail none) true) == some (.fieldOutOfRange .status)

#guard errOf (Serialized.emitReply (resp (some rawFmt) none) {errReply with result := 2}
  (.detail none) true) == some (.fieldOutOfRange .status)

#guard errOf (Serialized.emitReply (resp (some rawFmt) none) errReply (.value [1]) true) ==
  some .response

-- XE17 (`req~wire-xcdr2-fewer-fields-defaulted~3`): allocation failure on valid shorter writer
-- produces `.error .allocationFailed` with no defaulted value published.
private def xe17Ep : XCDR2.Endpoint :=
  { reader := [⟨"a", .boolean, [], true, none⟩, ⟨"b", .u16, [], false, some [0x12, 0x34]⟩]
    alternatives := [[⟨"a", .boolean, [], true, none⟩]], maxSize := 64 }

private def xe17Frame : Bytes := [0, 9, 0, 3, 1, 0, 0, 0, 1, 0, 0, 0]

#guard (readXcdr xe17Ep xe17Frame true).toOption == some [[1], [0x12, 0x34]]

#guard errOf (readXcdr xe17Ep xe17Frame false) == some .allocationFailed

-- This two-value grammar is independent of baseDep's XCDR2 use of 0xf004.
private def sparse : Contract Bool :=
  { valid := true, encoding := 0xf004, minimum := 1, maximum := some 3
    encode := fun v => some (if v then [1,2,3] else [0])
    decode := fun b => if b == [1,2,3] then some true else if b == [0] then some false else none
    allocateWrite := false, allocateRead := false, grammar := 17, version := 1
    binding := ⟨0xf004, 17, 1⟩ }

private def sparseDep : Rpc.Deployment := ⟨none, [(0xf015, ⟨0xf004,17,1,none,none⟩)]⟩

private def sparseComp (b : Nat) : Composition Bool :=
  ⟨sparse, sparseDep, 0xf015, .request, 51, b, none, none, ⟨sparseDep, [(0xf015,51)], []⟩⟩

private def sparseSend (bound : Nat) (v : Bool) :=
  (sendProtected (sparseComp bound) ⟨1,0,8,0,false⟩ v true).2

#guard [true,false].all fun b => (sparse.encode b).bind sparse.decode == some b

#guard setup (sparseComp 50) && reservation (sparseComp 50) == 50

#guard (sparseComp 50).declaredMaxLength == some 51

#guard (sparseSend 50 false).toOption.map List.length == some 49

#guard errOf (sparseSend 50 true) == some .extent

#guard (sparseSend 51 true).toOption.map List.length == some 51

-- Use the real derived server Data-ID and recompute the CRC after each edit.
private def server : RawSource := ⟨"server.example",13107,3,2,257⟩

private def method : RouteKey := ⟨.response,257,none,.explicitNone⟩

private def caller : Rpc.Client :=
  { tenure := ⟨257,7,1⟩, clientID := 0x7bf89893, deadline := 30
    sent := ⟨0x000102030405,0x0102030405060708090a⟩
    plan := ⟨method,[⟨"sender",server,method,.ofLocality method.locality⟩],
      .ofLocality method.locality⟩ }

private def response : Reply := ⟨0xd3bf92a1,caller.clientID,caller.sent,0,.ok,0⟩

private def ordinary := {response with result := 1, status := .invalidArgument}

private def packet (r : Reply) (body : Bytes) (status : Int32 := 0) : Rpc.Packet :=
  let front := (replyHeader r (48 + body.length)).toOption.getD []
  ⟨front ++ writeBE 8 (crc (front ++ body)).toNat ++ body, server, some status, 0xf005, true⟩

private def xcResponse (e : XCDR2.Endpoint) (cap bound : Nat) : Composition XCDR2.Value :=
  ⟨xcdrContract e 0xf004 false false, baseDep, 0xf005, .response, cap, bound, none, none,
    ⟨baseDep, [(0xf005,cap)], []⟩⟩

private def fieldless := xcResponse ⟨[],[],8⟩ 100 100

private def checkedAt30 (p : Rpc.Packet) :=
  receiveReplyClocked caller caller.tenure fieldless p ⟨some 30,none,some 0,true⟩ true

private def charged (p : Rpc.Packet) (why : Rpc.Failure) : Bool :=
  let r := checkedAt30 p
  r.result.bind errOf == some why && r.charge == some (Rpc.debit method why)

private def goodPacket := packet response (XCDR2.frame [])

#guard fieldless.admittedInputMax == 56 && fieldless.outerCeiling == 100

#guard (checkedAt30 goodPacket).result.bind Except.toOption == some (.value [])

#guard (checkedAt30 (packet ordinary [] 3)).result.bind Except.toOption ==
  some (.ordinary .invalidArgument none)

-- Both sides of 56 have the same corruption cause and debit. Malformed success is inner input.
#guard [1,9].all fun n =>
  let p := packet ordinary (List.replicate n 1) 3
  p.bytes.length == 48 + n && integrity .response p.bytes (p.bytes.drop 48) true &&
    charged p (.wire .corrupt) && (checkedAt30 p).charge.map (·.counter) == some .e2e &&
    charged (packet response (List.replicate n 1)) .invalidInput

-- Competing exclusions, numerical identity, echo, status and malformed grammar.
private def badEcho := {response with client := 0, sent := ⟨1,2⟩}

private def badID := {badEcho with server := 0}

private def longBody : Bytes := List.replicate 9 1

#guard charged (packet {ordinary with server := 0, client := 0} longBody 17) (.wire .corrupt)

#guard charged (packet {ordinary with server := 0, client := 0} (List.replicate 53 1) 17) .encoding

#guard charged (packet badID longBody 17) (.wire .undeclaredID)

#guard charged (packet badEcho longBody 17) .misaddressed

#guard charged (packet {response with sent := ⟨1,2⟩} longBody 17) .stale

#guard charged (packet {response with sent := {caller.sent with counter := 1}} longBody 17)
  .wrongCall

#guard charged (packet response longBody 17) .outerStatus

#guard charged {goodPacket with bytes := goodPacket.bytes.set 0 0} (.wire .corrupt)

-- A wall failure closes the tied call. Missing membership wins even then.
private def failedClock (p : Rpc.Packet) :=
  receiveReplyClocked caller caller.tenure fieldless p ⟨none,none,none,true⟩ true

#guard (failedClock goodPacket).charge.isNone &&
  (failedClock goodPacket).result.bind errOf == some .clockFailure &&
  (failedClock goodPacket).update.timeout == some .deadline

#guard (failedClock {goodPacket with sender := {server with authority := ""}}).charge ==
  some (Rpc.debit method .membership)

#guard (receiveReply caller caller.tenure fieldless goodPacket 31 true).charge ==
  some (Rpc.debit method .ttl)

-- Clamping an aligned 12/16-byte grammar to 13 leaves a sizing gap.
private def xField : XCDR2.Field := {name := "x", kind := .u8}

private def yField : XCDR2.Field := {name := "y", kind := .u32}

private def evolved : XCDR2.Endpoint := ⟨[xField], [[xField,yField]], 16⟩

private def evolvedComp := xcResponse evolved 64 61

#guard setup evolvedComp && evolvedComp.admittedInputMax == 61 && reservation evolvedComp == 60

#guard (XCDR2.writers evolved).map XCDR2.extent == [12,16]

#guard !setup {evolvedComp with routeBound := 59}

private def evolvedPacket := packet response (XCDR2.frame [5,0,0,0,1,0,0,0])

private def evolvedAt (bound : Nat) (p : Rpc.Packet) :=
  receiveReply caller caller.tenure {evolvedComp with routeBound := bound} p 30 true

#guard (evolvedAt 61 (packet response (XCDR2.frame [5]))).result.bind Except.toOption ==
  some (.value [[5]])

#guard (evolvedAt 61 (packet response (List.replicate 13 0))).result.bind errOf ==
  some .invalidInput

#guard evolvedPacket.bytes.length == 64

#guard (evolvedAt 61 evolvedPacket).result.bind errOf == some .encoding

#guard (evolvedAt 64 evolvedPacket).result.bind Except.toOption == some (.value [[5]])

namespace HammerFixA1

private def inner : Contract Bytes :=
  { valid := true, encoding := 0xF001, grammar := Codec.raw.grammar, version := 1, minimum := 0
    maximum := none, maxInput := some 4, grammarMax := none, allocateWrite := false
    allocateRead := false, encode := fun bs => some bs, decode := fun bs => some bs
    binding := ⟨0xF001, Codec.raw.grammar, 1⟩ }

private def dep : Rpc.Deployment :=
  { native := none, serialized := [(0xF010, ⟨0xF001, Codec.raw.grammar, 1, none, none⟩)] }

private def pol : DeploymentPolicy := { deployment := dep, ceilings := [(0xF010, 100)] }

private def comp : Composition Bytes :=
  { inner, deployment := dep, outer := 0xF010, kind := .topic, maxExtent := 100
    routeBound := 100, policy := pol }

private def dualFault : Composition Bytes :=
  { comp with outer := 0xF001, policy := { deployment := dep, ceilings := [(0xF010, 80)] } }

/-- Regression on the fixture: both setup entry points name
`.unassignedOuter` for the dual fault, and the bounded setup refuses `P_max = 100` against a
10-octet extent arithmetic. -/
theorem h2_07bc_setup_regression :
    setupCheck dualFault = .error .unassignedOuter ∧
    setupUnderPolicy dualFault.policy dualFault = .error .unassignedOuter ∧
    setupCheckBounded comp (some 10) = .error .extentArithmeticOverflow ∧
    setupCheckBounded comp (some 100) = .ok () :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Pre-decode boundary on the fixture: the 32-octet topic header plus
`maxInput = 4` admits 36 octets. A committed refusal-free 37-octet frame is refused as
`.invalidInput` with one element debit and the same result for every decoder, so the decode
branch is not entered; a 36-octet frame hands the decoder its 4-octet body. -/
theorem h2_07a_predecode_boundary_regression :
    comp.branchMax comp.inner.effectiveMaxInput = 36 ∧
    (∀ (dec₁ dec₂ : Bytes → Except Rpc.Failure Bytes) (t : Replay.Table) (a : Replay.Arrival)
        (outer : Nat) (present available : Bool) (j : Replay.Result),
      (receiptOf t (ingress comp t a outer present)).stage = .committed j →
      j.refusal = none → a.payload.length = 37 →
      receiveValueCheckedWith dec₁ comp t a outer present =
          receiveValueCheckedWith dec₂ comp t a outer present ∧
        receiveValueChecked comp t a outer present available =
          receiveValueCheckedWith dec₁ comp t a outer present ∧
        (receiveValueCheckedWith dec₁ comp t a outer present).readback =
          some (.error .invalidInput) ∧
        (receiveValueCheckedWith dec₁ comp t a outer present).charge =
          some (Rpc.debit t.plan.key .invalidInput)) ∧
    (∀ (dec : Bytes → Except Rpc.Failure Bytes) (t : Replay.Table) (a : Replay.Arrival)
        (outer : Nat) (present : Bool) (j : Replay.Result),
      (receiptOf t (ingress comp t a outer present)).stage = .committed j →
      j.refusal = none → a.payload.length = 36 →
      (receiveValueCheckedWith dec comp t a outer present).readback =
        some (dec (a.payload.drop 32))) := by
  have hmax : comp.branchMax comp.inner.effectiveMaxInput = 36 := by decide
  refine ⟨hmax, ?_, ?_⟩
  · intro dec₁ dec₂ t a outer present available j hc hr hl
    have hb : a.payload.length > comp.branchMax comp.inner.effectiveMaxInput := by omega
    have hc' : (receiveValueChecked comp t a outer present available).receipt.stage = .committed j :=
      hc
    refine ⟨receiveValueCheckedWith_over_decoder_independent dec₁ dec₂ comp t a outer present j
        hc hr hb,
      receiveValueChecked_over_decoder_free dec₁ comp t a outer present available j hc' hr hb,
      ?_, ?_⟩ <;>
      simp [receiveValueCheckedWith_over dec₁ comp t a outer present j hc hr hb]
  · intro dec t a outer present j hc hr hl
    have hb : a.payload.length ≤ comp.branchMax comp.inner.effectiveMaxInput := by omega
    exact receiveValueCheckedWith_within_decodes dec comp t a outer present j hc hr hb

end HammerFixA1

end Serialized

end Wires

end UPProtocol
