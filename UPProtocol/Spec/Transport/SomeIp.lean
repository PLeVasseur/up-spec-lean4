import UPProtocol.Spec.Transport.Classic

/-!
# SOME/IP service images, wire fields and inbound admission

## Main definitions

`Table`, `conflict`, `translate`, `checkContract`, `parse`, `answerSlot`, `inbound`.

## Main theorems

See `UPProtocol.Thm.Transport.SomeIp` for proofs of the following results.
`table_round_trip`, `generated_echo`, `error_zero_refused`, `commstatus_defaults`,
`commstatus_defaults_all`.

## up-spec References

* `up-l1/bindings/someip/stock-profile-and-identifiers.adoc`
  * `dsn~up-transport-someip-identifiers~1`
  * `dsn~up-transport-someip-id-table-duplicate-refusal-named~1`
  * `dsn~up-transport-someip-id-table-method-range-refusal-named~1`
* `up-l1/bindings/someip/uuids.adoc`
  * `dsn~up-transport-someip-request-correlation~1`
  * `dsn~up-transport-someip-association-without-affinity-refusal-named~1`
  * `dsn~up-transport-someip-association-connectionless-refusal-named~1`
* `up-l1/bindings/someip/service-translation-send.adoc`
  * `req~up-transport-someip-route-unrestricted-refusal-named~1`
  * `req~up-transport-someip-route-overpromise-refusal-named~1`
* `up-l1/bindings/someip/message-type-and-status.adoc`
  * `dsn~up-transport-someip-commstatus-mapping~3`
* `up-l1/bindings/someip/inbound-admission.adoc`
  * `dsn~up-transport-someip-inbound-admission-stop-first~1`
  * `dsn~up-transport-someip-in1-short-length-ignored~2`
  * `dsn~up-transport-someip-in1-incomplete-withheld~2`
  * `dsn~up-transport-someip-in1-uncompletable-discarded~2`
  * `dsn~up-transport-someip-control-units~1`
  * `dsn~up-transport-someip-sd-path-check-order~1`
* `up-l3/usubscription/v4/someip-sd.adoc`
  * `dsn~up-transport-someip-sub-selector-policy~3`
  * `dsn~up-transport-someip-sub-selector-correlation~2`
-/

namespace UPProtocol.Transport.SomeIp

/-- Identifier fields remain disjoint even when numeric values coincide. -/
inductive Field where
  /-- Service identifier. -/
  | service
  /-- Discovery instance identifier. -/
  | instanceId
  /-- Interface version. -/
  | major
  /-- Method identifier. -/
  | method
  /-- Event identifier. -/
  | event
  deriving DecidableEq

/-- UUri domain before any translation. -/
def sourceDomain : Field → Nat → Bool
  | .service, x => x < 65535
  | .instanceId, x => 0 < x && x < 65535
  | .major, x => x < 255
  | .method, x => 0 < x && x < 32768
  | .event, x => 32768 ≤ x && x < 65535

/-- Stock wire domain excludes the reserved identifiers. -/
def wireDomain (f : Field) (x : Nat) : Bool :=
  sourceDomain f x && match f with
    | .service => 0 < x && x ≤ 0xFFFD
    | .method => x != 0x7FFF
    | .event => x != 0x8000
    | _ => true

/-- One field of a deployed service. Direct uses are a set, exceptions are not. -/
structure Table where
  /-- Identifier field in this service. -/
  field : Field
  /-- Deployed direct uses. -/
  direct : List Nat
  /-- Explicit source and image pairs. -/
  exceptions : List (Nat × Nat) := []
  deriving DecidableEq

/-- Combine direct and exceptional images before checking for collisions. -/
def Table.rows (t : Table) : List (Nat × Nat) :=
  t.exceptions ++ t.direct.eraseDups.map (fun x => (x,x))

/-- One invalid row (no partner) or two rows with a common source or image. -/
abbrev TableFault := (Nat × Nat) × Option (Nat × Nat)

/-- Visit each pair once. A range fault never hides a collision involving the same row. -/
def tableFaults (f : Field) : List (Nat × Nat) → List TableFault
  | [] => []
  | x :: xs =>
    let invalid := if sourceDomain f x.1 && wireDomain f x.2 then [] else [(x,none)]
    let partners := xs.filter fun y => x.1 == y.1 || x.2 == y.2
    invalid ++ partners.map (fun y => (x,some y)) ++ tableFaults f xs

/-- Lookup only needs the first fault. Setup reports all witnesses for the table. -/
def conflict (f : Field) (rows : List (Nat × Nat)) : Option TableFault :=
  (tableFaults f rows).head?

/-- Public forward and inverse lookup use the same checked finite graph. -/
def translate (t : Table) (inverse : Bool) (x : Nat) : Option Nat := do
  guard ((conflict t.field t.rows).isNone)
  if inverse then (t.rows.map Prod.swap).lookup x else t.rows.lookup x

/-- Network location including the transport endpoint, separate from a UUri authority. -/
structure Endpoint where
  /-- IP address or configured host label. -/
  host : String
  /-- Transport port. -/
  port : UInt16
  deriving DecidableEq

/-- The global agreement determines both client identity and the remote endpoint. -/
structure Client where
  /-- Full concrete reply address. -/
  uri : Uri
  /-- Agreed client endpoint. -/
  remote : Endpoint
  /-- Assigned wire Client ID. -/
  id : UInt16
  deriving DecidableEq

/-- Per-scope protection selected at setup. -/
inductive Boundary where
  /-- Raw declaration with no explicit selection. Rejected for sending requests. -/
  | missing
  /-- Reuse at next cycle. -/
  | cycle
  /-- No reuse on the same connection. -/
  | association
  /-- Exclude through elapsed D. -/
  | bound (delay : Nat)
  deriving DecidableEq

/-- Slot absence demands no bytes. Presence permits zero bytes with a fixed encoding. -/
structure Slot where
  /-- Fixed encoding, absent for no body. -/
  encoding : Option Nat := none
  /-- Maximum body length. -/
  limit : Nat := 0
  deriving DecidableEq

/-- Inbound slot is a partial inverse into a presence-aware body. -/
def Slot.decode (s : Slot) (bs : Bytes) : Option (Option Bytes) :=
  if bs.length > s.limit || (s.encoding.isNone && !bs.isEmpty) then none
  else some (s.encoding.map fun _ => bs)

/-- Outbound slot checks presence, identifier and the declared byte limit. -/
def Slot.accepts (s : Slot) (m : Message) : Bool :=
  m.encoding == s.encoding && s.decode m.bytes == some m.payload

/-- Per-method or event agreement including direction-specific slots and policy. -/
structure Contract where
  /-- Bound service endpoint. -/
  server : Endpoint
  /-- Method or event UUri including deployment instance. -/
  address : Uri
  /-- Request, Publish or Notification. -/
  kind : UMessageType := .request
  /-- Per-field identifier relations. -/
  tables : List Table := []
  /-- Network-wide client agreement. -/
  clients : List Client := []
  /-- Permitted Notification event destinations. -/
  recipients : List Uri := []
  /-- Authority-to-subscriber-endpoint mapping for Publish events with an optional sink. -/
  publishEndpoints : List (String × List Endpoint) := []
  /-- Event notifies a field. -/
  fieldNotifier : Bool := false
  /-- Deployment supports per-message subset selection. -/
  subsetSending : Bool := false
  /-- Require active Session IDs for events. -/
  eventSessions : Bool := false
  /-- Stream domain assigned by the deployment. Equal keys share a cursor, including for TP. -/
  eventDomain : Nat := 0
  /-- Request or event body contract. -/
  input : Slot := {}
  /-- Successful response body contract. -/
  success : Slot := {}
  /-- Optional modelled-error contract. -/
  failure : Option Slot := none
  /-- Reconstructed lifetime in milliseconds. -/
  ttl : Nat := 500
  /-- Reconstructed priority. -/
  priorityOverride : Option UPriority := none
  /-- Optional declared expiry code. -/
  expiry : Option UInt8 := none
  /-- Inbound interface-specific (`0x20..0x3F`) or stronger `E_NOT_OK` (`0x01`) status mappings. -/
  codes : List (UInt8 × UCode) := []
  /-- Designated outbound interface-specific (`0x20..0x3F`) return code per non-`Ok` `UCode`
  (`dsn~up-transport-someip-commstatus-mapping~3`). -/
  outboundCodes : List (UCode × UInt8) := []
  /-- Permit legacy E_NOT_READY. -/
  legacyReady : Bool := false
  /-- Allow loss of token and permission level. -/
  lossDeclared : Bool := false
  /-- Stack supports segmentation. -/
  segment : Bool := false
  /-- Unsegmented byte limit. -/
  maxBody : Nat := 1392
  /-- Session reuse policy. -/
  boundary : Boundary := .missing
  /-- Peer contract guarantees answer affinity. -/
  affinity : Bool := false
  /-- The deployed stack actually provides transport associations. -/
  connections : Bool := false
  deriving DecidableEq

/-- Reconstruct event and request priority from distinct stock defaults. -/
def Contract.priority (c : Contract) : UPriority :=
  c.priorityOverride.getD (if c.kind == .request then .cs4 else .cs1)

/-- An express affinity agreement itself selects association. TCP alone never does. -/
def Contract.reuse (c : Contract) : Boundary :=
  if c.affinity then .association else c.boundary

/-- Subscriber endpoints mapped by the contract for a Publish sink's authority (non-empty). -/
def Contract.selectedEndpoints (c : Contract) (authority : String) : Option (List Endpoint) :=
  match c.publishEndpoints.lookup authority with
  | some eps => if eps.isEmpty then none else some eps
  | none => none

/-- Direct use inventory for the one deployed address plus declared sibling uses. -/
def deployed (c : Contract) (t : Table) : Table :=
  let u := c.address
  let v := match t.field with
    | .service => some u.service
    | .instanceId => some u.instanceId
    | .major => some u.major
    | .method => if c.kind == .request then some u.resource else none
    | .event => if c.kind == .request then none else some u.resource
  match v with
  | none => t
  | some x =>
    if (t.exceptions.lookup x).isSome then t else { t with direct := x :: t.direct }

/-- Merge mandatory direct uses before checking injectivity and selecting an image. -/
def mapped (c : Contract) (f : Field) (x : Nat) : Option Nat :=
  match c.tables.find? (·.field == f) with
  | none => Option.guard (wireDomain f) x
  | some t => translate (deployed c t) false x

/-- One service instance's discovery identity and header fields. -/
structure Image where
  /-- Service ID. -/
  service : UInt16
  /-- Discovery instance. -/
  instanceId : UInt16
  /-- Interface version. -/
  major : UInt8
  /-- Method or Event ID. -/
  resource : UInt16
  deriving DecidableEq

/-- A wire image includes discovery context. Every narrowing follows a domain check. -/
def image (c : Contract) : Option Image := do
  let u := c.address
  guard u.concrete
  let service ← mapped c .service u.service
  let inst ← mapped c .instanceId u.instanceId
  let major ← mapped c .major u.major
  let field := if c.kind == .request then Field.method else .event
  let resource ← mapped c field u.resource
  return ⟨UInt16.ofNat service,UInt16.ofNat inst,UInt8.ofNat major,UInt16.ofNat resource⟩

/-- Stable identity of a forwarding leg onto a fixed service method or event. -/
structure RouteId where
  /-- Fixed service address. -/
  scope : Uri
  /-- Deployment identifier unique within that address. -/
  leg : Nat
  deriving DecidableEq

/-- The method and all affected wire scopes, before any connection is opened. -/
structure AssociationScope where
  /-- Deployed method identity. -/
  address : Uri
  /-- Server endpoint shared by these scopes. -/
  server : Endpoint
  /-- Every Client ID bound to this contract. -/
  clients : List UInt16
  deriving DecidableEq

/-- Obtain the diagnostic directly from the contract being checked. -/
def Contract.associationScope (c : Contract) : AssociationScope :=
  ⟨c.address,c.server,c.clients.map Client.id⟩

/-- Typed setup diagnostics preserve the offending rows, route, scope or client entries. -/
inductive SetupError where
  /-- Invalid row or collision in the combined direct and exceptional graph. -/
  | table (field : Field) (row : Nat × Nat) (other : Option (Nat × Nat))
  /-- Multiple witnesses in traversal order, including overlapping faults. -/
  | tableFaults (field : Field) (faults : List TableFault)
  /-- Two declarations for a single identifier field. -/
  | duplicateField (field : Field)
  /-- Conflicting network client entries. -/
  | collision (first second : Client)
  /-- Malformed client address. -/
  | client (entry : Client)
  /-- Service, method or event declaration invalid. -/
  | address (uri : Uri)
  /-- RPC scope with no explicit reuse declaration. -/
  | boundary (scope : Uri)
  /-- Scope with no usable delivery method. -/
  | delivery (scope : Uri)
  /-- Answer affinity missing. -/
  | affinity (scope : AssociationScope)
  /-- The selected stack is connectionless. -/
  | connectionless (scope : AssociationScope)
  /-- Slot or request settings invalid for the named scope. -/
  | slot (scope : Uri)
  /-- Status agreement invalid for the named scope. -/
  | status (scope : Uri)
  /-- Express affinity together with a conflicting explicit reuse selection. -/
  | boundaryConflict (scope : Uri)
  /-- The scope is absent from the declared forwarding route inventory. -/
  | route (scope : Uri)
  /-- A duplicate forwarding leg or one targeting the wrong service. -/
  | invalidRoute (route : RouteId)
  /-- A slot encoding outside the separate deployment allowlist. -/
  | slotEncoding (scope : Uri) (value : Nat)
  /-- A forwarding leg names an encoding absent from the fixed service. -/
  | encoding (route : RouteId) (value : Nat)
  /-- Unrestricted opaque forwarding promise. -/
  | opaque (route : RouteId)
  /-- Unachievable end-to-end preservation. -/
  | promise (route : RouteId)
  deriving DecidableEq

/-- Preserve the exact witness produced by the table check, including implicit direct uses. -/
def tableError : List Table → Option SetupError
  | [] => none
  | t :: ts =>
    match tableFaults t.field t.rows with
    | [] =>
      if ts.any (·.field == t.field) then some (.duplicateField t.field)
      else tableError ts
    | [(x,y)] => some (.table t.field x y)
    | faults => some (.tableFaults t.field faults)

/-- Standalone contract checks use leg zero. Deployment checks each declared leg by name. -/
def promiseError (id : RouteId) (opaqueForward endToEnd : Bool) : Option SetupError :=
  if opaqueForward then some (.opaque id)
  else if endToEnd then some (.promise id)
  else none

/-- A network-wide check rejects duplicate IDs even across endpoints. -/
def clientError : List Client → Option SetupError
  | [] => none
  | x :: xs =>
    if !x.uri.concrete || x.uri.resource != 0 then some (.client x)
    else match xs.find? (fun y => x.id == y.id || x.uri == y.uri) with
      | some y => some (.collision x y)
      | none => clientError xs

/-- Check the declared profile at setup, before any invocation-level OutOfRange. -/
def checkContract (c : Contract) (opaqueForward := false) (endToEnd := false) :
    Option SetupError :=
  if let some e := tableError (c.tables.map (deployed c)) then some e
  else if let some e := clientError c.clients then some e
  else if (image c).isNone || ![.request,.publish,.notification].contains c.kind then
    some (.address c.address)
  else if c.kind == .notification && (c.recipients.isEmpty ||
      (!c.subsetSending && c.recipients.length > 1) ||
      (c.fieldNotifier && (c.subsetSending || c.recipients.length != 1)) ||
      !c.recipients.all (fun u => u.concrete && u.resource == 0)) then some (.address c.address)
  else if !decide (c.publishEndpoints.map Prod.fst).Nodup then some (.address c.address)
  else if c.kind == .request && c.reuse == .missing then some (.boundary c.address)
  else if c.affinity && !(c.boundary == .missing || c.boundary == .association) then
    some (.boundaryConflict c.address)
  else if c.reuse == .association && !c.affinity then some (.affinity c.associationScope)
  else if c.reuse == .association && !c.connections then some (.connectionless c.associationScope)
  else if c.priority == .unspecified then some (.slot c.address)
  else if c.ttl ≥ 2^32 || (c.kind == .request && (c.ttl == 0 || !c.priority.isRpcEligible)) ||
      (c.input :: c.success :: c.failure.toList).any (fun s => s.encoding.getD 0 > 65535) ||
      c.failure.any (·.encoding.isNone) then some (.slot c.address)
  else if c.expiry.any (fun x => x != 1 && (x < 32 || x ≥ 64)) ||
      c.codes.any (fun (k,v) =>
      v == .ok || !(k == 1 || (32 ≤ k && k < 64))) ||
      !decide (c.codes.map Prod.fst).Nodup ||
      c.outboundCodes.any (fun (v,k) => v == .ok || !(32 ≤ k && k < 64)) ||
      !decide (c.outboundCodes.map Prod.fst).Nodup then some (.status c.address)
  else promiseError ⟨c.address,0⟩ opaqueForward endToEnd

/-- Header plus payload, in host-order mathematical fields. -/
structure Wire where
  /-- Service ID. -/
  service : UInt16
  /-- Method or Event ID. -/
  resource : UInt16
  /-- SOME/IP length including RequestID and the next four bytes. -/
  length : UInt32 := 8
  /-- Client ID. -/
  client : UInt16
  /-- Session ID. -/
  session : UInt16
  /-- Protocol version. -/
  protocol : UInt8 := 1
  /-- Interface version. -/
  major : UInt8
  /-- Message type byte. -/
  kind : UInt8
  /-- Return code. -/
  code : UInt8 := 0
  /-- Payload following the fixed header. -/
  body : Bytes := []
  deriving DecidableEq

/-- Serialize an exact SOME/IP image in network byte order. -/
def Wire.bytes (w : Wire) : Bytes :=
  (little 2 w.service.toNat).reverse ++ (little 2 w.resource.toNat).reverse ++
  (little 4 w.length.toNat).reverse ++ (little 2 w.client.toNat).reverse ++
  (little 2 w.session.toNat).reverse ++ [w.protocol,w.major,w.kind,w.code] ++ w.body

/-- Extract an unsigned big-endian value from a complete header. -/
def number (bs : Bytes) (i width : Nat) : Nat :=
  ((bs.drop i).take width).foldl (fun n b => n * 256 + b.toNat) 0

/-- Decode exactly one framed unit, retaining its declared length for IN1. -/
def parse (bs : Bytes) : Option Wire := do
  guard (16 ≤ bs.length)
  return { service := UInt16.ofNat (number bs 0 2), resource := UInt16.ofNat (number bs 2 2)
           length := UInt32.ofNat (number bs 4 4), client := UInt16.ofNat (number bs 8 2)
           session := UInt16.ofNat (number bs 10 2), protocol := ← bs[12]?, major := ← bs[13]?
           kind := ← bs[14]?, code := ← bs[15]?, body := bs.drop 16 }

/-- A generated reply is never an ERROR or a cached application response. -/
def generated (w : Wire) (code : UInt8) : Wire :=
  { w with length := 8, protocol := 1, kind := 0x80, code, body := [] }

/-- Outbound status rule (`dsn~up-transport-someip-commstatus-mapping~3`): `Ok` always emits
`0x00`; every other canonical `UCode` uses its designated outbound interface-specific code
(`0x20..0x3F`) if declared in `outboundCodes` and in range, else the legacy `E_NOT_READY` pairing
for `Unavailable`, else the default return code. Inbound-only aliases in `codes` are never
picked. -/
def encodeCode (c : Contract) (status : UCode) : UInt8 :=
  let dflt := match status with
    | .ok => 0
    | .notFound => 2
    | .dataLoss => 9
    | .unavailable => if c.legacyReady then 4 else 1
    | _ => 1
  if status = .ok then 0
  else match c.outboundCodes.lookup status with
    | some code => if 32 ≤ code && code < 64 then code else dflt
    | none => dflt

/-- Unassigned and reserved values remain admissible and carry a separate diagnostic. -/
def unlisted (x : UInt8) : Bool := (11 ≤ x && x < 32) || x ≥ 64

/-- Directional return-code table, independent of payload admission. -/
def decodeCode (c : Contract) : UInt8 → UCode
  | 0 => .ok
  | 2 => .notFound
  | 3 | 10 => .invalidArgument
  | 4 => .unavailable
  | 5 => .internal
  | 6 => .deadlineExceeded
  | 7 | 8 => .failedPrecondition
  | 9 => .dataLoss
  | n => if n == 1 || (32 ≤ n && n < 64) then (c.codes.lookup n).getD .unknown else .unknown

/-- A nonzero RESPONSE discards its body. ERROR may carry a modelled empty failure. -/
def answerSlot (c : Contract) (w : Wire) : Option (Option Nat × Option Bytes) := do
  guard (w.kind == 0x80 || w.kind == 0x81)
  if w.code == 0 then
    guard (w.kind == 0x80)
    return (c.success.encoding, ← c.success.decode w.body)
  if w.kind == 0x81 then
    if let some s := c.failure then return (s.encoding, ← s.decode w.body)
  return (none,none)

/-- Encode a provider answer, copying both wire identifiers and interface version.
An absent status resolves to `.ok`; an unrecognized raw status has no outbound image
-/
def reverseWire (c : Contract) (request : Wire) (m : Message) : Option Wire := do
  let status ← m.effectiveStatus
  let code := encodeCode c status
  let modelled := status != .ok && c.failure.any (·.encoding == m.encoding)
  if status == .ok then guard (c.success.accepts m)
  if modelled then guard (c.failure.any (·.accepts m))
  let bs := if modelled || status == .ok then m.bytes else []
  guard ((c.segment || bs.length ≤ c.maxBody) && bs.length + 8 < 2^32)
  return { request with body := bs, length := UInt32.ofNat (8 + bs.length)
                        kind := if modelled then 0x81 else 0x80, code }

/-- Transport context for framing and key selection. -/
structure Context where
  /-- Service endpoint. -/
  server : Endpoint
  /-- Remote client endpoint. -/
  remote : Endpoint
  /-- Current TCP connection when present. -/
  association : Option Nat := none
  /-- Direction for magic-cookie recognition. -/
  fromServer : Bool := false
  deriving DecidableEq

/-- Only exact directional TCP cookies are control units. -/
def cookie (ctx : Context) (w : Wire) : Bool :=
  ctx.association.isSome && w.service == 65535 && w.length == 8 && w.body.isEmpty &&
    w.client == 0xDEAD && w.session == 0xBEEF && w.protocol == 1 &&
    w.major == 1 && w.code == 0 &&
    (if ctx.fromServer then w.resource == 0x8000 && w.kind == 2
     else w.resource == 0 && w.kind == 1)

/-- The stack supplies completion of a segmented unit, never an admission flag. -/
inductive Reassembly where
  /-- Stack still holds fragments. -/
  | pending
  /-- Reassembly terminated unsuccessfully. -/
  | failed
  /-- Complete body supplied by the stack. -/
  | assembled (body : Bytes)
  deriving DecidableEq

/-- Observable stage-specific outcomes before dispatch to the joint tables. -/
inductive Stage where
  /-- SD path or exact cookie. -/
  | control
  /-- Awaiting more input. -/
  | withheld
  /-- Framing refusal. -/
  | discarded
  /-- Failed reassembly. -/
  | reassemblyFailed
  /-- Wrong protocol version. -/
  | badProtocol
  /-- Unlisted message type. -/
  | unknownType
  /-- No segmentation support. -/
  | unsupportedSegment
  /-- One-way request refused. -/
  | noReturn
  /-- Complete application message. -/
  | dispatch (message : Wire)
  deriving DecidableEq

/-- Concrete SD target including the actual peer observed by the stack. -/
structure SdTarget where
  /-- Source endpoint from SD transport metadata. -/
  peer : Endpoint
  /-- Serialized ServiceID. -/
  service : UInt16
  /-- Concrete InstanceID. -/
  instanceId : UInt16
  /-- Concrete Major Version. -/
  major : UInt8
  /-- EventGroupID, distinct from the application EventID. -/
  groupId : UInt16
  deriving DecidableEq

/-- The example selector policy uses an echoed four-bit Counter on the full target. -/
structure SdKey where
  /-- Peer and all four entry fields. -/
  target : SdTarget
  /-- Echoed discriminator, kept distinct for the duplicate-delivery window. -/
  counter : Fin 16
  deriving DecidableEq

/-- Per-entry observations from an admitted SD unit. No request identity comes from the wire. -/
inductive SdObservation where
  /-- SubscribeEventGroupAck. -/
  | ack (key : SdKey)
  /-- SubscribeEventGroupNack. -/
  | nack (key : SdKey)
  /-- Other admitted entry. -/
  | other
  deriving DecidableEq

/-- Stack observations for one SD candidate, with the stock body checks behind the header. -/
structure SdStack where
  /-- Validate the stock SD header for a parsed unit. -/
  header : Wire → Bool
  /-- Validate length, arrays and all entries before exposing any observations, in wire order. -/
  body : Wire → Option (List SdObservation)

/-- Only a parsed candidate with an accepted header reaches the stack's SD body checks. -/
def sdResult (stack : SdStack) (bs : Bytes) : Option (List SdObservation) := do
  guard (bs.take 4 == [255,255,129,0])
  let w ← parse bs
  guard (stack.header w)
  stack.body w

/-- Extract the declared SOME/IP Length field once the 8-byte header prefix is available. -/
def declaredLength? (bs : Bytes) : Option Nat :=
  if 8 ≤ bs.length then some (number bs 4 4) else none

/-- Validate the full mathematical length before narrowing the reassembled header.
The segmented no-return variant is subject to the same representability check. -/
def finishReassembly (w : Wire) (body : Bytes) : Stage :=
  if 8 + body.length < 2^32 then
    let x := { w with kind := w.kind - 32, body, length := UInt32.ofNat (8 + body.length) }
    if x.kind == 1 then .noReturn else .dispatch x
  else .reassemblyFailed

/-- IN1–4, including control demultiplexing before application dispatch. Once the 8-byte header
prefix holding Length is present, a Length below 8 is discarded immediately before withholding
(`dsn~up-transport-someip-in1-short-length-ignored~2`), and an overlong unit whose length exceeds
its declared frame size is discarded even when `more = true`. -/
def inbound (c : Contract) (ctx : Context) (bs : Bytes) (more : Bool)
    (reassembly := Reassembly.pending) : Stage :=
  let short := if more then Stage.withheld else Stage.discarded
  if bs.take 4 == [255,255,129,0] then .control
  else if (declaredLength? bs).any (· < 8) then .discarded
  else match parse bs with
  | none => short
  | some w =>
    let joint := fun (x : Wire) => if x.kind == 1 then Stage.noReturn else .dispatch x
    if cookie ctx w then .control
    else if w.length < 8 then .discarded
    else if bs.length < w.length.toNat + 8 then short
    else if bs.length > w.length.toNat + 8 then .discarded
    else if w.protocol != 1 then .badProtocol
    else if [0,1,2,128,129].contains w.kind then joint w
    else if ![32,33,34,160,161].contains w.kind then .unknownType
    else if !c.segment then .unsupportedSegment
    else match reassembly with
      | .pending => .withheld
      | .failed => .reassemblyFailed
      | .assembled body => finishReassembly w body

/-- Local attempt record retained through the deployment's duplicate-delivery window. -/
structure SdAttempt where
  /-- Originating selector request. -/
  requestId : Nat
  /-- Local identity of this particular attempt. -/
  attemptId : Nat
  /-- Target and assigned discriminator. -/
  key : SdKey
  /-- The request timed out or was answered unsubscribed before this Ack. -/
  expired : Bool
  deriving DecidableEq

/-- State supplied by deployments choosing the example C1/C2 policy. The history includes
pending, expired and resolved attempts. Active users come from completed subscriptions only. -/
structure SdSelector where
  /-- All attempts whose results could still arrive, including potential duplicates. -/
  attempts : List SdAttempt
  /-- Current subscribed requests and the concrete targets they still use. -/
  active : List (Nat × SdTarget)
  deriving DecidableEq

/-- A result must select exactly one attempt, even across live and expired requests. -/
def sdAttribute (key : SdKey) (policy : SdSelector) : Option SdAttempt :=
  match policy.attempts.filter (·.key == key) with
  | [a] => some a
  | _ => none

/-- A late Ack action names the unique request, attempt and complete stop destination. -/
structure SdLateAckOutcome where
  /-- Originating attempt, including its request and target. -/
  origin : SdAttempt
  /-- Number of StopSubscribeEventGroup entries with TTL zero. -/
  stopsEmitted : Nat
  deriving DecidableEq

/-- Runs C1/C2 only. A uniquely attributed late Ack stops its target unless another
subscribed request uses that exact target. Other selector policies may decide differently. -/
def sdLateAckDecision (key : SdKey) (policy : SdSelector) : Option SdLateAckOutcome := do
  let a ← sdAttribute key policy
  guard a.expired
  let shared := policy.active.any fun u => u.1 != a.requestId && u.2 == key.target
  return ⟨a, if shared then 0 else 1⟩

end UPProtocol.Transport.SomeIp

namespace UPProtocol.Transport.SomeIp.Direct

/-- A datagram has no continuation. A closed stream cannot withhold data. -/
inductive Link where
  /-- A complete datagram. -/
  | udp
  /-- Stream with a possible continuation. -/
  | tcp
  /-- Final stream input. -/
  | eof
  deriving DecidableEq

/-- The splitter consumes exactly one unit, before control or application lookup. -/
inductive Split where
  /-- Need more TCP bytes. -/
  | wait
  /-- Terminal framing error. -/
  | reject
  /-- The unconsumed suffix must be split again. -/
  | emit (unit tail : Bytes)
  deriving DecidableEq

/-- Check the wide extent before allocating, parsing or recognizing SD. -/
def splitUnit (link : Link) (cap : Nat) (bs : Bytes) : Split :=
  let short := if link == .tcp then Split.wait else .reject
  match declaredLength? bs with
  | none => short
  | some n =>
    if n < 8 || n + 8 > cap then .reject
    else if bs.length < n + 8 then short
    else if link == .udp && bs.length != n + 8 then .reject
    else .emit (bs.take (n + 8)) (bs.drop (n + 8))

/-- Checked TP fragment. Coordinates are byte offsets in one logical body. -/
structure Part where
  /-- Byte offset after scaling by sixteen. -/
  start : Nat
  /-- TP word removed. -/
  data : Bytes
  /-- False identifies the unique end. -/
  more : Bool
  deriving DecidableEq

/-- A bounded flow carries endpoints, connection, direction and the invariant header. -/
structure Flow where
  /-- Authenticated transport metadata where provided. -/
  ctx : Context
  /-- Original header with body and length cleared. -/
  base : Wire
  /-- Absolute local timeout. -/
  untilMs : Nat
  /-- Held ranges in arrival order. -/
  parts : List Part
  deriving DecidableEq

/-- Resource limits apply before retention. -/
structure Limits where
  /-- Shared table limit. -/
  contexts : Nat
  /-- Maximum fragments per reassembly. -/
  fragments : Nat
  /-- Maximum logical payload. -/
  bytes : Nat
  /-- Maximum time in milliseconds. -/
  lifetime : Nat
  deriving DecidableEq

/-- Segment validation also refuses empty segments, a second final extent and a range past a
known end (`PRS_SOMEIP_00724`, `PRS_SOMEIP_00744`). -/
def insertPart (cap : Limits) (held : List Part) (w : Wire) : Option (List Part) := do
  guard (w.protocol == 1 && [32,34,160,161].contains w.kind && w.session != 0 &&
    w.length.toNat == 8 + w.body.length && w.length ≥ 13 && held.length < cap.fragments)
  let word := number w.body 0 4
  let p : Part := ⟨word / 16 * 16, w.body.drop 4, word % 2 == 1⟩
  let stop := p.start + p.data.length
  guard (word % 16 < 2 && !p.data.isEmpty && stop ≤ cap.bytes && 8 + stop < 2^32 &&
    (!p.more || p.data.length % 16 == 0))
  guard (held.all fun q =>
    let last := q.start + q.data.length
    (stop ≤ q.start || last ≤ p.start) && (p.more || q.more) &&
    (q.more || stop ≤ last) && (p.more || last ≤ stop))
  return p :: held

/-- An end marker is necessary, and the next fragment must start at the exact cursor. -/
def contiguous (pos : Nat) : List Part → Option Bytes
  | [] => none
  | p :: rest => do
    guard (p.start == pos)
    if p.more then return p.data ++ (← contiguous (pos + p.data.length) rest)
    guard rest.isEmpty
    return p.data

/-- One flow step. On completion the context is removed before delivery. -/
def reassemble (enabled : Bool) (cap : Limits) (others now : Nat) (ctx : Context)
    (w : Wire) (prior : Option Flow) : Stage × Option Flow :=
  let header := { w with length := 0, body := [] }
  let f := prior.getD ⟨ctx, header, now + cap.lifetime, []⟩
  if !enabled then (.unsupportedSegment, none)
  else if others ≥ cap.contexts || now ≥ f.untilMs || f.ctx != ctx || f.base != header then
    (.reassemblyFailed, none)
  else match insertPart cap f.parts w with
    | none => (.reassemblyFailed, none)
    | some parts =>
      match contiguous 0 (parts.mergeSort (fun a b => a.start ≤ b.start)) with
      | none => (.withheld, some { f with parts })
      | some body => (finishReassembly w body, none)

/-- Only an explicitly negotiated ERROR slot may expose detail. -/
inductive SomeIpFailureBodyPolicy where
  /-- No ERROR payload. -/
  | emptyOnly
  /-- The declared encoding carries even empty values. -/
  | declaredError81 (encoding limit : Nat)
  deriving DecidableEq

/-- Default payload encodings admitted by `SomeIp.Direct` (`4` = SOME/IP, `5` = SOME/IP-TLV).
Deployments carrying other L1 encodings (`0..65535`, e.g. Protobuf `1` or Raw `7`) pass an
explicit `allowedEncodings` list. -/
def defaultDirectEncodings : List Nat := [4, 5]

/-- Enforce the wire direction and length. Return the original status separately. An unmodelled
`ERROR` (`0x81`) discards its payload, matching L1 `answerSlot`. -/
def replyBody (policy : SomeIpFailureBodyPolicy) (success : Slot) (w : Wire)
    (allowedEncodings : List Nat := defaultDirectEncodings) :
    Option (UInt8 × Option Bytes) := do
  guard (w.protocol == 1 && w.session != 0 && w.length.toNat == 8 + w.body.length)
  if w.kind == 128 then
    if w.code != 0 then return (w.code, none)
    guard (success.encoding.all fun n => n ≤ 65535 && allowedEncodings.contains n)
    return (0, ← success.decode w.body)
  guard (w.kind == 129 && w.code != 0)
  match policy with
  | .emptyOnly =>
    return (w.code, none)
  | .declaredError81 enc n =>
    guard (enc ≤ 65535 && allowedEncodings.contains enc && w.body.length ≤ n)
    return (w.code, some w.body)

/-- Generate application failures only for admitted request shapes, checking presence. -/
def failureWire (policy : SomeIpFailureBodyPolicy) (req : Wire) (code : UInt8)
    (detail : Option Bytes) (allowedEncodings : List Nat := defaultDirectEncodings) :
    Option Wire := do
  let bs := detail.getD []
  guard (req.kind == 0 && req.code == 0 && req.protocol == 1 && req.session != 0 &&
    wireDomain .method req.resource.toNat && wireDomain .service req.service.toNat &&
    req.length.toNat == 8 + req.body.length && bs.length + 8 < 2^32)
  let w := { req with kind := 129, code, length := (bs.length + 8).toUInt32, body := bs }
  guard (replyBody policy {} w allowedEncodings == some (code, detail))
  return w

/-- External identity is scoped by endpoint and service. -/
structure InstanceTable where
  /-- Concrete server. -/
  server : Endpoint
  /-- Service ID from the image. -/
  service : UInt16
  /-- Deployment to SD instance. -/
  rows : List (Nat × Nat)
  deriving DecidableEq

/-- Check both directions of the entire declared relation before using an entry. -/
def instancePair (t : InstanceTable) (server : Endpoint) (i : Image) (localId : Nat) : Bool :=
  t.server == server && t.service == i.service && (conflict .instanceId t.rows).isNone &&
  t.rows.lookup localId == some i.instanceId.toNat &&
  (t.rows.map Prod.swap).lookup i.instanceId.toNat == some localId

/-- Legacy assignment requires an explicit agreement on both ends. -/
inductive SomeIpEventIdPolicy where
  /-- 0x8002 -/
  | canonical
  /-- 0x8001 -/
  | legacy (negotiated : Bool)
  deriving DecidableEq

/-- A generic Event ID uses the negotiated range. The default topic (resource
0x8000) has no direct image and uses the designated table entry only. -/
def eventImage (policy : SomeIpEventIdPolicy) (defaultTopic : Bool) (id : UInt16) : Bool :=
  match policy with
  | .canonical => 0x8002 ≤ id && id < 0xFFFF && (!defaultTopic || id == 0x8002)
  | .legacy agreed => agreed && 0x8001 ≤ id && id < 0xFFFF && (!defaultTopic || id == 0x8001)

/-- Publish and Notification share event wire type, independently of the event ID. -/
def eventEligible (policy : SomeIpEventIdPolicy) (active : Bool) (w : Wire) : Bool :=
  w.kind == 2 && w.client == 0 && w.code == 0 && w.protocol == 1 &&
  w.length.toNat == 8 + w.body.length && (w.session != 0) == active &&
  eventImage policy false w.resource

end UPProtocol.Transport.SomeIp.Direct
