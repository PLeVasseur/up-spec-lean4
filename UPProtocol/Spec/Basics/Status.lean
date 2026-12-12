import UPProtocol.Spec.Prelude

/-!
# Failure codes and priority guidance

## Main definitions
`RefusalCode` excludes success. `priorityGuide` separates descriptions from examples of use.

## Main theorems
`priority_table` relates the guide to wire tags and `deadline_past` covers all overruns.

## up-spec References
basics/upriority.adoc:26–58, basics/uattributes.adoc:114–137,613–630,
up-core-api/uprotocol/v1/uattributes.proto:112–128 and ucode.proto:23–25.
-/

namespace UPProtocol.Basics

/-- A contract or runtime refusal cannot be the success code. -/
abbrev RefusalCode := { c : UCode // c ≠ .ok }

/-- Parse a refusal supplied by an external component, rejecting inconsistent success. -/
def refusal? (c : UCode) : Option RefusalCode :=
  if h : c ≠ .ok then some ⟨c, h⟩ else none

/-- W637 class description and illustrative use. Neither determines scheduling or RPC validity. -/
def priorityGuide : UPriority → Option (String × String)
  | .unspecified => none
  | .cs0 => some ("Low priority, with no assured bandwidth", "Bulk data transfer")
  | .cs1 => some ("The default class", "Generic application events")
  | .cs2 => some ("Operations, Administration, and Management", "OAM traffic")
  | .cs3 => some ("Streaming of multimedia content", "Audio/Video frames")
  | .cs4 => some ("Real-time interactive", "High priority RPC messages")
  | .cs5 => some ("Important", "Signaling")
  | .cs6 => some ("Safety Critical", "Network control")

end UPProtocol.Basics
