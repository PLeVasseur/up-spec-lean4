/-! # Strict-mode policy algebra -/
namespace UPProtocol.Safety

/-- Four-state strict-mode enforcement policy. -/
inductive Mode where
  /-- Local policy checks disabled. -/
  | off
  /-- Observe findings without refusing entry. -/
  | report
  /-- Refuse policy violations during initialization. -/
  | enforce
  /-- Build-fixed enforcement; weaker modes are unrepresentable. -/
  | locked
  deriving DecidableEq

/-- Build-indexed mode choice: a locked build (`true`) admits only `.locked`. -/
inductive Selection : Bool → Type where
  /-- Unlocked default policy. -/
  | off : Selection false
  /-- Unlocked report-only policy. -/
  | report : Selection false
  /-- Unlocked deployment enforcement. -/
  | enforce : Selection false
  /-- Sole constructor available in a locked build. -/
  | locked : Selection true
  deriving DecidableEq

/-- Underlying policy mode carried by a validated selection. -/
def Selection.mode {locked : Bool} : Selection locked → Mode
  | .off => .off | .report => .report | .enforce => .enforce | .locked => .locked

/-- Resolve an optional deployment request against the build-time lock flag. -/
def selectMode (locked : Bool) (request : Option Mode) : Option (Selection locked) :=
  match locked, request with
  | true, none | true, some .locked => some .locked
  | false, none | false, some .off => some .off
  | false, some .report => some .report
  | false, some .enforce => some .enforce
  | _, _ => none

/-- Whether an explicit policy mode is admitted by the build-time lock flag. -/
def compatible (locked : Bool) (m : Mode) : Bool := (selectMode locked (some m)).isSome

end UPProtocol.Safety
