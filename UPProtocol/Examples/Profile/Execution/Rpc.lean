-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Examples.Profile.Execution.Rpc.Common
import UPProtocol.Examples.Profile.Execution.Rpc.SourceBindingTraces
import UPProtocol.Examples.Profile.Execution.Rpc.PacketTraces
import UPProtocol.Examples.Profile.Execution.Rpc.ClientWireTraces
import UPProtocol.Examples.Profile.Execution.Rpc.ClientLifecycleTraces
import UPProtocol.Examples.Profile.Execution.Rpc.ServerAdmissionTraces
import UPProtocol.Examples.Profile.Execution.Rpc.ServerNativeTraces
import UPProtocol.Examples.Profile.Execution.Rpc.ServerReplayTraces
import UPProtocol.Examples.Profile.Execution.Rpc.PhysicalLimitAndEchoTraces
import UPProtocol.Examples.Profile.Execution.Rpc.ServerReaderTraces
import UPProtocol.Examples.Profile.Execution.Rpc.RouteConservationTraces
import UPProtocol.Examples.Profile.Execution.Rpc.SetupDiagnosticsTraces
import UPProtocol.Examples.Profile.Execution.Rpc.ResponseChecksAndClockFailure
import UPProtocol.Examples.Profile.Execution.Rpc.CapacityDropTraces

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Profile.Execution.Rpc`

Umbrella module re-exporting all concrete RPC ground-trace submodules under
`UPProtocol.Examples.Profile.Execution.Rpc.*` in the `UPProtocol.Profile.Execution.Rpc`
namespace.
-/
