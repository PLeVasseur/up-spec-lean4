import UPProtocol.Thm.Execution.Conservation
import UPProtocol.Thm.Execution.Discovery
import UPProtocol.Thm.Execution.Journal
import UPProtocol.Thm.Execution.Retry
import UPProtocol.Thm.Execution.Rpc
import UPProtocol.Thm.Execution.Service
import UPProtocol.Thm.Execution.Streamer
import UPProtocol.Thm.Execution.Subscription
import UPProtocol.Thm.Execution.SubscriptionWire
import UPProtocol.Thm.Execution.Twin
import UPProtocol.Thm.Execution.Wire

/-!
# Execution theorems

## Main theorems
RPC calls, Streamer forwarding, shared subscriptions, discovery and uTwin.

## up-spec References
* up-l2/api.adoc and up-l2/streamer/README.adoc
* up-l3/{usubscription,udiscovery,utwin} and the source map in docs/04-execution.md
-/
