import UPProtocol.Spec.Execution.Carrier
import UPProtocol.Spec.Execution.Discovery
import UPProtocol.Spec.Execution.Rpc
import UPProtocol.Spec.Execution.Streamer
import UPProtocol.Spec.Execution.Subscription
import UPProtocol.Spec.Execution.SubscriptionWire
import UPProtocol.Spec.Execution.Twin
import UPProtocol.Spec.Execution.Wire

/-!
# Execution specifications

## Main definitions
RPC calls, Streamer forwarding, shared subscriptions, discovery and uTwin.

## up-spec References
* up-l2/api.adoc and up-l2/streamer/README.adoc
* up-l3/{usubscription,udiscovery,utwin} and the source map in docs/04-execution.md
-/
