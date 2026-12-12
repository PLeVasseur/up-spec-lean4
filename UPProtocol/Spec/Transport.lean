import UPProtocol.Spec.Transport.Adapter
import UPProtocol.Spec.Transport.Bindings
import UPProtocol.Spec.Transport.Classic
import UPProtocol.Spec.Transport.Correlation
import UPProtocol.Spec.Transport.Delivery
import UPProtocol.Spec.Transport.Iceoryx2
import UPProtocol.Spec.Transport.LoLa
import UPProtocol.Spec.Transport.Message
import UPProtocol.Spec.Transport.Metadata
import UPProtocol.Spec.Transport.Owned
import UPProtocol.Spec.Transport.ReturnBank
import UPProtocol.Spec.Transport.Routes
import UPProtocol.Spec.Transport.SomeIp
import UPProtocol.Spec.Transport.Translator
import UPProtocol.Spec.Transport.ZeroCopy

/-!
# Eclipse uProtocol transport

## Main definitions

`Message.valid`, `Classic.gate`, `Handle`, `Owned.send`, `ZeroCopy.submit`.

## Main theorems

See `UPProtocol.Thm.Transport` for proofs of the following results.
`validation_first`, `consume_once`, `never_publish`, `retry_claims`.

## up-spec References

* `basics/uattributes.adoc`
  * `def~umessage-send-validation-set~1`
* `up-l1/utransport.adoc`
  * `dsn~utransport-send-refusal-order~1`
* `up-l1/utransport-owned/overview-and-send.adoc`
  * `req~utransport-owned-send-one-copy~1`
* `up-l1/utransport-zerocopy/overview-slots-and-send.adoc`
  * `req~utransport-zerocopy-send-multi-receiver-overflow~1`
* `up-l1/bindings/someip/uuids.adoc`
  * `dsn~up-transport-someip-live-uniqueness~1`
-/
