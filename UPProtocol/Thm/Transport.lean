import UPProtocol.Thm.Transport.Classic
import UPProtocol.Thm.Transport.Custody
import UPProtocol.Thm.Transport.Iceoryx2
import UPProtocol.Thm.Transport.LoLa
import UPProtocol.Thm.Transport.Message
import UPProtocol.Thm.Transport.SomeIp
import UPProtocol.Thm.Transport.ZeroCopy

/-!
# Eclipse uProtocol transport proofs

## Main definitions

* `Message.valid`, `Classic.gate`, `Handle`, `Owned.send`, `ZeroCopy.submit`.

## Main theorems

* `validation_first`, `consume_once`, `never_publish`, `retry_claims`.

## up-spec References

* `basics/uattributes.adoc`
  * `def~umessage-send-validation-set~2`
* `up-l1/utransport.adoc`
  * `dsn~utransport-send-refusal-order~1`
* `up-l1/utransport-owned/overview-and-send.adoc`
  * `req~utransport-owned-send-one-copy~1`
* `up-l1/utransport-zerocopy/overview-slots-and-send.adoc`
  * `req~utransport-zerocopy-send-multi-receiver-overflow~1`
* `up-l1/bindings/someip/uuids.adoc`
  * `dsn~up-transport-someip-live-uniqueness~1`
-/
