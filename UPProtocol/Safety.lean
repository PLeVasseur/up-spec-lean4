import UPProtocol.Safety.StrictMode
import UPProtocol.Safety.AssumptionsOfUse
import UPProtocol.Safety.PendingCleanup
import UPProtocol.Safety.ProtectedTopic
import UPProtocol.Safety.EndToEndFFI

/-!
# ASIL B safety overlay

Entry point for the five models and their proofs under
safety/README.adoc (req~safety-boundary-requirements-filed-under-safety~1) and
safety/profiles/up-rust-asil-b/asil-path-and-packages.adoc (req~ssr-element-configurations~1).
Start with UPProtocol.Safety.EndToEndFFI.freedom_from_interference for the
conditional safety argument. See docs/05-safety.md for boundaries and traceability.
-/
