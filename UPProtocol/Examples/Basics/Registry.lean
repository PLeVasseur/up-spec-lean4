-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Basics.Registry

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Basics.Registry`

Relocated from `UPProtocol.Thm.Basics.Registry` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Basics

namespace Registry

-- Concrete Stage 5 checks for `req~up-l3-core-uentity-name-prefix~2` and
-- `req~up-l3-vendor-uentity-name-core-prohibited~2` (basics/name_number_registry.adoc:132–136).
#guard nameValid .core "core.udiscovery"

#guard !nameValid .core "Core.udiscovery"

#guard !nameValid .core "corex.udiscovery"

#guard !nameValid .vendor "core.climate"

#guard !nameValid .vendor "Core.climate"

#guard !nameValid .vendor "CoRe.climate"

#guard nameValid .vendor "corex.climate"

#guard !nameValid .covesa "Core.vss"

#guard !nameValid .vendor "acme..climate"

#guard !nameValid .vendor "acme.climate."

end Registry

end Basics

end UPProtocol
