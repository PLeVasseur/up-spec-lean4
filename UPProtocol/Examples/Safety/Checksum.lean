-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Safety.Checksum

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Safety.Checksum`

Relocated from `UPProtocol.Thm.Safety.Checksum` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Safety

-- Standard CRC-64/XZ check value `"123456789"` = `0x995DC9BBDF1939FA` agrees with Layer 2.
#guard crc ("123456789".toUTF8.toList) == 0x995DC9BBDF1939FA

#guard bigEndian 4 0x75B13AE9 == [0x75, 0xB1, 0x3A, 0xE9]

#guard number [0x75, 0xB1, 0x3A, 0xE9] == 0x75B13AE9

end Safety

end UPProtocol
