module

public import Erdos36UpperBound.DirectConv
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectData.A00
public import Erdos36UpperBound.DirectData.B20

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.DirectData
set_option maxHeartbeats 0


theorem pair_000 : verifyBlockPair A_000 B_146 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_001 : verifyBlockPair A_001 B_145 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_002 : verifyBlockPair A_002 B_144 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_003 : verifyBlockPair A_003 B_143 126 1125899906842624 16 = some 8965 := by decide +kernel
theorem pair_004 : verifyBlockPair A_004 B_142 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_005 : verifyBlockPair A_005 B_141 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_006 : verifyBlockPair A_006 B_140 126 1125899906842624 16 = some 0 := by decide +kernel

end Erdos36UpperBound.DirectCert

end
