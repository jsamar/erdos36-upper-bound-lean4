module

public import Erdos36UpperBound.DirectConv
public import Erdos36UpperBound.DirectCert.PairShard19
public import Erdos36UpperBound.DirectData.A20
public import Erdos36UpperBound.DirectData.B00

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.DirectData
set_option maxHeartbeats 0


theorem pair_140 : verifyBlockPair A_140 B_006 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_141 : verifyBlockPair A_141 B_005 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_142 : verifyBlockPair A_142 B_004 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_143 : verifyBlockPair A_143 B_003 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_144 : verifyBlockPair A_144 B_002 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_145 : verifyBlockPair A_145 B_001 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_146 : verifyBlockPair A_146 B_000 126 1125899906842624 16 = some 0 := by decide +kernel

end Erdos36UpperBound.DirectCert

end
