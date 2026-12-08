module

public import Erdos36UpperBound.DirectConv
public import Erdos36UpperBound.DirectCert.PairShard15
public import Erdos36UpperBound.DirectData.A16
public import Erdos36UpperBound.DirectData.B04

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.DirectData
set_option maxHeartbeats 0


theorem pair_112 : verifyBlockPair A_112 B_034 126 1125899906842624 16 = some 67254274163804508854 := by decide +kernel
theorem pair_113 : verifyBlockPair A_113 B_033 126 1125899906842624 16 = some 61245751680525898466 := by decide +kernel
theorem pair_114 : verifyBlockPair A_114 B_032 126 1125899906842624 16 = some 53049021412181826850 := by decide +kernel
theorem pair_115 : verifyBlockPair A_115 B_031 126 1125899906842624 16 = some 13648633806080886699 := by decide +kernel
theorem pair_116 : verifyBlockPair A_116 B_030 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_117 : verifyBlockPair A_117 B_029 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_118 : verifyBlockPair A_118 B_028 126 1125899906842624 16 = some 0 := by decide +kernel

end Erdos36UpperBound.DirectCert

end
