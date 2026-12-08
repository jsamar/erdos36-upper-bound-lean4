module

public import Erdos36UpperBound.DirectConv
public import Erdos36UpperBound.DirectCert.PairShard03
public import Erdos36UpperBound.DirectData.A04
public import Erdos36UpperBound.DirectData.B16

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.DirectData
set_option maxHeartbeats 0


theorem pair_028 : verifyBlockPair A_028 B_118 126 1125899906842624 16 = some 24862 := by decide +kernel
theorem pair_029 : verifyBlockPair A_029 B_117 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_030 : verifyBlockPair A_030 B_116 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_031 : verifyBlockPair A_031 B_115 126 1125899906842624 16 = some 13648633806298381972 := by decide +kernel
theorem pair_032 : verifyBlockPair A_032 B_114 126 1125899906842624 16 = some 53049021414875895090 := by decide +kernel
theorem pair_033 : verifyBlockPair A_033 B_113 126 1125899906842624 16 = some 61245751678125778067 := by decide +kernel
theorem pair_034 : verifyBlockPair A_034 B_112 126 1125899906842624 16 = some 67254274163324764352 := by decide +kernel

end Erdos36UpperBound.DirectCert

end
