module

public import Erdos36UpperBound.DirectConv
public import Erdos36UpperBound.DirectCert.PairShard18
public import Erdos36UpperBound.DirectData.A19
public import Erdos36UpperBound.DirectData.B01

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.DirectData
set_option maxHeartbeats 0


theorem pair_133 : verifyBlockPair A_133 B_013 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_134 : verifyBlockPair A_134 B_012 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_135 : verifyBlockPair A_135 B_011 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_136 : verifyBlockPair A_136 B_010 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_137 : verifyBlockPair A_137 B_009 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_138 : verifyBlockPair A_138 B_008 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_139 : verifyBlockPair A_139 B_007 126 1125899906842624 16 = some 0 := by decide +kernel

end Erdos36UpperBound.DirectCert

end
