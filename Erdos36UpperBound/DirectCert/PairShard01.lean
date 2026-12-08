module

public import Erdos36UpperBound.DirectConv
public import Erdos36UpperBound.DirectCert.PairShard00
public import Erdos36UpperBound.DirectData.A01
public import Erdos36UpperBound.DirectData.B19

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.DirectData
set_option maxHeartbeats 0


theorem pair_007 : verifyBlockPair A_007 B_139 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_008 : verifyBlockPair A_008 B_138 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_009 : verifyBlockPair A_009 B_137 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_010 : verifyBlockPair A_010 B_136 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_011 : verifyBlockPair A_011 B_135 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_012 : verifyBlockPair A_012 B_134 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_013 : verifyBlockPair A_013 B_133 126 1125899906842624 16 = some 0 := by decide +kernel

end Erdos36UpperBound.DirectCert

end
