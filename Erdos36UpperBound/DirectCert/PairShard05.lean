module

public import Erdos36UpperBound.DirectConv
public import Erdos36UpperBound.DirectCert.PairShard04
public import Erdos36UpperBound.DirectData.A05
public import Erdos36UpperBound.DirectData.B15

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.DirectData
set_option maxHeartbeats 0


theorem pair_035 : verifyBlockPair A_035 B_111 126 1125899906842624 16 = some 48326316898172365325 := by decide +kernel
theorem pair_036 : verifyBlockPair A_036 B_110 126 1125899906842624 16 = some 29920671947370147352 := by decide +kernel
theorem pair_037 : verifyBlockPair A_037 B_109 126 1125899906842624 16 = some 36483640847431737215 := by decide +kernel
theorem pair_038 : verifyBlockPair A_038 B_108 126 1125899906842624 16 = some 29863430807980423401 := by decide +kernel
theorem pair_039 : verifyBlockPair A_039 B_107 126 1125899906842624 16 = some 32333791926025005479 := by decide +kernel
theorem pair_040 : verifyBlockPair A_040 B_106 126 1125899906842624 16 = some 44369321930763478087 := by decide +kernel
theorem pair_041 : verifyBlockPair A_041 B_105 126 1125899906842624 16 = some 48801147551986813296 := by decide +kernel

end Erdos36UpperBound.DirectCert

end
