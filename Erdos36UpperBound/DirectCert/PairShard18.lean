module

public import Erdos36UpperBound.DirectConv
public import Erdos36UpperBound.DirectCert.PairShard17
public import Erdos36UpperBound.DirectData.A18
public import Erdos36UpperBound.DirectData.B02

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.DirectData
set_option maxHeartbeats 0


theorem pair_126 : verifyBlockPair A_126 B_020 126 1125899906842624 16 = some 42456897714816965553 := by decide +kernel
theorem pair_127 : verifyBlockPair A_127 B_019 126 1125899906842624 16 = some 60197751526434323747 := by decide +kernel
theorem pair_128 : verifyBlockPair A_128 B_018 126 1125899906842624 16 = some 60327408531256182865 := by decide +kernel
theorem pair_129 : verifyBlockPair A_129 B_017 126 1125899906842624 16 = some 13555846263770778818 := by decide +kernel
theorem pair_130 : verifyBlockPair A_130 B_016 126 1125899906842624 16 = some 884781917754249774 := by decide +kernel
theorem pair_131 : verifyBlockPair A_131 B_015 126 1125899906842624 16 = some 8458429884260063 := by decide +kernel
theorem pair_132 : verifyBlockPair A_132 B_014 126 1125899906842624 16 = some 0 := by decide +kernel

end Erdos36UpperBound.DirectCert

end
