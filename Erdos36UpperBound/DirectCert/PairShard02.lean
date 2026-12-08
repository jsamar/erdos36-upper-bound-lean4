module

public import Erdos36UpperBound.DirectConv
public import Erdos36UpperBound.DirectCert.PairShard01
public import Erdos36UpperBound.DirectData.A02
public import Erdos36UpperBound.DirectData.B18

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.DirectData
set_option maxHeartbeats 0


theorem pair_014 : verifyBlockPair A_014 B_132 126 1125899906842624 16 = some 0 := by decide +kernel
theorem pair_015 : verifyBlockPair A_015 B_131 126 1125899906842624 16 = some 8458429893010992 := by decide +kernel
theorem pair_016 : verifyBlockPair A_016 B_130 126 1125899906842624 16 = some 914103044335505594 := by decide +kernel
theorem pair_017 : verifyBlockPair A_017 B_129 126 1125899906842624 16 = some 13518341078757417645 := by decide +kernel
theorem pair_018 : verifyBlockPair A_018 B_128 126 1125899906842624 16 = some 60335593129466414231 := by decide +kernel
theorem pair_019 : verifyBlockPair A_019 B_127 126 1125899906842624 16 = some 60197750986590174211 := by decide +kernel
theorem pair_020 : verifyBlockPair A_020 B_126 126 1125899906842624 16 = some 42456897714959275774 := by decide +kernel

end Erdos36UpperBound.DirectCert

end
