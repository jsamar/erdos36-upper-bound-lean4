module

public import Erdos36UpperBound.DirectConv
public import Erdos36UpperBound.DirectCert.PairShard08
public import Erdos36UpperBound.DirectData.A09
public import Erdos36UpperBound.DirectData.B11

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.DirectData
set_option maxHeartbeats 0


theorem pair_063 : verifyBlockPair A_063 B_083 126 1125899906842624 16 = some 68501114034336887026 := by decide +kernel
theorem pair_064 : verifyBlockPair A_064 B_082 126 1125899906842624 16 = some 50208521540289372956 := by decide +kernel
theorem pair_065 : verifyBlockPair A_065 B_081 126 1125899906842624 16 = some 55385470353899693114 := by decide +kernel
theorem pair_066 : verifyBlockPair A_066 B_080 126 1125899906842624 16 = some 73786976294837742585 := by decide +kernel
theorem pair_067 : verifyBlockPair A_067 B_079 126 1125899906842624 16 = some 73786976294838104646 := by decide +kernel
theorem pair_068 : verifyBlockPair A_068 B_078 126 1125899906842624 16 = some 73735842338970905102 := by decide +kernel
theorem pair_069 : verifyBlockPair A_069 B_077 126 1125899906842624 16 = some 72877819650983693129 := by decide +kernel

end Erdos36UpperBound.DirectCert

end
