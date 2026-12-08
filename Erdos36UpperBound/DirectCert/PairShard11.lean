module

public import Erdos36UpperBound.DirectConv
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectData.A11
public import Erdos36UpperBound.DirectData.B09

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.DirectData
set_option maxHeartbeats 0


theorem pair_077 : verifyBlockPair A_077 B_069 126 1125899906842624 16 = some 70529333588660307946 := by decide +kernel
theorem pair_078 : verifyBlockPair A_078 B_068 126 1125899906842624 16 = some 62565078098110190976 := by decide +kernel
theorem pair_079 : verifyBlockPair A_079 B_067 126 1125899906842624 16 = some 62181117106137645029 := by decide +kernel
theorem pair_080 : verifyBlockPair A_080 B_066 126 1125899906842624 16 = some 52268789509995835884 := by decide +kernel
theorem pair_081 : verifyBlockPair A_081 B_065 126 1125899906842624 16 = some 57859718152807900686 := by decide +kernel
theorem pair_082 : verifyBlockPair A_082 B_064 126 1125899906842624 16 = some 60911849984598436995 := by decide +kernel
theorem pair_083 : verifyBlockPair A_083 B_063 126 1125899906842624 16 = some 73786976294837774565 := by decide +kernel

end Erdos36UpperBound.DirectCert

end
