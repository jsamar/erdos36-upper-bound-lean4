module

public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard00
public import Erdos36UpperBound.DirectCert.ConvShard01
public import Erdos36UpperBound.DirectCert.ConvShard02
public import Erdos36UpperBound.DirectCert.ConvShard03
public import Erdos36UpperBound.DirectCert.ConvShard04
public import Erdos36UpperBound.DirectCert.ConvShard05
public import Erdos36UpperBound.DirectCert.ConvShard06
public import Erdos36UpperBound.DirectCert.ConvShard07
public import Erdos36UpperBound.DirectCert.ConvShard08
public import Erdos36UpperBound.DirectCert.ConvShard09
public import Erdos36UpperBound.DirectCert.ConvShard10
public import Erdos36UpperBound.DirectCert.ConvShard11
public import Erdos36UpperBound.DirectCert.ConvShard12
public import Erdos36UpperBound.DirectCert.ConvShard13
public import Erdos36UpperBound.DirectCert.ConvShard14
public import Erdos36UpperBound.DirectCert.ConvShard15
public import Erdos36UpperBound.DirectCert.ConvShard16
public import Erdos36UpperBound.DirectCert.ConvShard17
public import Erdos36UpperBound.DirectCert.ConvShard18
public import Erdos36UpperBound.DirectCert.ConvShard19
public import Erdos36UpperBound.DirectCert.ConvShard20
public import Erdos36UpperBound.DirectCert.ConvShard21
public import Erdos36UpperBound.DirectCert.ConvShard22
public import Erdos36UpperBound.DirectCert.ConvShard23
public import Erdos36UpperBound.DirectCert.ConvShard24
public import Erdos36UpperBound.DirectCert.ConvShard25
public import Erdos36UpperBound.DirectCert.ConvShard26
public import Erdos36UpperBound.DirectCert.ConvShard27
public import Erdos36UpperBound.DirectCert.ConvShard28
public import Erdos36UpperBound.DirectCert.ConvShard29
public import Erdos36UpperBound.DirectCert.ConvShard30
public import Erdos36UpperBound.DirectCert.ConvShard31
public import Erdos36UpperBound.DirectCert.ConvShard32
public import Erdos36UpperBound.DirectCert.ConvShard33
public import Erdos36UpperBound.DirectCert.ConvShard34
public import Erdos36UpperBound.DirectCert.ConvShard35
public import Erdos36UpperBound.DirectCert.ConvShard36
public import Erdos36UpperBound.DirectCert.ConvShard37
public import Erdos36UpperBound.DirectCert.ConvShard38
public import Erdos36UpperBound.DirectCert.ConvShard39
public import Erdos36UpperBound.DirectCert.ConvShard40
public import Erdos36UpperBound.DirectCert.ConvShard41

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct

theorem all_slices_ok : ∀ t < 2 * R_blocks,
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t ht
  have ht' : t < 294 := ht
  if h0 : t < 7 then exact conv_shard_00 t (by omega) h0 else
  if h1 : t < 14 then exact conv_shard_01 t (by omega) h1 else
  if h2 : t < 21 then exact conv_shard_02 t (by omega) h2 else
  if h3 : t < 28 then exact conv_shard_03 t (by omega) h3 else
  if h4 : t < 35 then exact conv_shard_04 t (by omega) h4 else
  if h5 : t < 42 then exact conv_shard_05 t (by omega) h5 else
  if h6 : t < 49 then exact conv_shard_06 t (by omega) h6 else
  if h7 : t < 56 then exact conv_shard_07 t (by omega) h7 else
  if h8 : t < 63 then exact conv_shard_08 t (by omega) h8 else
  if h9 : t < 70 then exact conv_shard_09 t (by omega) h9 else
  if h10 : t < 77 then exact conv_shard_10 t (by omega) h10 else
  if h11 : t < 84 then exact conv_shard_11 t (by omega) h11 else
  if h12 : t < 91 then exact conv_shard_12 t (by omega) h12 else
  if h13 : t < 98 then exact conv_shard_13 t (by omega) h13 else
  if h14 : t < 105 then exact conv_shard_14 t (by omega) h14 else
  if h15 : t < 112 then exact conv_shard_15 t (by omega) h15 else
  if h16 : t < 119 then exact conv_shard_16 t (by omega) h16 else
  if h17 : t < 126 then exact conv_shard_17 t (by omega) h17 else
  if h18 : t < 133 then exact conv_shard_18 t (by omega) h18 else
  if h19 : t < 140 then exact conv_shard_19 t (by omega) h19 else
  if h20 : t < 147 then exact conv_shard_20 t (by omega) h20 else
  if h21 : t < 154 then exact conv_shard_21 t (by omega) h21 else
  if h22 : t < 161 then exact conv_shard_22 t (by omega) h22 else
  if h23 : t < 168 then exact conv_shard_23 t (by omega) h23 else
  if h24 : t < 175 then exact conv_shard_24 t (by omega) h24 else
  if h25 : t < 182 then exact conv_shard_25 t (by omega) h25 else
  if h26 : t < 189 then exact conv_shard_26 t (by omega) h26 else
  if h27 : t < 196 then exact conv_shard_27 t (by omega) h27 else
  if h28 : t < 203 then exact conv_shard_28 t (by omega) h28 else
  if h29 : t < 210 then exact conv_shard_29 t (by omega) h29 else
  if h30 : t < 217 then exact conv_shard_30 t (by omega) h30 else
  if h31 : t < 224 then exact conv_shard_31 t (by omega) h31 else
  if h32 : t < 231 then exact conv_shard_32 t (by omega) h32 else
  if h33 : t < 238 then exact conv_shard_33 t (by omega) h33 else
  if h34 : t < 245 then exact conv_shard_34 t (by omega) h34 else
  if h35 : t < 252 then exact conv_shard_35 t (by omega) h35 else
  if h36 : t < 259 then exact conv_shard_36 t (by omega) h36 else
  if h37 : t < 266 then exact conv_shard_37 t (by omega) h37 else
  if h38 : t < 273 then exact conv_shard_38 t (by omega) h38 else
  if h39 : t < 280 then exact conv_shard_39 t (by omega) h39 else
  if h40 : t < 287 then exact conv_shard_40 t (by omega) h40 else
  exact conv_shard_41 t (by omega) ht'

end Erdos36UpperBound.DirectCert

end
