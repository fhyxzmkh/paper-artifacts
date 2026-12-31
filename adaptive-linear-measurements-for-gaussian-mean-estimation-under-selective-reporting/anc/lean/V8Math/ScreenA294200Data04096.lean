import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows04096_04128 : List CellEndpoint := [
  ⟨4016362,4268365⟩,
  ⟨4016247,4268256⟩,
  ⟨4016132,4268147⟩,
  ⟨4016017,4268038⟩,
  ⟨4015902,4267929⟩,
  ⟨4015787,4267820⟩,
  ⟨4015672,4267712⟩,
  ⟨4015557,4267603⟩,
  ⟨4015442,4267494⟩,
  ⟨4015327,4267385⟩,
  ⟨4015212,4267277⟩,
  ⟨4015097,4267168⟩,
  ⟨4014983,4267059⟩,
  ⟨4014868,4266951⟩,
  ⟨4014753,4266842⟩,
  ⟨4014638,4266733⟩,
  ⟨4014524,4266625⟩,
  ⟨4014409,4266516⟩,
  ⟨4014294,4266408⟩,
  ⟨4014180,4266299⟩,
  ⟨4014065,4266191⟩,
  ⟨4013950,4266082⟩,
  ⟨4013836,4265974⟩,
  ⟨4013721,4265866⟩,
  ⟨4013607,4265757⟩,
  ⟨4013492,4265649⟩,
  ⟨4013378,4265540⟩,
  ⟨4013263,4265432⟩,
  ⟨4013149,4265324⟩,
  ⟨4013035,4265216⟩,
  ⟨4012920,4265107⟩,
  ⟨4012806,4264999⟩
]

theorem screenA294200Block04096_04128 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04096 screenA294200Boundary04128 screenA294200Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4096 screenA294200Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04128_04160 : List CellEndpoint := [
  ⟨4012692,4264891⟩,
  ⟨4012577,4264783⟩,
  ⟨4012463,4264675⟩,
  ⟨4012349,4264567⟩,
  ⟨4012235,4264458⟩,
  ⟨4012120,4264350⟩,
  ⟨4012006,4264242⟩,
  ⟨4011892,4264134⟩,
  ⟨4011778,4264026⟩,
  ⟨4011664,4263918⟩,
  ⟨4011550,4263810⟩,
  ⟨4011436,4263702⟩,
  ⟨4011322,4263595⟩,
  ⟨4011208,4263487⟩,
  ⟨4011094,4263379⟩,
  ⟨4010980,4263271⟩,
  ⟨4010866,4263163⟩,
  ⟨4010752,4263055⟩,
  ⟨4010638,4262948⟩,
  ⟨4010524,4262840⟩,
  ⟨4010410,4262732⟩,
  ⟨4010297,4262624⟩,
  ⟨4010183,4262517⟩,
  ⟨4010069,4262409⟩,
  ⟨4009955,4262302⟩,
  ⟨4009842,4262194⟩,
  ⟨4009728,4262086⟩,
  ⟨4009614,4261979⟩,
  ⟨4009501,4261871⟩,
  ⟨4009387,4261764⟩,
  ⟨4009274,4261656⟩,
  ⟨4009160,4261549⟩
]

theorem screenA294200Block04128_04160 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04128 screenA294200Boundary04160 screenA294200Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4128 screenA294200Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04160_04192 : List CellEndpoint := [
  ⟨4009046,4261441⟩,
  ⟨4008933,4261334⟩,
  ⟨4008819,4261227⟩,
  ⟨4008706,4261119⟩,
  ⟨4008593,4261012⟩,
  ⟨4008479,4260905⟩,
  ⟨4008366,4260797⟩,
  ⟨4008252,4260690⟩,
  ⟨4008139,4260583⟩,
  ⟨4008026,4260476⟩,
  ⟨4007913,4260368⟩,
  ⟨4007799,4260261⟩,
  ⟨4007686,4260154⟩,
  ⟨4007573,4260047⟩,
  ⟨4007460,4259940⟩,
  ⟨4007346,4259833⟩,
  ⟨4007233,4259726⟩,
  ⟨4007120,4259619⟩,
  ⟨4007007,4259512⟩,
  ⟨4006894,4259405⟩,
  ⟨4006781,4259298⟩,
  ⟨4006668,4259191⟩,
  ⟨4006555,4259084⟩,
  ⟨4006442,4258977⟩,
  ⟨4006329,4258870⟩,
  ⟨4006216,4258763⟩,
  ⟨4006103,4258656⟩,
  ⟨4005990,4258549⟩,
  ⟨4005877,4258443⟩,
  ⟨4005765,4258336⟩,
  ⟨4005652,4258229⟩,
  ⟨4005539,4258122⟩
]

theorem screenA294200Block04160_04192 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04160 screenA294200Boundary04192 screenA294200Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4160 screenA294200Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04192_04224 : List CellEndpoint := [
  ⟨4005426,4258016⟩,
  ⟨4005314,4257909⟩,
  ⟨4005201,4257802⟩,
  ⟨4005088,4257696⟩,
  ⟨4004976,4257589⟩,
  ⟨4004863,4257483⟩,
  ⟨4004750,4257376⟩,
  ⟨4004638,4257269⟩,
  ⟨4004525,4257163⟩,
  ⟨4004413,4257056⟩,
  ⟨4004300,4256950⟩,
  ⟨4004188,4256844⟩,
  ⟨4004075,4256737⟩,
  ⟨4003963,4256631⟩,
  ⟨4003850,4256524⟩,
  ⟨4003738,4256418⟩,
  ⟨4003625,4256312⟩,
  ⟨4003513,4256205⟩,
  ⟨4003401,4256099⟩,
  ⟨4003288,4255993⟩,
  ⟨4003176,4255887⟩,
  ⟨4003064,4255780⟩,
  ⟨4002952,4255674⟩,
  ⟨4002840,4255568⟩,
  ⟨4002727,4255462⟩,
  ⟨4002615,4255356⟩,
  ⟨4002503,4255250⟩,
  ⟨4002391,4255144⟩,
  ⟨4002279,4255038⟩,
  ⟨4002167,4254932⟩,
  ⟨4002055,4254826⟩,
  ⟨4001943,4254720⟩
]

theorem screenA294200Block04192_04224 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04192 screenA294200Boundary04224 screenA294200Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4192 screenA294200Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04224_04256 : List CellEndpoint := [
  ⟨4001831,4254614⟩,
  ⟨4001719,4254508⟩,
  ⟨4001607,4254402⟩,
  ⟨4001495,4254296⟩,
  ⟨4001383,4254190⟩,
  ⟨4001271,4254084⟩,
  ⟨4001159,4253978⟩,
  ⟨4001047,4253872⟩,
  ⟨4000936,4253767⟩,
  ⟨4000824,4253661⟩,
  ⟨4000712,4253555⟩,
  ⟨4000600,4253449⟩,
  ⟨4000489,4253344⟩,
  ⟨4000377,4253238⟩,
  ⟨4000265,4253132⟩,
  ⟨4000154,4253027⟩,
  ⟨4000042,4252921⟩,
  ⟨3999930,4252816⟩,
  ⟨3999819,4252710⟩,
  ⟨3999707,4252605⟩,
  ⟨3999596,4252499⟩,
  ⟨3999484,4252394⟩,
  ⟨3999373,4252288⟩,
  ⟨3999261,4252183⟩,
  ⟨3999150,4252077⟩,
  ⟨3999039,4251972⟩,
  ⟨3998927,4251866⟩,
  ⟨3998816,4251761⟩,
  ⟨3998704,4251656⟩,
  ⟨3998593,4251550⟩,
  ⟨3998482,4251445⟩,
  ⟨3998371,4251340⟩
]

theorem screenA294200Block04224_04256 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04224 screenA294200Boundary04256 screenA294200Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4224 screenA294200Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04256_04288 : List CellEndpoint := [
  ⟨3998259,4251235⟩,
  ⟨3998148,4251129⟩,
  ⟨3998037,4251024⟩,
  ⟨3997926,4250919⟩,
  ⟨3997815,4250814⟩,
  ⟨3997704,4250709⟩,
  ⟨3997592,4250604⟩,
  ⟨3997481,4250499⟩,
  ⟨3997370,4250394⟩,
  ⟨3997259,4250289⟩,
  ⟨3997148,4250184⟩,
  ⟨3997037,4250079⟩,
  ⟨3996926,4249974⟩,
  ⟨3996815,4249869⟩,
  ⟨3996704,4249764⟩,
  ⟨3996594,4249659⟩,
  ⟨3996483,4249554⟩,
  ⟨3996372,4249449⟩,
  ⟨3996261,4249344⟩,
  ⟨3996150,4249239⟩,
  ⟨3996039,4249135⟩,
  ⟨3995929,4249030⟩,
  ⟨3995818,4248925⟩,
  ⟨3995707,4248820⟩,
  ⟨3995597,4248716⟩,
  ⟨3995486,4248611⟩,
  ⟨3995375,4248506⟩,
  ⟨3995265,4248402⟩,
  ⟨3995154,4248297⟩,
  ⟨3995043,4248192⟩,
  ⟨3994933,4248088⟩,
  ⟨3994822,4247983⟩
]

theorem screenA294200Block04256_04288 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04256 screenA294200Boundary04288 screenA294200Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4256 screenA294200Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04288_04320 : List CellEndpoint := [
  ⟨3994712,4247879⟩,
  ⟨3994601,4247774⟩,
  ⟨3994491,4247670⟩,
  ⟨3994381,4247565⟩,
  ⟨3994270,4247461⟩,
  ⟨3994160,4247356⟩,
  ⟨3994049,4247252⟩,
  ⟨3993939,4247148⟩,
  ⟨3993829,4247043⟩,
  ⟨3993718,4246939⟩,
  ⟨3993608,4246835⟩,
  ⟨3993498,4246730⟩,
  ⟨3993388,4246626⟩,
  ⟨3993278,4246522⟩,
  ⟨3993167,4246418⟩,
  ⟨3993057,4246313⟩,
  ⟨3992947,4246209⟩,
  ⟨3992837,4246105⟩,
  ⟨3992727,4246001⟩,
  ⟨3992617,4245897⟩,
  ⟨3992507,4245793⟩,
  ⟨3992397,4245689⟩,
  ⟨3992287,4245585⟩,
  ⟨3992177,4245481⟩,
  ⟨3992067,4245377⟩,
  ⟨3991957,4245273⟩,
  ⟨3991847,4245169⟩,
  ⟨3991737,4245065⟩,
  ⟨3991627,4244961⟩,
  ⟨3991517,4244857⟩,
  ⟨3991408,4244753⟩,
  ⟨3991298,4244649⟩
]

theorem screenA294200Block04288_04320 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04288 screenA294200Boundary04320 screenA294200Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4288 screenA294200Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04320_04352 : List CellEndpoint := [
  ⟨3991188,4244545⟩,
  ⟨3991078,4244441⟩,
  ⟨3990969,4244338⟩,
  ⟨3990859,4244234⟩,
  ⟨3990749,4244130⟩,
  ⟨3990639,4244026⟩,
  ⟨3990530,4243923⟩,
  ⟨3990420,4243819⟩,
  ⟨3990311,4243715⟩,
  ⟨3990201,4243612⟩,
  ⟨3990092,4243508⟩,
  ⟨3989982,4243405⟩,
  ⟨3989873,4243301⟩,
  ⟨3989763,4243197⟩,
  ⟨3989654,4243094⟩,
  ⟨3989544,4242990⟩,
  ⟨3989435,4242887⟩,
  ⟨3989325,4242783⟩,
  ⟨3989216,4242680⟩,
  ⟨3989107,4242577⟩,
  ⟨3988997,4242473⟩,
  ⟨3988888,4242370⟩,
  ⟨3988779,4242266⟩,
  ⟨3988670,4242163⟩,
  ⟨3988560,4242060⟩,
  ⟨3988451,4241957⟩,
  ⟨3988342,4241853⟩,
  ⟨3988233,4241750⟩,
  ⟨3988124,4241647⟩,
  ⟨3988015,4241544⟩,
  ⟨3987905,4241440⟩,
  ⟨3987796,4241337⟩
]

theorem screenA294200Block04320_04352 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04320 screenA294200Boundary04352 screenA294200Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4320 screenA294200Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04352_04384 : List CellEndpoint := [
  ⟨3987687,4241234⟩,
  ⟨3987578,4241131⟩,
  ⟨3987469,4241028⟩,
  ⟨3987360,4240925⟩,
  ⟨3987251,4240822⟩,
  ⟨3987142,4240719⟩,
  ⟨3987033,4240616⟩,
  ⟨3986925,4240513⟩,
  ⟨3986816,4240410⟩,
  ⟨3986707,4240307⟩,
  ⟨3986598,4240204⟩,
  ⟨3986489,4240101⟩,
  ⟨3986380,4239998⟩,
  ⟨3986272,4239895⟩,
  ⟨3986163,4239792⟩,
  ⟨3986054,4239690⟩,
  ⟨3985946,4239587⟩,
  ⟨3985837,4239484⟩,
  ⟨3985728,4239381⟩,
  ⟨3985620,4239278⟩,
  ⟨3985511,4239176⟩,
  ⟨3985402,4239073⟩,
  ⟨3985294,4238970⟩,
  ⟨3985185,4238868⟩,
  ⟨3985077,4238765⟩,
  ⟨3984968,4238662⟩,
  ⟨3984860,4238560⟩,
  ⟨3984751,4238457⟩,
  ⟨3984643,4238355⟩,
  ⟨3984535,4238252⟩,
  ⟨3984426,4238150⟩,
  ⟨3984318,4238047⟩
]

theorem screenA294200Block04352_04384 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04352 screenA294200Boundary04384 screenA294200Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4352 screenA294200Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04384_04416 : List CellEndpoint := [
  ⟨3984209,4237945⟩,
  ⟨3984101,4237842⟩,
  ⟨3983993,4237740⟩,
  ⟨3983885,4237638⟩,
  ⟨3983776,4237535⟩,
  ⟨3983668,4237433⟩,
  ⟨3983560,4237330⟩,
  ⟨3983452,4237228⟩,
  ⟨3983344,4237126⟩,
  ⟨3983235,4237024⟩,
  ⟨3983127,4236921⟩,
  ⟨3983019,4236819⟩,
  ⟨3982911,4236717⟩,
  ⟨3982803,4236615⟩,
  ⟨3982695,4236513⟩,
  ⟨3982587,4236410⟩,
  ⟨3982479,4236308⟩,
  ⟨3982371,4236206⟩,
  ⟨3982263,4236104⟩,
  ⟨3982155,4236002⟩,
  ⟨3982047,4235900⟩,
  ⟨3981939,4235798⟩,
  ⟨3981832,4235696⟩,
  ⟨3981724,4235594⟩,
  ⟨3981616,4235492⟩,
  ⟨3981508,4235390⟩,
  ⟨3981400,4235288⟩,
  ⟨3981293,4235186⟩,
  ⟨3981185,4235084⟩,
  ⟨3981077,4234983⟩,
  ⟨3980970,4234881⟩,
  ⟨3980862,4234779⟩
]

theorem screenA294200Block04384_04416 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04384 screenA294200Boundary04416 screenA294200Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4384 screenA294200Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04416_04448 : List CellEndpoint := [
  ⟨3980754,4234677⟩,
  ⟨3980647,4234575⟩,
  ⟨3980539,4234474⟩,
  ⟨3980431,4234372⟩,
  ⟨3980324,4234270⟩,
  ⟨3980216,4234168⟩,
  ⟨3980109,4234067⟩,
  ⟨3980001,4233965⟩,
  ⟨3979894,4233864⟩,
  ⟨3979786,4233762⟩,
  ⟨3979679,4233660⟩,
  ⟨3979572,4233559⟩,
  ⟨3979464,4233457⟩,
  ⟨3979357,4233356⟩,
  ⟨3979250,4233254⟩,
  ⟨3979142,4233153⟩,
  ⟨3979035,4233051⟩,
  ⟨3978928,4232950⟩,
  ⟨3978820,4232848⟩,
  ⟨3978713,4232747⟩,
  ⟨3978606,4232646⟩,
  ⟨3978499,4232544⟩,
  ⟨3978392,4232443⟩,
  ⟨3978285,4232342⟩,
  ⟨3978177,4232240⟩,
  ⟨3978070,4232139⟩,
  ⟨3977963,4232038⟩,
  ⟨3977856,4231937⟩,
  ⟨3977749,4231835⟩,
  ⟨3977642,4231734⟩,
  ⟨3977535,4231633⟩,
  ⟨3977428,4231532⟩
]

theorem screenA294200Block04416_04448 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04416 screenA294200Boundary04448 screenA294200Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4416 screenA294200Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04448_04480 : List CellEndpoint := [
  ⟨3977321,4231431⟩,
  ⟨3977214,4231330⟩,
  ⟨3977107,4231229⟩,
  ⟨3977001,4231128⟩,
  ⟨3976894,4231026⟩,
  ⟨3976787,4230925⟩,
  ⟨3976680,4230824⟩,
  ⟨3976573,4230723⟩,
  ⟨3976466,4230623⟩,
  ⟨3976360,4230522⟩,
  ⟨3976253,4230421⟩,
  ⟨3976146,4230320⟩,
  ⟨3976040,4230219⟩,
  ⟨3975933,4230118⟩,
  ⟨3975826,4230017⟩,
  ⟨3975720,4229916⟩,
  ⟨3975613,4229816⟩,
  ⟨3975506,4229715⟩,
  ⟨3975400,4229614⟩,
  ⟨3975293,4229513⟩,
  ⟨3975187,4229413⟩,
  ⟨3975080,4229312⟩,
  ⟨3974974,4229211⟩,
  ⟨3974867,4229111⟩,
  ⟨3974761,4229010⟩,
  ⟨3974655,4228909⟩,
  ⟨3974548,4228809⟩,
  ⟨3974442,4228708⟩,
  ⟨3974335,4228608⟩,
  ⟨3974229,4228507⟩,
  ⟨3974123,4228406⟩,
  ⟨3974016,4228306⟩
]

theorem screenA294200Block04448_04480 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04448 screenA294200Boundary04480 screenA294200Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4448 screenA294200Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04480_04512 : List CellEndpoint := [
  ⟨3973910,4228205⟩,
  ⟨3973804,4228105⟩,
  ⟨3973698,4228005⟩,
  ⟨3973592,4227904⟩,
  ⟨3973485,4227804⟩,
  ⟨3973379,4227703⟩,
  ⟨3973273,4227603⟩,
  ⟨3973167,4227503⟩,
  ⟨3973061,4227402⟩,
  ⟨3972955,4227302⟩,
  ⟨3972849,4227202⟩,
  ⟨3972743,4227102⟩,
  ⟨3972637,4227001⟩,
  ⟨3972531,4226901⟩,
  ⟨3972425,4226801⟩,
  ⟨3972319,4226701⟩,
  ⟨3972213,4226601⟩,
  ⟨3972107,4226501⟩,
  ⟨3972001,4226400⟩,
  ⟨3971895,4226300⟩,
  ⟨3971789,4226200⟩,
  ⟨3971684,4226100⟩,
  ⟨3971578,4226000⟩,
  ⟨3971472,4225900⟩,
  ⟨3971366,4225800⟩,
  ⟨3971260,4225700⟩,
  ⟨3971155,4225600⟩,
  ⟨3971049,4225500⟩,
  ⟨3970943,4225400⟩,
  ⟨3970838,4225300⟩,
  ⟨3970732,4225201⟩,
  ⟨3970626,4225101⟩
]

theorem screenA294200Block04480_04512 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04480 screenA294200Boundary04512 screenA294200Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4480 screenA294200Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04512_04544 : List CellEndpoint := [
  ⟨3970521,4225001⟩,
  ⟨3970415,4224901⟩,
  ⟨3970310,4224801⟩,
  ⟨3970204,4224702⟩,
  ⟨3970099,4224602⟩,
  ⟨3969993,4224502⟩,
  ⟨3969888,4224402⟩,
  ⟨3969782,4224303⟩,
  ⟨3969677,4224203⟩,
  ⟨3969571,4224103⟩,
  ⟨3969466,4224004⟩,
  ⟨3969361,4223904⟩,
  ⟨3969255,4223805⟩,
  ⟨3969150,4223705⟩,
  ⟨3969045,4223605⟩,
  ⟨3968939,4223506⟩,
  ⟨3968834,4223406⟩,
  ⟨3968729,4223307⟩,
  ⟨3968624,4223207⟩,
  ⟨3968519,4223108⟩,
  ⟨3968413,4223008⟩,
  ⟨3968308,4222909⟩,
  ⟨3968203,4222810⟩,
  ⟨3968098,4222710⟩,
  ⟨3967993,4222611⟩,
  ⟨3967888,4222512⟩,
  ⟨3967783,4222412⟩,
  ⟨3967678,4222313⟩,
  ⟨3967573,4222214⟩,
  ⟨3967468,4222114⟩,
  ⟨3967363,4222015⟩,
  ⟨3967258,4221916⟩
]

theorem screenA294200Block04512_04544 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04512 screenA294200Boundary04544 screenA294200Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4512 screenA294200Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04544_04576 : List CellEndpoint := [
  ⟨3967153,4221817⟩,
  ⟨3967048,4221718⟩,
  ⟨3966943,4221618⟩,
  ⟨3966838,4221519⟩,
  ⟨3966733,4221420⟩,
  ⟨3966628,4221321⟩,
  ⟨3966524,4221222⟩,
  ⟨3966419,4221123⟩,
  ⟨3966314,4221024⟩,
  ⟨3966209,4220925⟩,
  ⟨3966105,4220826⟩,
  ⟨3966000,4220727⟩,
  ⟨3965895,4220628⟩,
  ⟨3965791,4220529⟩,
  ⟨3965686,4220430⟩,
  ⟨3965581,4220331⟩,
  ⟨3965477,4220232⟩,
  ⟨3965372,4220133⟩,
  ⟨3965268,4220035⟩,
  ⟨3965163,4219936⟩,
  ⟨3965059,4219837⟩,
  ⟨3964954,4219738⟩,
  ⟨3964850,4219639⟩,
  ⟨3964745,4219541⟩,
  ⟨3964641,4219442⟩,
  ⟨3964536,4219343⟩,
  ⟨3964432,4219245⟩,
  ⟨3964327,4219146⟩,
  ⟨3964223,4219047⟩,
  ⟨3964119,4218949⟩,
  ⟨3964014,4218850⟩,
  ⟨3963910,4218751⟩
]

theorem screenA294200Block04544_04576 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04544 screenA294200Boundary04576 screenA294200Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4544 screenA294200Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04576_04608 : List CellEndpoint := [
  ⟨3963806,4218653⟩,
  ⟨3963702,4218554⟩,
  ⟨3963597,4218456⟩,
  ⟨3963493,4218357⟩,
  ⟨3963389,4218259⟩,
  ⟨3963285,4218160⟩,
  ⟨3963181,4218062⟩,
  ⟨3963076,4217963⟩,
  ⟨3962972,4217865⟩,
  ⟨3962868,4217767⟩,
  ⟨3962764,4217668⟩,
  ⟨3962660,4217570⟩,
  ⟨3962556,4217472⟩,
  ⟨3962452,4217373⟩,
  ⟨3962348,4217275⟩,
  ⟨3962244,4217177⟩,
  ⟨3962140,4217078⟩,
  ⟨3962036,4216980⟩,
  ⟨3961932,4216882⟩,
  ⟨3961828,4216784⟩,
  ⟨3961725,4216686⟩,
  ⟨3961621,4216587⟩,
  ⟨3961517,4216489⟩,
  ⟨3961413,4216391⟩,
  ⟨3961309,4216293⟩,
  ⟨3961205,4216195⟩,
  ⟨3961102,4216097⟩,
  ⟨3960998,4215999⟩,
  ⟨3960894,4215901⟩,
  ⟨3960791,4215803⟩,
  ⟨3960687,4215705⟩,
  ⟨3960583,4215607⟩
]

theorem screenA294200Block04576_04608 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04576 screenA294200Boundary04608 screenA294200Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 4576 screenA294200Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows04096_04160 : List CellEndpoint := screenA294200Rows04096_04128++screenA294200Rows04128_04160
theorem screenA294200Block04096_04160 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04096 screenA294200Boundary04160 screenA294200Rows04096_04160 :=
  screenA294200Block04096_04128.append screenA294200Block04128_04160

def screenA294200Rows04160_04224 : List CellEndpoint := screenA294200Rows04160_04192++screenA294200Rows04192_04224
theorem screenA294200Block04160_04224 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04160 screenA294200Boundary04224 screenA294200Rows04160_04224 :=
  screenA294200Block04160_04192.append screenA294200Block04192_04224

def screenA294200Rows04096_04224 : List CellEndpoint := screenA294200Rows04096_04160++screenA294200Rows04160_04224
theorem screenA294200Block04096_04224 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04096 screenA294200Boundary04224 screenA294200Rows04096_04224 :=
  screenA294200Block04096_04160.append screenA294200Block04160_04224

def screenA294200Rows04224_04288 : List CellEndpoint := screenA294200Rows04224_04256++screenA294200Rows04256_04288
theorem screenA294200Block04224_04288 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04224 screenA294200Boundary04288 screenA294200Rows04224_04288 :=
  screenA294200Block04224_04256.append screenA294200Block04256_04288

def screenA294200Rows04288_04352 : List CellEndpoint := screenA294200Rows04288_04320++screenA294200Rows04320_04352
theorem screenA294200Block04288_04352 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04288 screenA294200Boundary04352 screenA294200Rows04288_04352 :=
  screenA294200Block04288_04320.append screenA294200Block04320_04352

def screenA294200Rows04224_04352 : List CellEndpoint := screenA294200Rows04224_04288++screenA294200Rows04288_04352
theorem screenA294200Block04224_04352 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04224 screenA294200Boundary04352 screenA294200Rows04224_04352 :=
  screenA294200Block04224_04288.append screenA294200Block04288_04352

def screenA294200Rows04096_04352 : List CellEndpoint := screenA294200Rows04096_04224++screenA294200Rows04224_04352
theorem screenA294200Block04096_04352 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04096 screenA294200Boundary04352 screenA294200Rows04096_04352 :=
  screenA294200Block04096_04224.append screenA294200Block04224_04352

def screenA294200Rows04352_04416 : List CellEndpoint := screenA294200Rows04352_04384++screenA294200Rows04384_04416
theorem screenA294200Block04352_04416 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04352 screenA294200Boundary04416 screenA294200Rows04352_04416 :=
  screenA294200Block04352_04384.append screenA294200Block04384_04416

def screenA294200Rows04416_04480 : List CellEndpoint := screenA294200Rows04416_04448++screenA294200Rows04448_04480
theorem screenA294200Block04416_04480 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04416 screenA294200Boundary04480 screenA294200Rows04416_04480 :=
  screenA294200Block04416_04448.append screenA294200Block04448_04480

def screenA294200Rows04352_04480 : List CellEndpoint := screenA294200Rows04352_04416++screenA294200Rows04416_04480
theorem screenA294200Block04352_04480 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04352 screenA294200Boundary04480 screenA294200Rows04352_04480 :=
  screenA294200Block04352_04416.append screenA294200Block04416_04480

def screenA294200Rows04480_04544 : List CellEndpoint := screenA294200Rows04480_04512++screenA294200Rows04512_04544
theorem screenA294200Block04480_04544 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04480 screenA294200Boundary04544 screenA294200Rows04480_04544 :=
  screenA294200Block04480_04512.append screenA294200Block04512_04544

def screenA294200Rows04544_04608 : List CellEndpoint := screenA294200Rows04544_04576++screenA294200Rows04576_04608
theorem screenA294200Block04544_04608 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04544 screenA294200Boundary04608 screenA294200Rows04544_04608 :=
  screenA294200Block04544_04576.append screenA294200Block04576_04608

def screenA294200Rows04480_04608 : List CellEndpoint := screenA294200Rows04480_04544++screenA294200Rows04544_04608
theorem screenA294200Block04480_04608 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04480 screenA294200Boundary04608 screenA294200Rows04480_04608 :=
  screenA294200Block04480_04544.append screenA294200Block04544_04608

def screenA294200Rows04352_04608 : List CellEndpoint := screenA294200Rows04352_04480++screenA294200Rows04480_04608
theorem screenA294200Block04352_04608 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04352 screenA294200Boundary04608 screenA294200Rows04352_04608 :=
  screenA294200Block04352_04480.append screenA294200Block04480_04608

def screenA294200Rows04096_04608 : List CellEndpoint := screenA294200Rows04096_04352++screenA294200Rows04352_04608
theorem screenA294200Block04096_04608 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04096 screenA294200Boundary04608 screenA294200Rows04096_04608 :=
  screenA294200Block04096_04352.append screenA294200Block04352_04608

end V8.RealModel.ScreenGrid
