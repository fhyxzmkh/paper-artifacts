import V8Math.ScreenB570600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB570600Rows10240_10272 : List CellEndpoint := [
  ⟨3741419,4010414⟩,
  ⟨3741370,4010368⟩,
  ⟨3741320,4010322⟩,
  ⟨3741270,4010276⟩,
  ⟨3741220,4010230⟩,
  ⟨3741170,4010183⟩,
  ⟨3741120,4010137⟩,
  ⟨3741071,4010091⟩,
  ⟨3741021,4010045⟩,
  ⟨3740971,4009999⟩,
  ⟨3740921,4009953⟩,
  ⟨3740871,4009907⟩,
  ⟨3740821,4009861⟩,
  ⟨3740772,4009815⟩,
  ⟨3740722,4009769⟩,
  ⟨3740672,4009723⟩,
  ⟨3740622,4009677⟩,
  ⟨3740572,4009631⟩,
  ⟨3740523,4009585⟩,
  ⟨3740473,4009539⟩,
  ⟨3740423,4009493⟩,
  ⟨3740373,4009447⟩,
  ⟨3740324,4009400⟩,
  ⟨3740274,4009354⟩,
  ⟨3740224,4009308⟩,
  ⟨3740174,4009262⟩,
  ⟨3740124,4009216⟩,
  ⟨3740075,4009170⟩,
  ⟨3740025,4009124⟩,
  ⟨3739975,4009078⟩,
  ⟨3739926,4009032⟩,
  ⟨3739876,4008986⟩
]

theorem screenB570600Block10240_10272 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10240 screenB570600Boundary10272 screenB570600Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10240 screenB570600Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10272_10304 : List CellEndpoint := [
  ⟨3739826,4008940⟩,
  ⟨3739776,4008894⟩,
  ⟨3739727,4008848⟩,
  ⟨3739677,4008803⟩,
  ⟨3739627,4008757⟩,
  ⟨3739577,4008711⟩,
  ⟨3739528,4008665⟩,
  ⟨3739478,4008619⟩,
  ⟨3739428,4008573⟩,
  ⟨3739379,4008527⟩,
  ⟨3739329,4008481⟩,
  ⟨3739279,4008435⟩,
  ⟨3739230,4008389⟩,
  ⟨3739180,4008343⟩,
  ⟨3739130,4008297⟩,
  ⟨3739081,4008251⟩,
  ⟨3739031,4008205⟩,
  ⟨3738981,4008159⟩,
  ⟨3738932,4008113⟩,
  ⟨3738882,4008067⟩,
  ⟨3738832,4008022⟩,
  ⟨3738783,4007976⟩,
  ⟨3738733,4007930⟩,
  ⟨3738683,4007884⟩,
  ⟨3738634,4007838⟩,
  ⟨3738584,4007792⟩,
  ⟨3738535,4007746⟩,
  ⟨3738485,4007700⟩,
  ⟨3738435,4007654⟩,
  ⟨3738386,4007609⟩,
  ⟨3738336,4007563⟩,
  ⟨3738286,4007517⟩
]

theorem screenB570600Block10272_10304 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10272 screenB570600Boundary10304 screenB570600Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10272 screenB570600Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10304_10336 : List CellEndpoint := [
  ⟨3738237,4007471⟩,
  ⟨3738187,4007425⟩,
  ⟨3738138,4007379⟩,
  ⟨3738088,4007333⟩,
  ⟨3738038,4007288⟩,
  ⟨3737989,4007242⟩,
  ⟨3737939,4007196⟩,
  ⟨3737890,4007150⟩,
  ⟨3737840,4007104⟩,
  ⟨3737791,4007058⟩,
  ⟨3737741,4007013⟩,
  ⟨3737691,4006967⟩,
  ⟨3737642,4006921⟩,
  ⟨3737592,4006875⟩,
  ⟨3737543,4006829⟩,
  ⟨3737493,4006784⟩,
  ⟨3737444,4006738⟩,
  ⟨3737394,4006692⟩,
  ⟨3737345,4006646⟩,
  ⟨3737295,4006600⟩,
  ⟨3737246,4006555⟩,
  ⟨3737196,4006509⟩,
  ⟨3737146,4006463⟩,
  ⟨3737097,4006417⟩,
  ⟨3737047,4006372⟩,
  ⟨3736998,4006326⟩,
  ⟨3736948,4006280⟩,
  ⟨3736899,4006234⟩,
  ⟨3736849,4006189⟩,
  ⟨3736800,4006143⟩,
  ⟨3736750,4006097⟩,
  ⟨3736701,4006051⟩
]

theorem screenB570600Block10304_10336 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10304 screenB570600Boundary10336 screenB570600Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10304 screenB570600Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10336_10368 : List CellEndpoint := [
  ⟨3736651,4006006⟩,
  ⟨3736602,4005960⟩,
  ⟨3736552,4005914⟩,
  ⟨3736503,4005868⟩,
  ⟨3736454,4005823⟩,
  ⟨3736404,4005777⟩,
  ⟨3736355,4005731⟩,
  ⟨3736305,4005686⟩,
  ⟨3736256,4005640⟩,
  ⟨3736206,4005594⟩,
  ⟨3736157,4005548⟩,
  ⟨3736107,4005503⟩,
  ⟨3736058,4005457⟩,
  ⟨3736009,4005411⟩,
  ⟨3735959,4005366⟩,
  ⟨3735910,4005320⟩,
  ⟨3735860,4005274⟩,
  ⟨3735811,4005229⟩,
  ⟨3735761,4005183⟩,
  ⟨3735712,4005137⟩,
  ⟨3735663,4005092⟩,
  ⟨3735613,4005046⟩,
  ⟨3735564,4005000⟩,
  ⟨3735514,4004955⟩,
  ⟨3735465,4004909⟩,
  ⟨3735416,4004864⟩,
  ⟨3735366,4004818⟩,
  ⟨3735317,4004772⟩,
  ⟨3735268,4004727⟩,
  ⟨3735218,4004681⟩,
  ⟨3735169,4004635⟩,
  ⟨3735119,4004590⟩
]

theorem screenB570600Block10336_10368 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10336 screenB570600Boundary10368 screenB570600Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10336 screenB570600Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10368_10400 : List CellEndpoint := [
  ⟨3735070,4004544⟩,
  ⟨3735021,4004499⟩,
  ⟨3734971,4004453⟩,
  ⟨3734922,4004407⟩,
  ⟨3734873,4004362⟩,
  ⟨3734823,4004316⟩,
  ⟨3734774,4004271⟩,
  ⟨3734725,4004225⟩,
  ⟨3734675,4004180⟩,
  ⟨3734626,4004134⟩,
  ⟨3734577,4004088⟩,
  ⟨3734527,4004043⟩,
  ⟨3734478,4003997⟩,
  ⟨3734429,4003952⟩,
  ⟨3734379,4003906⟩,
  ⟨3734330,4003861⟩,
  ⟨3734281,4003815⟩,
  ⟨3734232,4003770⟩,
  ⟨3734182,4003724⟩,
  ⟨3734133,4003678⟩,
  ⟨3734084,4003633⟩,
  ⟨3734034,4003587⟩,
  ⟨3733985,4003542⟩,
  ⟨3733936,4003496⟩,
  ⟨3733887,4003451⟩,
  ⟨3733837,4003405⟩,
  ⟨3733788,4003360⟩,
  ⟨3733739,4003314⟩,
  ⟨3733690,4003269⟩,
  ⟨3733640,4003223⟩,
  ⟨3733591,4003178⟩,
  ⟨3733542,4003132⟩
]

theorem screenB570600Block10368_10400 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10368 screenB570600Boundary10400 screenB570600Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10368 screenB570600Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10400_10432 : List CellEndpoint := [
  ⟨3733493,4003087⟩,
  ⟨3733443,4003041⟩,
  ⟨3733394,4002996⟩,
  ⟨3733345,4002951⟩,
  ⟨3733296,4002905⟩,
  ⟨3733247,4002860⟩,
  ⟨3733197,4002814⟩,
  ⟨3733148,4002769⟩,
  ⟨3733099,4002723⟩,
  ⟨3733050,4002678⟩,
  ⟨3733001,4002632⟩,
  ⟨3732951,4002587⟩,
  ⟨3732902,4002541⟩,
  ⟨3732853,4002496⟩,
  ⟨3732804,4002451⟩,
  ⟨3732755,4002405⟩,
  ⟨3732706,4002360⟩,
  ⟨3732656,4002314⟩,
  ⟨3732607,4002269⟩,
  ⟨3732558,4002224⟩,
  ⟨3732509,4002178⟩,
  ⟨3732460,4002133⟩,
  ⟨3732411,4002087⟩,
  ⟨3732362,4002042⟩,
  ⟨3732312,4001997⟩,
  ⟨3732263,4001951⟩,
  ⟨3732214,4001906⟩,
  ⟨3732165,4001860⟩,
  ⟨3732116,4001815⟩,
  ⟨3732067,4001770⟩,
  ⟨3732018,4001724⟩,
  ⟨3731969,4001679⟩
]

theorem screenB570600Block10400_10432 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10400 screenB570600Boundary10432 screenB570600Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10400 screenB570600Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10432_10464 : List CellEndpoint := [
  ⟨3731919,4001634⟩,
  ⟨3731870,4001588⟩,
  ⟨3731821,4001543⟩,
  ⟨3731772,4001498⟩,
  ⟨3731723,4001452⟩,
  ⟨3731674,4001407⟩,
  ⟨3731625,4001362⟩,
  ⟨3731576,4001316⟩,
  ⟨3731527,4001271⟩,
  ⟨3731478,4001226⟩,
  ⟨3731429,4001180⟩,
  ⟨3731380,4001135⟩,
  ⟨3731330,4001090⟩,
  ⟨3731281,4001044⟩,
  ⟨3731232,4000999⟩,
  ⟨3731183,4000954⟩,
  ⟨3731134,4000908⟩,
  ⟨3731085,4000863⟩,
  ⟨3731036,4000818⟩,
  ⟨3730987,4000773⟩,
  ⟨3730938,4000727⟩,
  ⟨3730889,4000682⟩,
  ⟨3730840,4000637⟩,
  ⟨3730791,4000592⟩,
  ⟨3730742,4000546⟩,
  ⟨3730693,4000501⟩,
  ⟨3730644,4000456⟩,
  ⟨3730595,4000410⟩,
  ⟨3730546,4000365⟩,
  ⟨3730497,4000320⟩,
  ⟨3730448,4000275⟩,
  ⟨3730399,4000230⟩
]

theorem screenB570600Block10432_10464 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10432 screenB570600Boundary10464 screenB570600Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10432 screenB570600Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10464_10496 : List CellEndpoint := [
  ⟨3730350,4000184⟩,
  ⟨3730301,4000139⟩,
  ⟨3730252,4000094⟩,
  ⟨3730203,4000049⟩,
  ⟨3730154,4000003⟩,
  ⟨3730105,3999958⟩,
  ⟨3730056,3999913⟩,
  ⟨3730007,3999868⟩,
  ⟨3729958,3999823⟩,
  ⟨3729909,3999777⟩,
  ⟨3729860,3999732⟩,
  ⟨3729811,3999687⟩,
  ⟨3729762,3999642⟩,
  ⟨3729713,3999597⟩,
  ⟨3729664,3999551⟩,
  ⟨3729616,3999506⟩,
  ⟨3729567,3999461⟩,
  ⟨3729518,3999416⟩,
  ⟨3729469,3999371⟩,
  ⟨3729420,3999326⟩,
  ⟨3729371,3999280⟩,
  ⟨3729322,3999235⟩,
  ⟨3729273,3999190⟩,
  ⟨3729224,3999145⟩,
  ⟨3729175,3999100⟩,
  ⟨3729126,3999055⟩,
  ⟨3729078,3999010⟩,
  ⟨3729029,3998964⟩,
  ⟨3728980,3998919⟩,
  ⟨3728931,3998874⟩,
  ⟨3728882,3998829⟩,
  ⟨3728833,3998784⟩
]

theorem screenB570600Block10464_10496 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10464 screenB570600Boundary10496 screenB570600Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10464 screenB570600Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10496_10528 : List CellEndpoint := [
  ⟨3728784,3998739⟩,
  ⟨3728735,3998694⟩,
  ⟨3728687,3998649⟩,
  ⟨3728638,3998604⟩,
  ⟨3728589,3998559⟩,
  ⟨3728540,3998513⟩,
  ⟨3728491,3998468⟩,
  ⟨3728442,3998423⟩,
  ⟨3728393,3998378⟩,
  ⟨3728345,3998333⟩,
  ⟨3728296,3998288⟩,
  ⟨3728247,3998243⟩,
  ⟨3728198,3998198⟩,
  ⟨3728149,3998153⟩,
  ⟨3728101,3998108⟩,
  ⟨3728052,3998063⟩,
  ⟨3728003,3998018⟩,
  ⟨3727954,3997973⟩,
  ⟨3727905,3997928⟩,
  ⟨3727857,3997883⟩,
  ⟨3727808,3997838⟩,
  ⟨3727759,3997793⟩,
  ⟨3727710,3997747⟩,
  ⟨3727661,3997702⟩,
  ⟨3727613,3997657⟩,
  ⟨3727564,3997612⟩,
  ⟨3727515,3997567⟩,
  ⟨3727466,3997522⟩,
  ⟨3727418,3997477⟩,
  ⟨3727369,3997432⟩,
  ⟨3727320,3997387⟩,
  ⟨3727271,3997342⟩
]

theorem screenB570600Block10496_10528 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10496 screenB570600Boundary10528 screenB570600Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10496 screenB570600Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10528_10560 : List CellEndpoint := [
  ⟨3727223,3997297⟩,
  ⟨3727174,3997252⟩,
  ⟨3727125,3997208⟩,
  ⟨3727076,3997163⟩,
  ⟨3727028,3997118⟩,
  ⟨3726979,3997073⟩,
  ⟨3726930,3997028⟩,
  ⟨3726881,3996983⟩,
  ⟨3726833,3996938⟩,
  ⟨3726784,3996893⟩,
  ⟨3726735,3996848⟩,
  ⟨3726687,3996803⟩,
  ⟨3726638,3996758⟩,
  ⟨3726589,3996713⟩,
  ⟨3726541,3996668⟩,
  ⟨3726492,3996623⟩,
  ⟨3726443,3996578⟩,
  ⟨3726394,3996533⟩,
  ⟨3726346,3996488⟩,
  ⟨3726297,3996443⟩,
  ⟨3726248,3996399⟩,
  ⟨3726200,3996354⟩,
  ⟨3726151,3996309⟩,
  ⟨3726102,3996264⟩,
  ⟨3726054,3996219⟩,
  ⟨3726005,3996174⟩,
  ⟨3725957,3996129⟩,
  ⟨3725908,3996084⟩,
  ⟨3725859,3996039⟩,
  ⟨3725811,3995995⟩,
  ⟨3725762,3995950⟩,
  ⟨3725713,3995905⟩
]

theorem screenB570600Block10528_10560 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10528 screenB570600Boundary10560 screenB570600Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10528 screenB570600Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10560_10592 : List CellEndpoint := [
  ⟨3725665,3995860⟩,
  ⟨3725616,3995815⟩,
  ⟨3725568,3995770⟩,
  ⟨3725519,3995725⟩,
  ⟨3725470,3995681⟩,
  ⟨3725422,3995636⟩,
  ⟨3725373,3995591⟩,
  ⟨3725324,3995546⟩,
  ⟨3725276,3995501⟩,
  ⟨3725227,3995456⟩,
  ⟨3725179,3995411⟩,
  ⟨3725130,3995367⟩,
  ⟨3725082,3995322⟩,
  ⟨3725033,3995277⟩,
  ⟨3724984,3995232⟩,
  ⟨3724936,3995187⟩,
  ⟨3724887,3995143⟩,
  ⟨3724839,3995098⟩,
  ⟨3724790,3995053⟩,
  ⟨3724742,3995008⟩,
  ⟨3724693,3994963⟩,
  ⟨3724644,3994919⟩,
  ⟨3724596,3994874⟩,
  ⟨3724547,3994829⟩,
  ⟨3724499,3994784⟩,
  ⟨3724450,3994740⟩,
  ⟨3724402,3994695⟩,
  ⟨3724353,3994650⟩,
  ⟨3724305,3994605⟩,
  ⟨3724256,3994561⟩,
  ⟨3724208,3994516⟩,
  ⟨3724159,3994471⟩
]

theorem screenB570600Block10560_10592 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10560 screenB570600Boundary10592 screenB570600Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10560 screenB570600Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10592_10624 : List CellEndpoint := [
  ⟨3724111,3994426⟩,
  ⟨3724062,3994382⟩,
  ⟨3724014,3994337⟩,
  ⟨3723965,3994292⟩,
  ⟨3723917,3994247⟩,
  ⟨3723868,3994203⟩,
  ⟨3723820,3994158⟩,
  ⟨3723771,3994113⟩,
  ⟨3723723,3994068⟩,
  ⟨3723674,3994024⟩,
  ⟨3723626,3993979⟩,
  ⟨3723577,3993934⟩,
  ⟨3723529,3993890⟩,
  ⟨3723481,3993845⟩,
  ⟨3723432,3993800⟩,
  ⟨3723384,3993756⟩,
  ⟨3723335,3993711⟩,
  ⟨3723287,3993666⟩,
  ⟨3723238,3993622⟩,
  ⟨3723190,3993577⟩,
  ⟨3723141,3993532⟩,
  ⟨3723093,3993488⟩,
  ⟨3723045,3993443⟩,
  ⟨3722996,3993398⟩,
  ⟨3722948,3993354⟩,
  ⟨3722899,3993309⟩,
  ⟨3722851,3993264⟩,
  ⟨3722802,3993220⟩,
  ⟨3722754,3993175⟩,
  ⟨3722706,3993130⟩,
  ⟨3722657,3993086⟩,
  ⟨3722609,3993041⟩
]

theorem screenB570600Block10592_10624 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10592 screenB570600Boundary10624 screenB570600Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10592 screenB570600Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10624_10656 : List CellEndpoint := [
  ⟨3722560,3992996⟩,
  ⟨3722512,3992952⟩,
  ⟨3722464,3992907⟩,
  ⟨3722415,3992863⟩,
  ⟨3722367,3992818⟩,
  ⟨3722319,3992773⟩,
  ⟨3722270,3992729⟩,
  ⟨3722222,3992684⟩,
  ⟨3722174,3992640⟩,
  ⟨3722125,3992595⟩,
  ⟨3722077,3992550⟩,
  ⟨3722028,3992506⟩,
  ⟨3721980,3992461⟩,
  ⟨3721932,3992417⟩,
  ⟨3721883,3992372⟩,
  ⟨3721835,3992328⟩,
  ⟨3721787,3992283⟩,
  ⟨3721738,3992238⟩,
  ⟨3721690,3992194⟩,
  ⟨3721642,3992149⟩,
  ⟨3721593,3992105⟩,
  ⟨3721545,3992060⟩,
  ⟨3721497,3992016⟩,
  ⟨3721449,3991971⟩,
  ⟨3721400,3991927⟩,
  ⟨3721352,3991882⟩,
  ⟨3721304,3991838⟩,
  ⟨3721255,3991793⟩,
  ⟨3721207,3991749⟩,
  ⟨3721159,3991704⟩,
  ⟨3721111,3991660⟩,
  ⟨3721062,3991615⟩
]

theorem screenB570600Block10624_10656 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10624 screenB570600Boundary10656 screenB570600Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10624 screenB570600Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10656_10688 : List CellEndpoint := [
  ⟨3721014,3991571⟩,
  ⟨3720966,3991526⟩,
  ⟨3720917,3991482⟩,
  ⟨3720869,3991437⟩,
  ⟨3720821,3991393⟩,
  ⟨3720773,3991348⟩,
  ⟨3720724,3991304⟩,
  ⟨3720676,3991259⟩,
  ⟨3720628,3991215⟩,
  ⟨3720580,3991170⟩,
  ⟨3720531,3991126⟩,
  ⟨3720483,3991081⟩,
  ⟨3720435,3991037⟩,
  ⟨3720387,3990992⟩,
  ⟨3720339,3990948⟩,
  ⟨3720290,3990903⟩,
  ⟨3720242,3990859⟩,
  ⟨3720194,3990815⟩,
  ⟨3720146,3990770⟩,
  ⟨3720098,3990726⟩,
  ⟨3720049,3990681⟩,
  ⟨3720001,3990637⟩,
  ⟨3719953,3990592⟩,
  ⟨3719905,3990548⟩,
  ⟨3719857,3990504⟩,
  ⟨3719808,3990459⟩,
  ⟨3719760,3990415⟩,
  ⟨3719712,3990370⟩,
  ⟨3719664,3990326⟩,
  ⟨3719616,3990282⟩,
  ⟨3719568,3990237⟩,
  ⟨3719519,3990193⟩
]

theorem screenB570600Block10656_10688 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10656 screenB570600Boundary10688 screenB570600Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10656 screenB570600Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10688_10720 : List CellEndpoint := [
  ⟨3719471,3990148⟩,
  ⟨3719423,3990104⟩,
  ⟨3719375,3990060⟩,
  ⟨3719327,3990015⟩,
  ⟨3719279,3989971⟩,
  ⟨3719231,3989927⟩,
  ⟨3719182,3989882⟩,
  ⟨3719134,3989838⟩,
  ⟨3719086,3989793⟩,
  ⟨3719038,3989749⟩,
  ⟨3718990,3989705⟩,
  ⟨3718942,3989660⟩,
  ⟨3718894,3989616⟩,
  ⟨3718846,3989572⟩,
  ⟨3718798,3989527⟩,
  ⟨3718749,3989483⟩,
  ⟨3718701,3989439⟩,
  ⟨3718653,3989394⟩,
  ⟨3718605,3989350⟩,
  ⟨3718557,3989306⟩,
  ⟨3718509,3989261⟩,
  ⟨3718461,3989217⟩,
  ⟨3718413,3989173⟩,
  ⟨3718365,3989129⟩,
  ⟨3718317,3989084⟩,
  ⟨3718269,3989040⟩,
  ⟨3718221,3988996⟩,
  ⟨3718173,3988951⟩,
  ⟨3718125,3988907⟩,
  ⟨3718077,3988863⟩,
  ⟨3718028,3988819⟩,
  ⟨3717980,3988774⟩
]

theorem screenB570600Block10688_10720 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10688 screenB570600Boundary10720 screenB570600Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10688 screenB570600Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10720_10752 : List CellEndpoint := [
  ⟨3717932,3988730⟩,
  ⟨3717884,3988686⟩,
  ⟨3717836,3988642⟩,
  ⟨3717788,3988597⟩,
  ⟨3717740,3988553⟩,
  ⟨3717692,3988509⟩,
  ⟨3717644,3988465⟩,
  ⟨3717596,3988420⟩,
  ⟨3717548,3988376⟩,
  ⟨3717500,3988332⟩,
  ⟨3717452,3988288⟩,
  ⟨3717404,3988243⟩,
  ⟨3717356,3988199⟩,
  ⟨3717308,3988155⟩,
  ⟨3717260,3988111⟩,
  ⟨3717212,3988066⟩,
  ⟨3717164,3988022⟩,
  ⟨3717116,3987978⟩,
  ⟨3717068,3987934⟩,
  ⟨3717020,3987890⟩,
  ⟨3716972,3987845⟩,
  ⟨3716925,3987801⟩,
  ⟨3716877,3987757⟩,
  ⟨3716829,3987713⟩,
  ⟨3716781,3987669⟩,
  ⟨3716733,3987625⟩,
  ⟨3716685,3987580⟩,
  ⟨3716637,3987536⟩,
  ⟨3716589,3987492⟩,
  ⟨3716541,3987448⟩,
  ⟨3716493,3987404⟩,
  ⟨3716445,3987360⟩
]

theorem screenB570600Block10720_10752 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10720 screenB570600Boundary10752 screenB570600Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10720 screenB570600Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10752_10784 : List CellEndpoint := [
  ⟨3716397,3987315⟩,
  ⟨3716349,3987271⟩,
  ⟨3716301,3987227⟩,
  ⟨3716253,3987183⟩,
  ⟨3716205,3987139⟩,
  ⟨3716158,3987095⟩,
  ⟨3716110,3987051⟩,
  ⟨3716062,3987007⟩,
  ⟨3716014,3986962⟩,
  ⟨3715966,3986918⟩,
  ⟨3715918,3986874⟩,
  ⟨3715870,3986830⟩,
  ⟨3715822,3986786⟩,
  ⟨3715774,3986742⟩,
  ⟨3715727,3986698⟩,
  ⟨3715679,3986654⟩,
  ⟨3715631,3986610⟩,
  ⟨3715583,3986565⟩,
  ⟨3715535,3986521⟩,
  ⟨3715487,3986477⟩,
  ⟨3715439,3986433⟩,
  ⟨3715392,3986389⟩,
  ⟨3715344,3986345⟩,
  ⟨3715296,3986301⟩,
  ⟨3715248,3986257⟩,
  ⟨3715200,3986213⟩,
  ⟨3715152,3986169⟩,
  ⟨3715105,3986125⟩,
  ⟨3715057,3986081⟩,
  ⟨3715009,3986037⟩,
  ⟨3714961,3985993⟩,
  ⟨3714913,3985949⟩
]

theorem screenB570600Block10752_10784 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10752 screenB570600Boundary10784 screenB570600Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10752 screenB570600Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10784_10816 : List CellEndpoint := [
  ⟨3714866,3985905⟩,
  ⟨3714818,3985861⟩,
  ⟨3714770,3985817⟩,
  ⟨3714722,3985773⟩,
  ⟨3714674,3985729⟩,
  ⟨3714627,3985685⟩,
  ⟨3714579,3985641⟩,
  ⟨3714531,3985597⟩,
  ⟨3714483,3985553⟩,
  ⟨3714435,3985509⟩,
  ⟨3714388,3985465⟩,
  ⟨3714340,3985421⟩,
  ⟨3714292,3985377⟩,
  ⟨3714244,3985333⟩,
  ⟨3714197,3985289⟩,
  ⟨3714149,3985245⟩,
  ⟨3714101,3985201⟩,
  ⟨3714053,3985157⟩,
  ⟨3714006,3985113⟩,
  ⟨3713958,3985069⟩,
  ⟨3713910,3985025⟩,
  ⟨3713862,3984981⟩,
  ⟨3713815,3984937⟩,
  ⟨3713767,3984893⟩,
  ⟨3713719,3984849⟩,
  ⟨3713672,3984805⟩,
  ⟨3713624,3984761⟩,
  ⟨3713576,3984717⟩,
  ⟨3713528,3984673⟩,
  ⟨3713481,3984629⟩,
  ⟨3713433,3984585⟩,
  ⟨3713385,3984541⟩
]

theorem screenB570600Block10784_10816 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10784 screenB570600Boundary10816 screenB570600Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10784 screenB570600Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10816_10848 : List CellEndpoint := [
  ⟨3713338,3984498⟩,
  ⟨3713290,3984454⟩,
  ⟨3713242,3984410⟩,
  ⟨3713195,3984366⟩,
  ⟨3713147,3984322⟩,
  ⟨3713099,3984278⟩,
  ⟨3713052,3984234⟩,
  ⟨3713004,3984190⟩,
  ⟨3712956,3984146⟩,
  ⟨3712909,3984102⟩,
  ⟨3712861,3984059⟩,
  ⟨3712813,3984015⟩,
  ⟨3712766,3983971⟩,
  ⟨3712718,3983927⟩,
  ⟨3712670,3983883⟩,
  ⟨3712623,3983839⟩,
  ⟨3712575,3983795⟩,
  ⟨3712527,3983752⟩,
  ⟨3712480,3983708⟩,
  ⟨3712432,3983664⟩,
  ⟨3712385,3983620⟩,
  ⟨3712337,3983576⟩,
  ⟨3712289,3983532⟩,
  ⟨3712242,3983489⟩,
  ⟨3712194,3983445⟩,
  ⟨3712147,3983401⟩,
  ⟨3712099,3983357⟩,
  ⟨3712051,3983313⟩,
  ⟨3712004,3983269⟩,
  ⟨3711956,3983226⟩,
  ⟨3711909,3983182⟩,
  ⟨3711861,3983138⟩
]

theorem screenB570600Block10816_10848 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10816 screenB570600Boundary10848 screenB570600Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10816 screenB570600Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10848_10880 : List CellEndpoint := [
  ⟨3711814,3983094⟩,
  ⟨3711766,3983050⟩,
  ⟨3711718,3983007⟩,
  ⟨3711671,3982963⟩,
  ⟨3711623,3982919⟩,
  ⟨3711576,3982875⟩,
  ⟨3711528,3982831⟩,
  ⟨3711481,3982788⟩,
  ⟨3711433,3982744⟩,
  ⟨3711386,3982700⟩,
  ⟨3711338,3982656⟩,
  ⟨3711291,3982613⟩,
  ⟨3711243,3982569⟩,
  ⟨3711195,3982525⟩,
  ⟨3711148,3982481⟩,
  ⟨3711100,3982438⟩,
  ⟨3711053,3982394⟩,
  ⟨3711005,3982350⟩,
  ⟨3710958,3982306⟩,
  ⟨3710910,3982263⟩,
  ⟨3710863,3982219⟩,
  ⟨3710815,3982175⟩,
  ⟨3710768,3982132⟩,
  ⟨3710720,3982088⟩,
  ⟨3710673,3982044⟩,
  ⟨3710625,3982000⟩,
  ⟨3710578,3981957⟩,
  ⟨3710530,3981913⟩,
  ⟨3710483,3981869⟩,
  ⟨3710435,3981826⟩,
  ⟨3710388,3981782⟩,
  ⟨3710340,3981738⟩
]

theorem screenB570600Block10848_10880 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10848 screenB570600Boundary10880 screenB570600Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10848 screenB570600Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10880_10912 : List CellEndpoint := [
  ⟨3710293,3981695⟩,
  ⟨3710245,3981651⟩,
  ⟨3710198,3981607⟩,
  ⟨3710151,3981563⟩,
  ⟨3710103,3981520⟩,
  ⟨3710056,3981476⟩,
  ⟨3710008,3981432⟩,
  ⟨3709961,3981389⟩,
  ⟨3709913,3981345⟩,
  ⟨3709866,3981302⟩,
  ⟨3709818,3981258⟩,
  ⟨3709771,3981214⟩,
  ⟨3709724,3981171⟩,
  ⟨3709676,3981127⟩,
  ⟨3709629,3981083⟩,
  ⟨3709581,3981040⟩,
  ⟨3709534,3980996⟩,
  ⟨3709486,3980952⟩,
  ⟨3709439,3980909⟩,
  ⟨3709392,3980865⟩,
  ⟨3709344,3980822⟩,
  ⟨3709297,3980778⟩,
  ⟨3709250,3980734⟩,
  ⟨3709202,3980691⟩,
  ⟨3709155,3980647⟩,
  ⟨3709107,3980604⟩,
  ⟨3709060,3980560⟩,
  ⟨3709013,3980516⟩,
  ⟨3708965,3980473⟩,
  ⟨3708918,3980429⟩,
  ⟨3708871,3980386⟩,
  ⟨3708823,3980342⟩
]

theorem screenB570600Block10880_10912 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10880 screenB570600Boundary10912 screenB570600Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10880 screenB570600Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10912_10944 : List CellEndpoint := [
  ⟨3708776,3980298⟩,
  ⟨3708728,3980255⟩,
  ⟨3708681,3980211⟩,
  ⟨3708634,3980168⟩,
  ⟨3708586,3980124⟩,
  ⟨3708539,3980081⟩,
  ⟨3708492,3980037⟩,
  ⟨3708444,3979994⟩,
  ⟨3708397,3979950⟩,
  ⟨3708350,3979907⟩,
  ⟨3708302,3979863⟩,
  ⟨3708255,3979819⟩,
  ⟨3708208,3979776⟩,
  ⟨3708161,3979732⟩,
  ⟨3708113,3979689⟩,
  ⟨3708066,3979645⟩,
  ⟨3708019,3979602⟩,
  ⟨3707971,3979558⟩,
  ⟨3707924,3979515⟩,
  ⟨3707877,3979471⟩,
  ⟨3707829,3979428⟩,
  ⟨3707782,3979384⟩,
  ⟨3707735,3979341⟩,
  ⟨3707688,3979297⟩,
  ⟨3707640,3979254⟩,
  ⟨3707593,3979210⟩,
  ⟨3707546,3979167⟩,
  ⟨3707499,3979123⟩,
  ⟨3707451,3979080⟩,
  ⟨3707404,3979037⟩,
  ⟨3707357,3978993⟩,
  ⟨3707310,3978950⟩
]

theorem screenB570600Block10912_10944 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10912 screenB570600Boundary10944 screenB570600Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10912 screenB570600Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10944_10976 : List CellEndpoint := [
  ⟨3707262,3978906⟩,
  ⟨3707215,3978863⟩,
  ⟨3707168,3978819⟩,
  ⟨3707121,3978776⟩,
  ⟨3707074,3978732⟩,
  ⟨3707026,3978689⟩,
  ⟨3706979,3978645⟩,
  ⟨3706932,3978602⟩,
  ⟨3706885,3978559⟩,
  ⟨3706837,3978515⟩,
  ⟨3706790,3978472⟩,
  ⟨3706743,3978428⟩,
  ⟨3706696,3978385⟩,
  ⟨3706649,3978342⟩,
  ⟨3706601,3978298⟩,
  ⟨3706554,3978255⟩,
  ⟨3706507,3978211⟩,
  ⟨3706460,3978168⟩,
  ⟨3706413,3978125⟩,
  ⟨3706366,3978081⟩,
  ⟨3706318,3978038⟩,
  ⟨3706271,3977994⟩,
  ⟨3706224,3977951⟩,
  ⟨3706177,3977908⟩,
  ⟨3706130,3977864⟩,
  ⟨3706083,3977821⟩,
  ⟨3706036,3977777⟩,
  ⟨3705988,3977734⟩,
  ⟨3705941,3977691⟩,
  ⟨3705894,3977647⟩,
  ⟨3705847,3977604⟩,
  ⟨3705800,3977561⟩
]

theorem screenB570600Block10944_10976 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10944 screenB570600Boundary10976 screenB570600Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10944 screenB570600Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10976_11008 : List CellEndpoint := [
  ⟨3705753,3977517⟩,
  ⟨3705706,3977474⟩,
  ⟨3705658,3977431⟩,
  ⟨3705611,3977387⟩,
  ⟨3705564,3977344⟩,
  ⟨3705517,3977301⟩,
  ⟨3705470,3977257⟩,
  ⟨3705423,3977214⟩,
  ⟨3705376,3977171⟩,
  ⟨3705329,3977127⟩,
  ⟨3705282,3977084⟩,
  ⟨3705235,3977041⟩,
  ⟨3705187,3976998⟩,
  ⟨3705140,3976954⟩,
  ⟨3705093,3976911⟩,
  ⟨3705046,3976868⟩,
  ⟨3704999,3976824⟩,
  ⟨3704952,3976781⟩,
  ⟨3704905,3976738⟩,
  ⟨3704858,3976695⟩,
  ⟨3704811,3976651⟩,
  ⟨3704764,3976608⟩,
  ⟨3704717,3976565⟩,
  ⟨3704670,3976521⟩,
  ⟨3704623,3976478⟩,
  ⟨3704576,3976435⟩,
  ⟨3704529,3976392⟩,
  ⟨3704482,3976348⟩,
  ⟨3704435,3976305⟩,
  ⟨3704388,3976262⟩,
  ⟨3704340,3976219⟩,
  ⟨3704293,3976175⟩
]

theorem screenB570600Block10976_11008 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10976 screenB570600Boundary11008 screenB570600Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 10976 screenB570600Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11008_11040 : List CellEndpoint := [
  ⟨3704246,3976132⟩,
  ⟨3704199,3976089⟩,
  ⟨3704152,3976046⟩,
  ⟨3704105,3976003⟩,
  ⟨3704058,3975959⟩,
  ⟨3704011,3975916⟩,
  ⟨3703964,3975873⟩,
  ⟨3703917,3975830⟩,
  ⟨3703870,3975787⟩,
  ⟨3703823,3975743⟩,
  ⟨3703776,3975700⟩,
  ⟨3703729,3975657⟩,
  ⟨3703682,3975614⟩,
  ⟨3703635,3975571⟩,
  ⟨3703588,3975527⟩,
  ⟨3703541,3975484⟩,
  ⟨3703495,3975441⟩,
  ⟨3703448,3975398⟩,
  ⟨3703401,3975355⟩,
  ⟨3703354,3975312⟩,
  ⟨3703307,3975268⟩,
  ⟨3703260,3975225⟩,
  ⟨3703213,3975182⟩,
  ⟨3703166,3975139⟩,
  ⟨3703119,3975096⟩,
  ⟨3703072,3975053⟩,
  ⟨3703025,3975009⟩,
  ⟨3702978,3974966⟩,
  ⟨3702931,3974923⟩,
  ⟨3702884,3974880⟩,
  ⟨3702837,3974837⟩,
  ⟨3702790,3974794⟩
]

theorem screenB570600Block11008_11040 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11008 screenB570600Boundary11040 screenB570600Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11008 screenB570600Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11040_11072 : List CellEndpoint := [
  ⟨3702743,3974751⟩,
  ⟨3702697,3974708⟩,
  ⟨3702650,3974664⟩,
  ⟨3702603,3974621⟩,
  ⟨3702556,3974578⟩,
  ⟨3702509,3974535⟩,
  ⟨3702462,3974492⟩,
  ⟨3702415,3974449⟩,
  ⟨3702368,3974406⟩,
  ⟨3702321,3974363⟩,
  ⟨3702275,3974320⟩,
  ⟨3702228,3974277⟩,
  ⟨3702181,3974234⟩,
  ⟨3702134,3974190⟩,
  ⟨3702087,3974147⟩,
  ⟨3702040,3974104⟩,
  ⟨3701993,3974061⟩,
  ⟨3701947,3974018⟩,
  ⟨3701900,3973975⟩,
  ⟨3701853,3973932⟩,
  ⟨3701806,3973889⟩,
  ⟨3701759,3973846⟩,
  ⟨3701712,3973803⟩,
  ⟨3701666,3973760⟩,
  ⟨3701619,3973717⟩,
  ⟨3701572,3973674⟩,
  ⟨3701525,3973631⟩,
  ⟨3701478,3973588⟩,
  ⟨3701431,3973545⟩,
  ⟨3701385,3973502⟩,
  ⟨3701338,3973459⟩,
  ⟨3701291,3973416⟩
]

theorem screenB570600Block11040_11072 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11040 screenB570600Boundary11072 screenB570600Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11040 screenB570600Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11072_11104 : List CellEndpoint := [
  ⟨3701244,3973373⟩,
  ⟨3701197,3973330⟩,
  ⟨3701151,3973287⟩,
  ⟨3701104,3973244⟩,
  ⟨3701057,3973201⟩,
  ⟨3701010,3973158⟩,
  ⟨3700963,3973115⟩,
  ⟨3700917,3973072⟩,
  ⟨3700870,3973029⟩,
  ⟨3700823,3972986⟩,
  ⟨3700776,3972943⟩,
  ⟨3700730,3972900⟩,
  ⟨3700683,3972857⟩,
  ⟨3700636,3972814⟩,
  ⟨3700589,3972771⟩,
  ⟨3700543,3972728⟩,
  ⟨3700496,3972685⟩,
  ⟨3700449,3972642⟩,
  ⟨3700402,3972599⟩,
  ⟨3700356,3972556⟩,
  ⟨3700309,3972513⟩,
  ⟨3700262,3972470⟩,
  ⟨3700216,3972427⟩,
  ⟨3700169,3972385⟩,
  ⟨3700122,3972342⟩,
  ⟨3700075,3972299⟩,
  ⟨3700029,3972256⟩,
  ⟨3699982,3972213⟩,
  ⟨3699935,3972170⟩,
  ⟨3699889,3972127⟩,
  ⟨3699842,3972084⟩,
  ⟨3699795,3972041⟩
]

theorem screenB570600Block11072_11104 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11072 screenB570600Boundary11104 screenB570600Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11072 screenB570600Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11104_11136 : List CellEndpoint := [
  ⟨3699749,3971998⟩,
  ⟨3699702,3971955⟩,
  ⟨3699655,3971913⟩,
  ⟨3699608,3971870⟩,
  ⟨3699562,3971827⟩,
  ⟨3699515,3971784⟩,
  ⟨3699469,3971741⟩,
  ⟨3699422,3971698⟩,
  ⟨3699375,3971655⟩,
  ⟨3699329,3971612⟩,
  ⟨3699282,3971570⟩,
  ⟨3699235,3971527⟩,
  ⟨3699189,3971484⟩,
  ⟨3699142,3971441⟩,
  ⟨3699095,3971398⟩,
  ⟨3699049,3971355⟩,
  ⟨3699002,3971312⟩,
  ⟨3698955,3971270⟩,
  ⟨3698909,3971227⟩,
  ⟨3698862,3971184⟩,
  ⟨3698816,3971141⟩,
  ⟨3698769,3971098⟩,
  ⟨3698722,3971055⟩,
  ⟨3698676,3971013⟩,
  ⟨3698629,3970970⟩,
  ⟨3698582,3970927⟩,
  ⟨3698536,3970884⟩,
  ⟨3698489,3970841⟩,
  ⟨3698443,3970799⟩,
  ⟨3698396,3970756⟩,
  ⟨3698350,3970713⟩,
  ⟨3698303,3970670⟩
]

theorem screenB570600Block11104_11136 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11104 screenB570600Boundary11136 screenB570600Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11104 screenB570600Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11136_11168 : List CellEndpoint := [
  ⟨3698256,3970627⟩,
  ⟨3698210,3970585⟩,
  ⟨3698163,3970542⟩,
  ⟨3698117,3970499⟩,
  ⟨3698070,3970456⟩,
  ⟨3698023,3970414⟩,
  ⟨3697977,3970371⟩,
  ⟨3697930,3970328⟩,
  ⟨3697884,3970285⟩,
  ⟨3697837,3970242⟩,
  ⟨3697791,3970200⟩,
  ⟨3697744,3970157⟩,
  ⟨3697698,3970114⟩,
  ⟨3697651,3970071⟩,
  ⟨3697604,3970029⟩,
  ⟨3697558,3969986⟩,
  ⟨3697511,3969943⟩,
  ⟨3697465,3969901⟩,
  ⟨3697418,3969858⟩,
  ⟨3697372,3969815⟩,
  ⟨3697325,3969772⟩,
  ⟨3697279,3969730⟩,
  ⟨3697232,3969687⟩,
  ⟨3697186,3969644⟩,
  ⟨3697139,3969602⟩,
  ⟨3697093,3969559⟩,
  ⟨3697046,3969516⟩,
  ⟨3697000,3969473⟩,
  ⟨3696953,3969431⟩,
  ⟨3696907,3969388⟩,
  ⟨3696860,3969345⟩,
  ⟨3696814,3969303⟩
]

theorem screenB570600Block11136_11168 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11136 screenB570600Boundary11168 screenB570600Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11136 screenB570600Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11168_11200 : List CellEndpoint := [
  ⟨3696767,3969260⟩,
  ⟨3696721,3969217⟩,
  ⟨3696674,3969175⟩,
  ⟨3696628,3969132⟩,
  ⟨3696581,3969089⟩,
  ⟨3696535,3969047⟩,
  ⟨3696488,3969004⟩,
  ⟨3696442,3968961⟩,
  ⟨3696396,3968919⟩,
  ⟨3696349,3968876⟩,
  ⟨3696303,3968833⟩,
  ⟨3696256,3968791⟩,
  ⟨3696210,3968748⟩,
  ⟨3696163,3968706⟩,
  ⟨3696117,3968663⟩,
  ⟨3696071,3968620⟩,
  ⟨3696024,3968578⟩,
  ⟨3695978,3968535⟩,
  ⟨3695931,3968492⟩,
  ⟨3695885,3968450⟩,
  ⟨3695838,3968407⟩,
  ⟨3695792,3968365⟩,
  ⟨3695746,3968322⟩,
  ⟨3695699,3968279⟩,
  ⟨3695653,3968237⟩,
  ⟨3695606,3968194⟩,
  ⟨3695560,3968152⟩,
  ⟨3695514,3968109⟩,
  ⟨3695467,3968066⟩,
  ⟨3695421,3968024⟩,
  ⟨3695375,3967981⟩,
  ⟨3695328,3967939⟩
]

theorem screenB570600Block11168_11200 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11168 screenB570600Boundary11200 screenB570600Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11168 screenB570600Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11200_11232 : List CellEndpoint := [
  ⟨3695282,3967896⟩,
  ⟨3695235,3967854⟩,
  ⟨3695189,3967811⟩,
  ⟨3695143,3967768⟩,
  ⟨3695096,3967726⟩,
  ⟨3695050,3967683⟩,
  ⟨3695004,3967641⟩,
  ⟨3694957,3967598⟩,
  ⟨3694911,3967556⟩,
  ⟨3694865,3967513⟩,
  ⟨3694818,3967471⟩,
  ⟨3694772,3967428⟩,
  ⟨3694726,3967386⟩,
  ⟨3694679,3967343⟩,
  ⟨3694633,3967301⟩,
  ⟨3694587,3967258⟩,
  ⟨3694540,3967215⟩,
  ⟨3694494,3967173⟩,
  ⟨3694448,3967130⟩,
  ⟨3694401,3967088⟩,
  ⟨3694355,3967045⟩,
  ⟨3694309,3967003⟩,
  ⟨3694263,3966960⟩,
  ⟨3694216,3966918⟩,
  ⟨3694170,3966875⟩,
  ⟨3694124,3966833⟩,
  ⟨3694077,3966791⟩,
  ⟨3694031,3966748⟩,
  ⟨3693985,3966706⟩,
  ⟨3693939,3966663⟩,
  ⟨3693892,3966621⟩,
  ⟨3693846,3966578⟩
]

theorem screenB570600Block11200_11232 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11200 screenB570600Boundary11232 screenB570600Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11200 screenB570600Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11232_11264 : List CellEndpoint := [
  ⟨3693800,3966536⟩,
  ⟨3693754,3966493⟩,
  ⟨3693707,3966451⟩,
  ⟨3693661,3966408⟩,
  ⟨3693615,3966366⟩,
  ⟨3693569,3966323⟩,
  ⟨3693522,3966281⟩,
  ⟨3693476,3966239⟩,
  ⟨3693430,3966196⟩,
  ⟨3693384,3966154⟩,
  ⟨3693337,3966111⟩,
  ⟨3693291,3966069⟩,
  ⟨3693245,3966026⟩,
  ⟨3693199,3965984⟩,
  ⟨3693153,3965942⟩,
  ⟨3693106,3965899⟩,
  ⟨3693060,3965857⟩,
  ⟨3693014,3965814⟩,
  ⟨3692968,3965772⟩,
  ⟨3692922,3965730⟩,
  ⟨3692875,3965687⟩,
  ⟨3692829,3965645⟩,
  ⟨3692783,3965602⟩,
  ⟨3692737,3965560⟩,
  ⟨3692691,3965518⟩,
  ⟨3692644,3965475⟩,
  ⟨3692598,3965433⟩,
  ⟨3692552,3965391⟩,
  ⟨3692506,3965348⟩,
  ⟨3692460,3965306⟩,
  ⟨3692414,3965263⟩,
  ⟨3692367,3965221⟩
]

theorem screenB570600Block11232_11264 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11232 screenB570600Boundary11264 screenB570600Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11232 screenB570600Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows10240_10304 : List CellEndpoint := screenB570600Rows10240_10272++screenB570600Rows10272_10304
theorem screenB570600Block10240_10304 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10240 screenB570600Boundary10304 screenB570600Rows10240_10304 :=
  screenB570600Block10240_10272.append screenB570600Block10272_10304

def screenB570600Rows10304_10368 : List CellEndpoint := screenB570600Rows10304_10336++screenB570600Rows10336_10368
theorem screenB570600Block10304_10368 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10304 screenB570600Boundary10368 screenB570600Rows10304_10368 :=
  screenB570600Block10304_10336.append screenB570600Block10336_10368

def screenB570600Rows10240_10368 : List CellEndpoint := screenB570600Rows10240_10304++screenB570600Rows10304_10368
theorem screenB570600Block10240_10368 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10240 screenB570600Boundary10368 screenB570600Rows10240_10368 :=
  screenB570600Block10240_10304.append screenB570600Block10304_10368

def screenB570600Rows10368_10432 : List CellEndpoint := screenB570600Rows10368_10400++screenB570600Rows10400_10432
theorem screenB570600Block10368_10432 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10368 screenB570600Boundary10432 screenB570600Rows10368_10432 :=
  screenB570600Block10368_10400.append screenB570600Block10400_10432

def screenB570600Rows10432_10496 : List CellEndpoint := screenB570600Rows10432_10464++screenB570600Rows10464_10496
theorem screenB570600Block10432_10496 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10432 screenB570600Boundary10496 screenB570600Rows10432_10496 :=
  screenB570600Block10432_10464.append screenB570600Block10464_10496

def screenB570600Rows10368_10496 : List CellEndpoint := screenB570600Rows10368_10432++screenB570600Rows10432_10496
theorem screenB570600Block10368_10496 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10368 screenB570600Boundary10496 screenB570600Rows10368_10496 :=
  screenB570600Block10368_10432.append screenB570600Block10432_10496

def screenB570600Rows10240_10496 : List CellEndpoint := screenB570600Rows10240_10368++screenB570600Rows10368_10496
theorem screenB570600Block10240_10496 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10240 screenB570600Boundary10496 screenB570600Rows10240_10496 :=
  screenB570600Block10240_10368.append screenB570600Block10368_10496

def screenB570600Rows10496_10560 : List CellEndpoint := screenB570600Rows10496_10528++screenB570600Rows10528_10560
theorem screenB570600Block10496_10560 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10496 screenB570600Boundary10560 screenB570600Rows10496_10560 :=
  screenB570600Block10496_10528.append screenB570600Block10528_10560

def screenB570600Rows10560_10624 : List CellEndpoint := screenB570600Rows10560_10592++screenB570600Rows10592_10624
theorem screenB570600Block10560_10624 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10560 screenB570600Boundary10624 screenB570600Rows10560_10624 :=
  screenB570600Block10560_10592.append screenB570600Block10592_10624

def screenB570600Rows10496_10624 : List CellEndpoint := screenB570600Rows10496_10560++screenB570600Rows10560_10624
theorem screenB570600Block10496_10624 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10496 screenB570600Boundary10624 screenB570600Rows10496_10624 :=
  screenB570600Block10496_10560.append screenB570600Block10560_10624

def screenB570600Rows10624_10688 : List CellEndpoint := screenB570600Rows10624_10656++screenB570600Rows10656_10688
theorem screenB570600Block10624_10688 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10624 screenB570600Boundary10688 screenB570600Rows10624_10688 :=
  screenB570600Block10624_10656.append screenB570600Block10656_10688

def screenB570600Rows10688_10752 : List CellEndpoint := screenB570600Rows10688_10720++screenB570600Rows10720_10752
theorem screenB570600Block10688_10752 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10688 screenB570600Boundary10752 screenB570600Rows10688_10752 :=
  screenB570600Block10688_10720.append screenB570600Block10720_10752

def screenB570600Rows10624_10752 : List CellEndpoint := screenB570600Rows10624_10688++screenB570600Rows10688_10752
theorem screenB570600Block10624_10752 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10624 screenB570600Boundary10752 screenB570600Rows10624_10752 :=
  screenB570600Block10624_10688.append screenB570600Block10688_10752

def screenB570600Rows10496_10752 : List CellEndpoint := screenB570600Rows10496_10624++screenB570600Rows10624_10752
theorem screenB570600Block10496_10752 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10496 screenB570600Boundary10752 screenB570600Rows10496_10752 :=
  screenB570600Block10496_10624.append screenB570600Block10624_10752

def screenB570600Rows10240_10752 : List CellEndpoint := screenB570600Rows10240_10496++screenB570600Rows10496_10752
theorem screenB570600Block10240_10752 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10240 screenB570600Boundary10752 screenB570600Rows10240_10752 :=
  screenB570600Block10240_10496.append screenB570600Block10496_10752

def screenB570600Rows10752_10816 : List CellEndpoint := screenB570600Rows10752_10784++screenB570600Rows10784_10816
theorem screenB570600Block10752_10816 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10752 screenB570600Boundary10816 screenB570600Rows10752_10816 :=
  screenB570600Block10752_10784.append screenB570600Block10784_10816

def screenB570600Rows10816_10880 : List CellEndpoint := screenB570600Rows10816_10848++screenB570600Rows10848_10880
theorem screenB570600Block10816_10880 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10816 screenB570600Boundary10880 screenB570600Rows10816_10880 :=
  screenB570600Block10816_10848.append screenB570600Block10848_10880

def screenB570600Rows10752_10880 : List CellEndpoint := screenB570600Rows10752_10816++screenB570600Rows10816_10880
theorem screenB570600Block10752_10880 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10752 screenB570600Boundary10880 screenB570600Rows10752_10880 :=
  screenB570600Block10752_10816.append screenB570600Block10816_10880

def screenB570600Rows10880_10944 : List CellEndpoint := screenB570600Rows10880_10912++screenB570600Rows10912_10944
theorem screenB570600Block10880_10944 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10880 screenB570600Boundary10944 screenB570600Rows10880_10944 :=
  screenB570600Block10880_10912.append screenB570600Block10912_10944

def screenB570600Rows10944_11008 : List CellEndpoint := screenB570600Rows10944_10976++screenB570600Rows10976_11008
theorem screenB570600Block10944_11008 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10944 screenB570600Boundary11008 screenB570600Rows10944_11008 :=
  screenB570600Block10944_10976.append screenB570600Block10976_11008

def screenB570600Rows10880_11008 : List CellEndpoint := screenB570600Rows10880_10944++screenB570600Rows10944_11008
theorem screenB570600Block10880_11008 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10880 screenB570600Boundary11008 screenB570600Rows10880_11008 :=
  screenB570600Block10880_10944.append screenB570600Block10944_11008

def screenB570600Rows10752_11008 : List CellEndpoint := screenB570600Rows10752_10880++screenB570600Rows10880_11008
theorem screenB570600Block10752_11008 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10752 screenB570600Boundary11008 screenB570600Rows10752_11008 :=
  screenB570600Block10752_10880.append screenB570600Block10880_11008

def screenB570600Rows11008_11072 : List CellEndpoint := screenB570600Rows11008_11040++screenB570600Rows11040_11072
theorem screenB570600Block11008_11072 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11008 screenB570600Boundary11072 screenB570600Rows11008_11072 :=
  screenB570600Block11008_11040.append screenB570600Block11040_11072

def screenB570600Rows11072_11136 : List CellEndpoint := screenB570600Rows11072_11104++screenB570600Rows11104_11136
theorem screenB570600Block11072_11136 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11072 screenB570600Boundary11136 screenB570600Rows11072_11136 :=
  screenB570600Block11072_11104.append screenB570600Block11104_11136

def screenB570600Rows11008_11136 : List CellEndpoint := screenB570600Rows11008_11072++screenB570600Rows11072_11136
theorem screenB570600Block11008_11136 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11008 screenB570600Boundary11136 screenB570600Rows11008_11136 :=
  screenB570600Block11008_11072.append screenB570600Block11072_11136

def screenB570600Rows11136_11200 : List CellEndpoint := screenB570600Rows11136_11168++screenB570600Rows11168_11200
theorem screenB570600Block11136_11200 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11136 screenB570600Boundary11200 screenB570600Rows11136_11200 :=
  screenB570600Block11136_11168.append screenB570600Block11168_11200

def screenB570600Rows11200_11264 : List CellEndpoint := screenB570600Rows11200_11232++screenB570600Rows11232_11264
theorem screenB570600Block11200_11264 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11200 screenB570600Boundary11264 screenB570600Rows11200_11264 :=
  screenB570600Block11200_11232.append screenB570600Block11232_11264

def screenB570600Rows11136_11264 : List CellEndpoint := screenB570600Rows11136_11200++screenB570600Rows11200_11264
theorem screenB570600Block11136_11264 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11136 screenB570600Boundary11264 screenB570600Rows11136_11264 :=
  screenB570600Block11136_11200.append screenB570600Block11200_11264

def screenB570600Rows11008_11264 : List CellEndpoint := screenB570600Rows11008_11136++screenB570600Rows11136_11264
theorem screenB570600Block11008_11264 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11008 screenB570600Boundary11264 screenB570600Rows11008_11264 :=
  screenB570600Block11008_11136.append screenB570600Block11136_11264

def screenB570600Rows10752_11264 : List CellEndpoint := screenB570600Rows10752_11008++screenB570600Rows11008_11264
theorem screenB570600Block10752_11264 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10752 screenB570600Boundary11264 screenB570600Rows10752_11264 :=
  screenB570600Block10752_11008.append screenB570600Block11008_11264

def screenB570600Rows10240_11264 : List CellEndpoint := screenB570600Rows10240_10752++screenB570600Rows10752_11264
theorem screenB570600Block10240_11264 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10240 screenB570600Boundary11264 screenB570600Rows10240_11264 :=
  screenB570600Block10240_10752.append screenB570600Block10752_11264

end V8.RealModel.ScreenGrid
