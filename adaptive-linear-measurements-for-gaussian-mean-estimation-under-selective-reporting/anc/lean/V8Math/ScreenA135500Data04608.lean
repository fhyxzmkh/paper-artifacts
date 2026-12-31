import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows04608_04640 : List CellEndpoint := [
  ⟨3761816,4028241⟩,
  ⟨3761707,4028139⟩,
  ⟨3761599,4028037⟩,
  ⟨3761490,4027935⟩,
  ⟨3761382,4027833⟩,
  ⟨3761273,4027731⟩,
  ⟨3761165,4027629⟩,
  ⟨3761056,4027527⟩,
  ⟨3760948,4027425⟩,
  ⟨3760840,4027323⟩,
  ⟨3760731,4027221⟩,
  ⟨3760623,4027120⟩,
  ⟨3760514,4027018⟩,
  ⟨3760406,4026916⟩,
  ⟨3760298,4026814⟩,
  ⟨3760190,4026712⟩,
  ⟨3760081,4026611⟩,
  ⟨3759973,4026509⟩,
  ⟨3759865,4026407⟩,
  ⟨3759757,4026305⟩,
  ⟨3759649,4026204⟩,
  ⟨3759541,4026102⟩,
  ⟨3759432,4026001⟩,
  ⟨3759324,4025899⟩,
  ⟨3759216,4025797⟩,
  ⟨3759108,4025696⟩,
  ⟨3759000,4025594⟩,
  ⟨3758892,4025493⟩,
  ⟨3758784,4025391⟩,
  ⟨3758676,4025290⟩,
  ⟨3758568,4025188⟩,
  ⟨3758460,4025087⟩
]

theorem screenA135500Block04608_04640 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04608 screenA135500Boundary04640 screenA135500Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4608 screenA135500Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04640_04672 : List CellEndpoint := [
  ⟨3758352,4024985⟩,
  ⟨3758244,4024884⟩,
  ⟨3758137,4024782⟩,
  ⟨3758029,4024681⟩,
  ⟨3757921,4024580⟩,
  ⟨3757813,4024478⟩,
  ⟨3757705,4024377⟩,
  ⟨3757598,4024276⟩,
  ⟨3757490,4024174⟩,
  ⟨3757382,4024073⟩,
  ⟨3757274,4023972⟩,
  ⟨3757167,4023871⟩,
  ⟨3757059,4023769⟩,
  ⟨3756951,4023668⟩,
  ⟨3756844,4023567⟩,
  ⟨3756736,4023466⟩,
  ⟨3756629,4023365⟩,
  ⟨3756521,4023264⟩,
  ⟨3756413,4023163⟩,
  ⟨3756306,4023061⟩,
  ⟨3756198,4022960⟩,
  ⟨3756091,4022859⟩,
  ⟨3755983,4022758⟩,
  ⟨3755876,4022657⟩,
  ⟨3755769,4022556⟩,
  ⟨3755661,4022455⟩,
  ⟨3755554,4022355⟩,
  ⟨3755446,4022254⟩,
  ⟨3755339,4022153⟩,
  ⟨3755232,4022052⟩,
  ⟨3755124,4021951⟩,
  ⟨3755017,4021850⟩
]

theorem screenA135500Block04640_04672 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04640 screenA135500Boundary04672 screenA135500Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4640 screenA135500Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04672_04704 : List CellEndpoint := [
  ⟨3754910,4021749⟩,
  ⟨3754803,4021648⟩,
  ⟨3754695,4021548⟩,
  ⟨3754588,4021447⟩,
  ⟨3754481,4021346⟩,
  ⟨3754374,4021245⟩,
  ⟨3754267,4021145⟩,
  ⟨3754160,4021044⟩,
  ⟨3754053,4020943⟩,
  ⟨3753945,4020843⟩,
  ⟨3753838,4020742⟩,
  ⟨3753731,4020642⟩,
  ⟨3753624,4020541⟩,
  ⟨3753517,4020440⟩,
  ⟨3753410,4020340⟩,
  ⟨3753303,4020239⟩,
  ⟨3753196,4020139⟩,
  ⟨3753090,4020038⟩,
  ⟨3752983,4019938⟩,
  ⟨3752876,4019837⟩,
  ⟨3752769,4019737⟩,
  ⟨3752662,4019636⟩,
  ⟨3752555,4019536⟩,
  ⟨3752448,4019436⟩,
  ⟨3752342,4019335⟩,
  ⟨3752235,4019235⟩,
  ⟨3752128,4019135⟩,
  ⟨3752021,4019034⟩,
  ⟨3751915,4018934⟩,
  ⟨3751808,4018834⟩,
  ⟨3751701,4018734⟩,
  ⟨3751595,4018633⟩
]

theorem screenA135500Block04672_04704 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04672 screenA135500Boundary04704 screenA135500Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4672 screenA135500Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04704_04736 : List CellEndpoint := [
  ⟨3751488,4018533⟩,
  ⟨3751382,4018433⟩,
  ⟨3751275,4018333⟩,
  ⟨3751168,4018233⟩,
  ⟨3751062,4018133⟩,
  ⟨3750955,4018032⟩,
  ⟨3750849,4017932⟩,
  ⟨3750742,4017832⟩,
  ⟨3750636,4017732⟩,
  ⟨3750529,4017632⟩,
  ⟨3750423,4017532⟩,
  ⟨3750317,4017432⟩,
  ⟨3750210,4017332⟩,
  ⟨3750104,4017232⟩,
  ⟨3749998,4017132⟩,
  ⟨3749891,4017032⟩,
  ⟨3749785,4016932⟩,
  ⟨3749679,4016833⟩,
  ⟨3749572,4016733⟩,
  ⟨3749466,4016633⟩,
  ⟨3749360,4016533⟩,
  ⟨3749254,4016433⟩,
  ⟨3749147,4016333⟩,
  ⟨3749041,4016234⟩,
  ⟨3748935,4016134⟩,
  ⟨3748829,4016034⟩,
  ⟨3748723,4015934⟩,
  ⟨3748617,4015835⟩,
  ⟨3748511,4015735⟩,
  ⟨3748405,4015635⟩,
  ⟨3748299,4015536⟩,
  ⟨3748193,4015436⟩
]

theorem screenA135500Block04704_04736 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04704 screenA135500Boundary04736 screenA135500Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4704 screenA135500Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04736_04768 : List CellEndpoint := [
  ⟨3748087,4015337⟩,
  ⟨3747981,4015237⟩,
  ⟨3747875,4015137⟩,
  ⟨3747769,4015038⟩,
  ⟨3747663,4014938⟩,
  ⟨3747557,4014839⟩,
  ⟨3747451,4014739⟩,
  ⟨3747345,4014640⟩,
  ⟨3747239,4014540⟩,
  ⟨3747134,4014441⟩,
  ⟨3747028,4014342⟩,
  ⟨3746922,4014242⟩,
  ⟨3746816,4014143⟩,
  ⟨3746711,4014043⟩,
  ⟨3746605,4013944⟩,
  ⟨3746499,4013845⟩,
  ⟨3746393,4013745⟩,
  ⟨3746288,4013646⟩,
  ⟨3746182,4013547⟩,
  ⟨3746077,4013448⟩,
  ⟨3745971,4013348⟩,
  ⟨3745865,4013249⟩,
  ⟨3745760,4013150⟩,
  ⟨3745654,4013051⟩,
  ⟨3745549,4012952⟩,
  ⟨3745443,4012853⟩,
  ⟨3745338,4012753⟩,
  ⟨3745232,4012654⟩,
  ⟨3745127,4012555⟩,
  ⟨3745021,4012456⟩,
  ⟨3744916,4012357⟩,
  ⟨3744811,4012258⟩
]

theorem screenA135500Block04736_04768 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04736 screenA135500Boundary04768 screenA135500Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4736 screenA135500Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04768_04800 : List CellEndpoint := [
  ⟨3744705,4012159⟩,
  ⟨3744600,4012060⟩,
  ⟨3744495,4011961⟩,
  ⟨3744389,4011862⟩,
  ⟨3744284,4011763⟩,
  ⟨3744179,4011664⟩,
  ⟨3744074,4011565⟩,
  ⟨3743968,4011467⟩,
  ⟨3743863,4011368⟩,
  ⟨3743758,4011269⟩,
  ⟨3743653,4011170⟩,
  ⟨3743548,4011071⟩,
  ⟨3743442,4010972⟩,
  ⟨3743337,4010874⟩,
  ⟨3743232,4010775⟩,
  ⟨3743127,4010676⟩,
  ⟨3743022,4010578⟩,
  ⟨3742917,4010479⟩,
  ⟨3742812,4010380⟩,
  ⟨3742707,4010282⟩,
  ⟨3742602,4010183⟩,
  ⟨3742497,4010084⟩,
  ⟨3742392,4009986⟩,
  ⟨3742287,4009887⟩,
  ⟨3742182,4009789⟩,
  ⟨3742077,4009690⟩,
  ⟨3741973,4009591⟩,
  ⟨3741868,4009493⟩,
  ⟨3741763,4009394⟩,
  ⟨3741658,4009296⟩,
  ⟨3741553,4009198⟩,
  ⟨3741449,4009099⟩
]

theorem screenA135500Block04768_04800 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04768 screenA135500Boundary04800 screenA135500Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4768 screenA135500Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04800_04832 : List CellEndpoint := [
  ⟨3741344,4009001⟩,
  ⟨3741239,4008902⟩,
  ⟨3741134,4008804⟩,
  ⟨3741030,4008706⟩,
  ⟨3740925,4008607⟩,
  ⟨3740820,4008509⟩,
  ⟨3740716,4008411⟩,
  ⟨3740611,4008312⟩,
  ⟨3740507,4008214⟩,
  ⟨3740402,4008116⟩,
  ⟨3740297,4008018⟩,
  ⟨3740193,4007919⟩,
  ⟨3740088,4007821⟩,
  ⟨3739984,4007723⟩,
  ⟨3739879,4007625⟩,
  ⟨3739775,4007527⟩,
  ⟨3739670,4007429⟩,
  ⟨3739566,4007330⟩,
  ⟨3739462,4007232⟩,
  ⟨3739357,4007134⟩,
  ⟨3739253,4007036⟩,
  ⟨3739148,4006938⟩,
  ⟨3739044,4006840⟩,
  ⟨3738940,4006742⟩,
  ⟨3738836,4006644⟩,
  ⟨3738731,4006546⟩,
  ⟨3738627,4006448⟩,
  ⟨3738523,4006350⟩,
  ⟨3738419,4006253⟩,
  ⟨3738314,4006155⟩,
  ⟨3738210,4006057⟩,
  ⟨3738106,4005959⟩
]

theorem screenA135500Block04800_04832 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04800 screenA135500Boundary04832 screenA135500Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4800 screenA135500Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04832_04864 : List CellEndpoint := [
  ⟨3738002,4005861⟩,
  ⟨3737898,4005763⟩,
  ⟨3737794,4005665⟩,
  ⟨3737690,4005568⟩,
  ⟨3737585,4005470⟩,
  ⟨3737481,4005372⟩,
  ⟨3737377,4005274⟩,
  ⟨3737273,4005177⟩,
  ⟨3737169,4005079⟩,
  ⟨3737065,4004981⟩,
  ⟨3736961,4004884⟩,
  ⟨3736858,4004786⟩,
  ⟨3736754,4004689⟩,
  ⟨3736650,4004591⟩,
  ⟨3736546,4004493⟩,
  ⟨3736442,4004396⟩,
  ⟨3736338,4004298⟩,
  ⟨3736234,4004201⟩,
  ⟨3736130,4004103⟩,
  ⟨3736027,4004006⟩,
  ⟨3735923,4003908⟩,
  ⟨3735819,4003811⟩,
  ⟨3735715,4003713⟩,
  ⟨3735612,4003616⟩,
  ⟨3735508,4003519⟩,
  ⟨3735404,4003421⟩,
  ⟨3735301,4003324⟩,
  ⟨3735197,4003226⟩,
  ⟨3735093,4003129⟩,
  ⟨3734990,4003032⟩,
  ⟨3734886,4002935⟩,
  ⟨3734783,4002837⟩
]

theorem screenA135500Block04832_04864 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04832 screenA135500Boundary04864 screenA135500Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4832 screenA135500Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04864_04896 : List CellEndpoint := [
  ⟨3734679,4002740⟩,
  ⟨3734576,4002643⟩,
  ⟨3734472,4002546⟩,
  ⟨3734369,4002448⟩,
  ⟨3734265,4002351⟩,
  ⟨3734162,4002254⟩,
  ⟨3734058,4002157⟩,
  ⟨3733955,4002060⟩,
  ⟨3733852,4001963⟩,
  ⟨3733748,4001865⟩,
  ⟨3733645,4001768⟩,
  ⟨3733541,4001671⟩,
  ⟨3733438,4001574⟩,
  ⟨3733335,4001477⟩,
  ⟨3733232,4001380⟩,
  ⟨3733128,4001283⟩,
  ⟨3733025,4001186⟩,
  ⟨3732922,4001089⟩,
  ⟨3732819,4000992⟩,
  ⟨3732715,4000895⟩,
  ⟨3732612,4000799⟩,
  ⟨3732509,4000702⟩,
  ⟨3732406,4000605⟩,
  ⟨3732303,4000508⟩,
  ⟨3732200,4000411⟩,
  ⟨3732097,4000314⟩,
  ⟨3731994,4000218⟩,
  ⟨3731891,4000121⟩,
  ⟨3731788,4000024⟩,
  ⟨3731685,3999927⟩,
  ⟨3731582,3999831⟩,
  ⟨3731479,3999734⟩
]

theorem screenA135500Block04864_04896 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04864 screenA135500Boundary04896 screenA135500Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4864 screenA135500Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04896_04928 : List CellEndpoint := [
  ⟨3731376,3999637⟩,
  ⟨3731273,3999540⟩,
  ⟨3731170,3999444⟩,
  ⟨3731067,3999347⟩,
  ⟨3730964,3999251⟩,
  ⟨3730861,3999154⟩,
  ⟨3730758,3999057⟩,
  ⟨3730656,3998961⟩,
  ⟨3730553,3998864⟩,
  ⟨3730450,3998768⟩,
  ⟨3730347,3998671⟩,
  ⟨3730244,3998575⟩,
  ⟨3730142,3998478⟩,
  ⟨3730039,3998382⟩,
  ⟨3729936,3998285⟩,
  ⟨3729834,3998189⟩,
  ⟨3729731,3998093⟩,
  ⟨3729628,3997996⟩,
  ⟨3729526,3997900⟩,
  ⟨3729423,3997803⟩,
  ⟨3729321,3997707⟩,
  ⟨3729218,3997611⟩,
  ⟨3729115,3997514⟩,
  ⟨3729013,3997418⟩,
  ⟨3728910,3997322⟩,
  ⟨3728808,3997226⟩,
  ⟨3728705,3997129⟩,
  ⟨3728603,3997033⟩,
  ⟨3728501,3996937⟩,
  ⟨3728398,3996841⟩,
  ⟨3728296,3996745⟩,
  ⟨3728193,3996649⟩
]

theorem screenA135500Block04896_04928 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04896 screenA135500Boundary04928 screenA135500Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4896 screenA135500Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04928_04960 : List CellEndpoint := [
  ⟨3728091,3996552⟩,
  ⟨3727989,3996456⟩,
  ⟨3727886,3996360⟩,
  ⟨3727784,3996264⟩,
  ⟨3727682,3996168⟩,
  ⟨3727579,3996072⟩,
  ⟨3727477,3995976⟩,
  ⟨3727375,3995880⟩,
  ⟨3727273,3995784⟩,
  ⟨3727170,3995688⟩,
  ⟨3727068,3995592⟩,
  ⟨3726966,3995496⟩,
  ⟨3726864,3995400⟩,
  ⟨3726762,3995304⟩,
  ⟨3726660,3995208⟩,
  ⟨3726558,3995113⟩,
  ⟨3726456,3995017⟩,
  ⟨3726354,3994921⟩,
  ⟨3726251,3994825⟩,
  ⟨3726149,3994729⟩,
  ⟨3726047,3994634⟩,
  ⟨3725945,3994538⟩,
  ⟨3725844,3994442⟩,
  ⟨3725742,3994346⟩,
  ⟨3725640,3994251⟩,
  ⟨3725538,3994155⟩,
  ⟨3725436,3994059⟩,
  ⟨3725334,3993964⟩,
  ⟨3725232,3993868⟩,
  ⟨3725130,3993772⟩,
  ⟨3725028,3993677⟩,
  ⟨3724927,3993581⟩
]

theorem screenA135500Block04928_04960 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04928 screenA135500Boundary04960 screenA135500Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4928 screenA135500Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04960_04992 : List CellEndpoint := [
  ⟨3724825,3993485⟩,
  ⟨3724723,3993390⟩,
  ⟨3724621,3993294⟩,
  ⟨3724520,3993199⟩,
  ⟨3724418,3993103⟩,
  ⟨3724316,3993008⟩,
  ⟨3724214,3992912⟩,
  ⟨3724113,3992817⟩,
  ⟨3724011,3992722⟩,
  ⟨3723910,3992626⟩,
  ⟨3723808,3992531⟩,
  ⟨3723706,3992435⟩,
  ⟨3723605,3992340⟩,
  ⟨3723503,3992245⟩,
  ⟨3723402,3992149⟩,
  ⟨3723300,3992054⟩,
  ⟨3723199,3991959⟩,
  ⟨3723097,3991863⟩,
  ⟨3722996,3991768⟩,
  ⟨3722894,3991673⟩,
  ⟨3722793,3991578⟩,
  ⟨3722691,3991482⟩,
  ⟨3722590,3991387⟩,
  ⟨3722489,3991292⟩,
  ⟨3722387,3991197⟩,
  ⟨3722286,3991102⟩,
  ⟨3722185,3991007⟩,
  ⟨3722083,3990911⟩,
  ⟨3721982,3990816⟩,
  ⟨3721881,3990721⟩,
  ⟨3721780,3990626⟩,
  ⟨3721678,3990531⟩
]

theorem screenA135500Block04960_04992 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04960 screenA135500Boundary04992 screenA135500Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4960 screenA135500Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04992_05024 : List CellEndpoint := [
  ⟨3721577,3990436⟩,
  ⟨3721476,3990341⟩,
  ⟨3721375,3990246⟩,
  ⟨3721274,3990151⟩,
  ⟨3721172,3990056⟩,
  ⟨3721071,3989961⟩,
  ⟨3720970,3989866⟩,
  ⟨3720869,3989771⟩,
  ⟨3720768,3989677⟩,
  ⟨3720667,3989582⟩,
  ⟨3720566,3989487⟩,
  ⟨3720465,3989392⟩,
  ⟨3720364,3989297⟩,
  ⟨3720263,3989202⟩,
  ⟨3720162,3989108⟩,
  ⟨3720061,3989013⟩,
  ⟨3719960,3988918⟩,
  ⟨3719859,3988823⟩,
  ⟨3719758,3988729⟩,
  ⟨3719657,3988634⟩,
  ⟨3719556,3988539⟩,
  ⟨3719456,3988445⟩,
  ⟨3719355,3988350⟩,
  ⟨3719254,3988255⟩,
  ⟨3719153,3988161⟩,
  ⟨3719052,3988066⟩,
  ⟨3718952,3987971⟩,
  ⟨3718851,3987877⟩,
  ⟨3718750,3987782⟩,
  ⟨3718650,3987688⟩,
  ⟨3718549,3987593⟩,
  ⟨3718448,3987499⟩
]

theorem screenA135500Block04992_05024 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04992 screenA135500Boundary05024 screenA135500Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 4992 screenA135500Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05024_05056 : List CellEndpoint := [
  ⟨3718347,3987404⟩,
  ⟨3718247,3987310⟩,
  ⟨3718146,3987215⟩,
  ⟨3718046,3987121⟩,
  ⟨3717945,3987027⟩,
  ⟨3717844,3986932⟩,
  ⟨3717744,3986838⟩,
  ⟨3717643,3986743⟩,
  ⟨3717543,3986649⟩,
  ⟨3717442,3986555⟩,
  ⟨3717342,3986460⟩,
  ⟨3717241,3986366⟩,
  ⟨3717141,3986272⟩,
  ⟨3717041,3986177⟩,
  ⟨3716940,3986083⟩,
  ⟨3716840,3985989⟩,
  ⟨3716739,3985895⟩,
  ⟨3716639,3985801⟩,
  ⟨3716539,3985706⟩,
  ⟨3716438,3985612⟩,
  ⟨3716338,3985518⟩,
  ⟨3716238,3985424⟩,
  ⟨3716138,3985330⟩,
  ⟨3716037,3985236⟩,
  ⟨3715937,3985142⟩,
  ⟨3715837,3985048⟩,
  ⟨3715737,3984954⟩,
  ⟨3715636,3984859⟩,
  ⟨3715536,3984765⟩,
  ⟨3715436,3984671⟩,
  ⟨3715336,3984577⟩,
  ⟨3715236,3984484⟩
]

theorem screenA135500Block05024_05056 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05024 screenA135500Boundary05056 screenA135500Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5024 screenA135500Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05056_05088 : List CellEndpoint := [
  ⟨3715136,3984390⟩,
  ⟨3715036,3984296⟩,
  ⟨3714936,3984202⟩,
  ⟨3714836,3984108⟩,
  ⟨3714736,3984014⟩,
  ⟨3714636,3983920⟩,
  ⟨3714536,3983826⟩,
  ⟨3714436,3983732⟩,
  ⟨3714336,3983639⟩,
  ⟨3714236,3983545⟩,
  ⟨3714136,3983451⟩,
  ⟨3714036,3983357⟩,
  ⟨3713936,3983263⟩,
  ⟨3713836,3983170⟩,
  ⟨3713736,3983076⟩,
  ⟨3713636,3982982⟩,
  ⟨3713537,3982889⟩,
  ⟨3713437,3982795⟩,
  ⟨3713337,3982701⟩,
  ⟨3713237,3982608⟩,
  ⟨3713138,3982514⟩,
  ⟨3713038,3982420⟩,
  ⟨3712938,3982327⟩,
  ⟨3712838,3982233⟩,
  ⟨3712739,3982140⟩,
  ⟨3712639,3982046⟩,
  ⟨3712539,3981953⟩,
  ⟨3712440,3981859⟩,
  ⟨3712340,3981766⟩,
  ⟨3712241,3981672⟩,
  ⟨3712141,3981579⟩,
  ⟨3712041,3981485⟩
]

theorem screenA135500Block05056_05088 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05056 screenA135500Boundary05088 screenA135500Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5056 screenA135500Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows05088_05120 : List CellEndpoint := [
  ⟨3711942,3981392⟩,
  ⟨3711842,3981298⟩,
  ⟨3711743,3981205⟩,
  ⟨3711643,3981112⟩,
  ⟨3711544,3981018⟩,
  ⟨3711444,3980925⟩,
  ⟨3711345,3980832⟩,
  ⟨3711246,3980738⟩,
  ⟨3711146,3980645⟩,
  ⟨3711047,3980552⟩,
  ⟨3710947,3980458⟩,
  ⟨3710848,3980365⟩,
  ⟨3710749,3980272⟩,
  ⟨3710649,3980179⟩,
  ⟨3710550,3980086⟩,
  ⟨3710451,3979992⟩,
  ⟨3710351,3979899⟩,
  ⟨3710252,3979806⟩,
  ⟨3710153,3979713⟩,
  ⟨3710054,3979620⟩,
  ⟨3709954,3979527⟩,
  ⟨3709855,3979434⟩,
  ⟨3709756,3979341⟩,
  ⟨3709657,3979248⟩,
  ⟨3709558,3979155⟩,
  ⟨3709459,3979062⟩,
  ⟨3709360,3978969⟩,
  ⟨3709261,3978876⟩,
  ⟨3709161,3978783⟩,
  ⟨3709062,3978690⟩,
  ⟨3708963,3978597⟩,
  ⟨3708864,3978504⟩
]

theorem screenA135500Block05088_05120 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05088 screenA135500Boundary05120 screenA135500Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 5088 screenA135500Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows04608_04672 : List CellEndpoint := screenA135500Rows04608_04640++screenA135500Rows04640_04672
theorem screenA135500Block04608_04672 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04608 screenA135500Boundary04672 screenA135500Rows04608_04672 :=
  screenA135500Block04608_04640.append screenA135500Block04640_04672

def screenA135500Rows04672_04736 : List CellEndpoint := screenA135500Rows04672_04704++screenA135500Rows04704_04736
theorem screenA135500Block04672_04736 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04672 screenA135500Boundary04736 screenA135500Rows04672_04736 :=
  screenA135500Block04672_04704.append screenA135500Block04704_04736

def screenA135500Rows04608_04736 : List CellEndpoint := screenA135500Rows04608_04672++screenA135500Rows04672_04736
theorem screenA135500Block04608_04736 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04608 screenA135500Boundary04736 screenA135500Rows04608_04736 :=
  screenA135500Block04608_04672.append screenA135500Block04672_04736

def screenA135500Rows04736_04800 : List CellEndpoint := screenA135500Rows04736_04768++screenA135500Rows04768_04800
theorem screenA135500Block04736_04800 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04736 screenA135500Boundary04800 screenA135500Rows04736_04800 :=
  screenA135500Block04736_04768.append screenA135500Block04768_04800

def screenA135500Rows04800_04864 : List CellEndpoint := screenA135500Rows04800_04832++screenA135500Rows04832_04864
theorem screenA135500Block04800_04864 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04800 screenA135500Boundary04864 screenA135500Rows04800_04864 :=
  screenA135500Block04800_04832.append screenA135500Block04832_04864

def screenA135500Rows04736_04864 : List CellEndpoint := screenA135500Rows04736_04800++screenA135500Rows04800_04864
theorem screenA135500Block04736_04864 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04736 screenA135500Boundary04864 screenA135500Rows04736_04864 :=
  screenA135500Block04736_04800.append screenA135500Block04800_04864

def screenA135500Rows04608_04864 : List CellEndpoint := screenA135500Rows04608_04736++screenA135500Rows04736_04864
theorem screenA135500Block04608_04864 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04608 screenA135500Boundary04864 screenA135500Rows04608_04864 :=
  screenA135500Block04608_04736.append screenA135500Block04736_04864

def screenA135500Rows04864_04928 : List CellEndpoint := screenA135500Rows04864_04896++screenA135500Rows04896_04928
theorem screenA135500Block04864_04928 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04864 screenA135500Boundary04928 screenA135500Rows04864_04928 :=
  screenA135500Block04864_04896.append screenA135500Block04896_04928

def screenA135500Rows04928_04992 : List CellEndpoint := screenA135500Rows04928_04960++screenA135500Rows04960_04992
theorem screenA135500Block04928_04992 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04928 screenA135500Boundary04992 screenA135500Rows04928_04992 :=
  screenA135500Block04928_04960.append screenA135500Block04960_04992

def screenA135500Rows04864_04992 : List CellEndpoint := screenA135500Rows04864_04928++screenA135500Rows04928_04992
theorem screenA135500Block04864_04992 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04864 screenA135500Boundary04992 screenA135500Rows04864_04992 :=
  screenA135500Block04864_04928.append screenA135500Block04928_04992

def screenA135500Rows04992_05056 : List CellEndpoint := screenA135500Rows04992_05024++screenA135500Rows05024_05056
theorem screenA135500Block04992_05056 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04992 screenA135500Boundary05056 screenA135500Rows04992_05056 :=
  screenA135500Block04992_05024.append screenA135500Block05024_05056

def screenA135500Rows05056_05120 : List CellEndpoint := screenA135500Rows05056_05088++screenA135500Rows05088_05120
theorem screenA135500Block05056_05120 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05056 screenA135500Boundary05120 screenA135500Rows05056_05120 :=
  screenA135500Block05056_05088.append screenA135500Block05088_05120

def screenA135500Rows04992_05120 : List CellEndpoint := screenA135500Rows04992_05056++screenA135500Rows05056_05120
theorem screenA135500Block04992_05120 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04992 screenA135500Boundary05120 screenA135500Rows04992_05120 :=
  screenA135500Block04992_05056.append screenA135500Block05056_05120

def screenA135500Rows04864_05120 : List CellEndpoint := screenA135500Rows04864_04992++screenA135500Rows04992_05120
theorem screenA135500Block04864_05120 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04864 screenA135500Boundary05120 screenA135500Rows04864_05120 :=
  screenA135500Block04864_04992.append screenA135500Block04992_05120

def screenA135500Rows04608_05120 : List CellEndpoint := screenA135500Rows04608_04864++screenA135500Rows04864_05120
theorem screenA135500Block04608_05120 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04608 screenA135500Boundary05120 screenA135500Rows04608_05120 :=
  screenA135500Block04608_04864.append screenA135500Block04864_05120

end V8.RealModel.ScreenGrid
