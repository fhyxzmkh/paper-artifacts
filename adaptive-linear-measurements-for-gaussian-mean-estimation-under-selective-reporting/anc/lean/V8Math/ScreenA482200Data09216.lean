import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows09216_09248 : List CellEndpoint := [
  ⟨3749821,4017618⟩,
  ⟨3749766,4017567⟩,
  ⟨3749711,4017516⟩,
  ⟨3749656,4017465⟩,
  ⟨3749601,4017414⟩,
  ⟨3749546,4017363⟩,
  ⟨3749491,4017311⟩,
  ⟨3749436,4017260⟩,
  ⟨3749381,4017209⟩,
  ⟨3749326,4017158⟩,
  ⟨3749271,4017107⟩,
  ⟨3749216,4017056⟩,
  ⟨3749162,4017005⟩,
  ⟨3749107,4016954⟩,
  ⟨3749052,4016903⟩,
  ⟨3748997,4016851⟩,
  ⟨3748942,4016800⟩,
  ⟨3748887,4016749⟩,
  ⟨3748832,4016698⟩,
  ⟨3748778,4016647⟩,
  ⟨3748723,4016596⟩,
  ⟨3748668,4016545⟩,
  ⟨3748613,4016494⟩,
  ⟨3748558,4016443⟩,
  ⟨3748503,4016392⟩,
  ⟨3748449,4016341⟩,
  ⟨3748394,4016290⟩,
  ⟨3748339,4016239⟩,
  ⟨3748284,4016188⟩,
  ⟨3748229,4016137⟩,
  ⟨3748175,4016086⟩,
  ⟨3748120,4016035⟩
]

theorem screenA482200Block09216_09248 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09216 screenA482200Boundary09248 screenA482200Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9216 screenA482200Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09248_09280 : List CellEndpoint := [
  ⟨3748065,4015984⟩,
  ⟨3748010,4015933⟩,
  ⟨3747955,4015882⟩,
  ⟨3747901,4015831⟩,
  ⟨3747846,4015780⟩,
  ⟨3747791,4015729⟩,
  ⟨3747736,4015678⟩,
  ⟨3747682,4015627⟩,
  ⟨3747627,4015576⟩,
  ⟨3747572,4015525⟩,
  ⟨3747517,4015474⟩,
  ⟨3747463,4015423⟩,
  ⟨3747408,4015372⟩,
  ⟨3747353,4015321⟩,
  ⟨3747298,4015270⟩,
  ⟨3747244,4015219⟩,
  ⟨3747189,4015169⟩,
  ⟨3747134,4015118⟩,
  ⟨3747080,4015067⟩,
  ⟨3747025,4015016⟩,
  ⟨3746970,4014965⟩,
  ⟨3746916,4014914⟩,
  ⟨3746861,4014863⟩,
  ⟨3746806,4014812⟩,
  ⟨3746752,4014761⟩,
  ⟨3746697,4014711⟩,
  ⟨3746642,4014660⟩,
  ⟨3746588,4014609⟩,
  ⟨3746533,4014558⟩,
  ⟨3746478,4014507⟩,
  ⟨3746424,4014456⟩,
  ⟨3746369,4014405⟩
]

theorem screenA482200Block09248_09280 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09248 screenA482200Boundary09280 screenA482200Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9248 screenA482200Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09280_09312 : List CellEndpoint := [
  ⟨3746314,4014355⟩,
  ⟨3746260,4014304⟩,
  ⟨3746205,4014253⟩,
  ⟨3746151,4014202⟩,
  ⟨3746096,4014151⟩,
  ⟨3746041,4014100⟩,
  ⟨3745987,4014050⟩,
  ⟨3745932,4013999⟩,
  ⟨3745878,4013948⟩,
  ⟨3745823,4013897⟩,
  ⟨3745768,4013846⟩,
  ⟨3745714,4013796⟩,
  ⟨3745659,4013745⟩,
  ⟨3745605,4013694⟩,
  ⟨3745550,4013643⟩,
  ⟨3745496,4013592⟩,
  ⟨3745441,4013542⟩,
  ⟨3745387,4013491⟩,
  ⟨3745332,4013440⟩,
  ⟨3745277,4013389⟩,
  ⟨3745223,4013339⟩,
  ⟨3745168,4013288⟩,
  ⟨3745114,4013237⟩,
  ⟨3745059,4013187⟩,
  ⟨3745005,4013136⟩,
  ⟨3744950,4013085⟩,
  ⟨3744896,4013034⟩,
  ⟨3744841,4012984⟩,
  ⟨3744787,4012933⟩,
  ⟨3744732,4012882⟩,
  ⟨3744678,4012832⟩,
  ⟨3744623,4012781⟩
]

theorem screenA482200Block09280_09312 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09280 screenA482200Boundary09312 screenA482200Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9280 screenA482200Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09312_09344 : List CellEndpoint := [
  ⟨3744569,4012730⟩,
  ⟨3744514,4012680⟩,
  ⟨3744460,4012629⟩,
  ⟨3744406,4012578⟩,
  ⟨3744351,4012528⟩,
  ⟨3744297,4012477⟩,
  ⟨3744242,4012426⟩,
  ⟨3744188,4012376⟩,
  ⟨3744133,4012325⟩,
  ⟨3744079,4012274⟩,
  ⟨3744024,4012224⟩,
  ⟨3743970,4012173⟩,
  ⟨3743916,4012122⟩,
  ⟨3743861,4012072⟩,
  ⟨3743807,4012021⟩,
  ⟨3743752,4011971⟩,
  ⟨3743698,4011920⟩,
  ⟨3743644,4011869⟩,
  ⟨3743589,4011819⟩,
  ⟨3743535,4011768⟩,
  ⟨3743480,4011718⟩,
  ⟨3743426,4011667⟩,
  ⟨3743372,4011616⟩,
  ⟨3743317,4011566⟩,
  ⟨3743263,4011515⟩,
  ⟨3743209,4011465⟩,
  ⟨3743154,4011414⟩,
  ⟨3743100,4011364⟩,
  ⟨3743046,4011313⟩,
  ⟨3742991,4011262⟩,
  ⟨3742937,4011212⟩,
  ⟨3742883,4011161⟩
]

theorem screenA482200Block09312_09344 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09312 screenA482200Boundary09344 screenA482200Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9312 screenA482200Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09344_09376 : List CellEndpoint := [
  ⟨3742828,4011111⟩,
  ⟨3742774,4011060⟩,
  ⟨3742720,4011010⟩,
  ⟨3742665,4010959⟩,
  ⟨3742611,4010909⟩,
  ⟨3742557,4010858⟩,
  ⟨3742503,4010808⟩,
  ⟨3742448,4010757⟩,
  ⟨3742394,4010707⟩,
  ⟨3742340,4010656⟩,
  ⟨3742286,4010606⟩,
  ⟨3742231,4010555⟩,
  ⟨3742177,4010505⟩,
  ⟨3742123,4010454⟩,
  ⟨3742068,4010404⟩,
  ⟨3742014,4010354⟩,
  ⟨3741960,4010303⟩,
  ⟨3741906,4010253⟩,
  ⟨3741852,4010202⟩,
  ⟨3741797,4010152⟩,
  ⟨3741743,4010101⟩,
  ⟨3741689,4010051⟩,
  ⟨3741635,4010000⟩,
  ⟨3741580,4009950⟩,
  ⟨3741526,4009900⟩,
  ⟨3741472,4009849⟩,
  ⟨3741418,4009799⟩,
  ⟨3741364,4009748⟩,
  ⟨3741309,4009698⟩,
  ⟨3741255,4009648⟩,
  ⟨3741201,4009597⟩,
  ⟨3741147,4009547⟩
]

theorem screenA482200Block09344_09376 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09344 screenA482200Boundary09376 screenA482200Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9344 screenA482200Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09376_09408 : List CellEndpoint := [
  ⟨3741093,4009496⟩,
  ⟨3741039,4009446⟩,
  ⟨3740984,4009396⟩,
  ⟨3740930,4009345⟩,
  ⟨3740876,4009295⟩,
  ⟨3740822,4009245⟩,
  ⟨3740768,4009194⟩,
  ⟨3740714,4009144⟩,
  ⟨3740660,4009094⟩,
  ⟨3740606,4009043⟩,
  ⟨3740551,4008993⟩,
  ⟨3740497,4008943⟩,
  ⟨3740443,4008892⟩,
  ⟨3740389,4008842⟩,
  ⟨3740335,4008792⟩,
  ⟨3740281,4008741⟩,
  ⟨3740227,4008691⟩,
  ⟨3740173,4008641⟩,
  ⟨3740119,4008591⟩,
  ⟨3740065,4008540⟩,
  ⟨3740011,4008490⟩,
  ⟨3739956,4008440⟩,
  ⟨3739902,4008389⟩,
  ⟨3739848,4008339⟩,
  ⟨3739794,4008289⟩,
  ⟨3739740,4008239⟩,
  ⟨3739686,4008188⟩,
  ⟨3739632,4008138⟩,
  ⟨3739578,4008088⟩,
  ⟨3739524,4008038⟩,
  ⟨3739470,4007987⟩,
  ⟨3739416,4007937⟩
]

theorem screenA482200Block09376_09408 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09376 screenA482200Boundary09408 screenA482200Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9376 screenA482200Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09408_09440 : List CellEndpoint := [
  ⟨3739362,4007887⟩,
  ⟨3739308,4007837⟩,
  ⟨3739254,4007787⟩,
  ⟨3739200,4007736⟩,
  ⟨3739146,4007686⟩,
  ⟨3739092,4007636⟩,
  ⟨3739038,4007586⟩,
  ⟨3738984,4007536⟩,
  ⟨3738930,4007485⟩,
  ⟨3738876,4007435⟩,
  ⟨3738822,4007385⟩,
  ⟨3738768,4007335⟩,
  ⟨3738714,4007285⟩,
  ⟨3738660,4007235⟩,
  ⟨3738606,4007184⟩,
  ⟨3738553,4007134⟩,
  ⟨3738499,4007084⟩,
  ⟨3738445,4007034⟩,
  ⟨3738391,4006984⟩,
  ⟨3738337,4006934⟩,
  ⟨3738283,4006884⟩,
  ⟨3738229,4006833⟩,
  ⟨3738175,4006783⟩,
  ⟨3738121,4006733⟩,
  ⟨3738067,4006683⟩,
  ⟨3738013,4006633⟩,
  ⟨3737960,4006583⟩,
  ⟨3737906,4006533⟩,
  ⟨3737852,4006483⟩,
  ⟨3737798,4006433⟩,
  ⟨3737744,4006383⟩,
  ⟨3737690,4006333⟩
]

theorem screenA482200Block09408_09440 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09408 screenA482200Boundary09440 screenA482200Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9408 screenA482200Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09440_09472 : List CellEndpoint := [
  ⟨3737636,4006282⟩,
  ⟨3737582,4006232⟩,
  ⟨3737529,4006182⟩,
  ⟨3737475,4006132⟩,
  ⟨3737421,4006082⟩,
  ⟨3737367,4006032⟩,
  ⟨3737313,4005982⟩,
  ⟨3737259,4005932⟩,
  ⟨3737206,4005882⟩,
  ⟨3737152,4005832⟩,
  ⟨3737098,4005782⟩,
  ⟨3737044,4005732⟩,
  ⟨3736990,4005682⟩,
  ⟨3736936,4005632⟩,
  ⟨3736883,4005582⟩,
  ⟨3736829,4005532⟩,
  ⟨3736775,4005482⟩,
  ⟨3736721,4005432⟩,
  ⟨3736668,4005382⟩,
  ⟨3736614,4005332⟩,
  ⟨3736560,4005282⟩,
  ⟨3736506,4005232⟩,
  ⟨3736453,4005182⟩,
  ⟨3736399,4005132⟩,
  ⟨3736345,4005082⟩,
  ⟨3736291,4005032⟩,
  ⟨3736238,4004982⟩,
  ⟨3736184,4004932⟩,
  ⟨3736130,4004882⟩,
  ⟨3736076,4004832⟩,
  ⟨3736023,4004783⟩,
  ⟨3735969,4004733⟩
]

theorem screenA482200Block09440_09472 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09440 screenA482200Boundary09472 screenA482200Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9440 screenA482200Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09472_09504 : List CellEndpoint := [
  ⟨3735915,4004683⟩,
  ⟨3735862,4004633⟩,
  ⟨3735808,4004583⟩,
  ⟨3735754,4004533⟩,
  ⟨3735700,4004483⟩,
  ⟨3735647,4004433⟩,
  ⟨3735593,4004383⟩,
  ⟨3735539,4004333⟩,
  ⟨3735486,4004284⟩,
  ⟨3735432,4004234⟩,
  ⟨3735378,4004184⟩,
  ⟨3735325,4004134⟩,
  ⟨3735271,4004084⟩,
  ⟨3735217,4004034⟩,
  ⟨3735164,4003984⟩,
  ⟨3735110,4003934⟩,
  ⟨3735057,4003885⟩,
  ⟨3735003,4003835⟩,
  ⟨3734949,4003785⟩,
  ⟨3734896,4003735⟩,
  ⟨3734842,4003685⟩,
  ⟨3734788,4003636⟩,
  ⟨3734735,4003586⟩,
  ⟨3734681,4003536⟩,
  ⟨3734628,4003486⟩,
  ⟨3734574,4003436⟩,
  ⟨3734521,4003386⟩,
  ⟨3734467,4003337⟩,
  ⟨3734413,4003287⟩,
  ⟨3734360,4003237⟩,
  ⟨3734306,4003187⟩,
  ⟨3734253,4003138⟩
]

theorem screenA482200Block09472_09504 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09472 screenA482200Boundary09504 screenA482200Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9472 screenA482200Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09504_09536 : List CellEndpoint := [
  ⟨3734199,4003088⟩,
  ⟨3734146,4003038⟩,
  ⟨3734092,4002988⟩,
  ⟨3734038,4002939⟩,
  ⟨3733985,4002889⟩,
  ⟨3733931,4002839⟩,
  ⟨3733878,4002789⟩,
  ⟨3733824,4002740⟩,
  ⟨3733771,4002690⟩,
  ⟨3733717,4002640⟩,
  ⟨3733664,4002590⟩,
  ⟨3733610,4002541⟩,
  ⟨3733557,4002491⟩,
  ⟨3733503,4002441⟩,
  ⟨3733450,4002392⟩,
  ⟨3733396,4002342⟩,
  ⟨3733343,4002292⟩,
  ⟨3733289,4002242⟩,
  ⟨3733236,4002193⟩,
  ⟨3733182,4002143⟩,
  ⟨3733129,4002093⟩,
  ⟨3733076,4002044⟩,
  ⟨3733022,4001994⟩,
  ⟨3732969,4001944⟩,
  ⟨3732915,4001895⟩,
  ⟨3732862,4001845⟩,
  ⟨3732808,4001795⟩,
  ⟨3732755,4001746⟩,
  ⟨3732701,4001696⟩,
  ⟨3732648,4001647⟩,
  ⟨3732595,4001597⟩,
  ⟨3732541,4001547⟩
]

theorem screenA482200Block09504_09536 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09504 screenA482200Boundary09536 screenA482200Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9504 screenA482200Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09536_09568 : List CellEndpoint := [
  ⟨3732488,4001498⟩,
  ⟨3732434,4001448⟩,
  ⟨3732381,4001398⟩,
  ⟨3732328,4001349⟩,
  ⟨3732274,4001299⟩,
  ⟨3732221,4001250⟩,
  ⟨3732167,4001200⟩,
  ⟨3732114,4001150⟩,
  ⟨3732061,4001101⟩,
  ⟨3732007,4001051⟩,
  ⟨3731954,4001002⟩,
  ⟨3731901,4000952⟩,
  ⟨3731847,4000903⟩,
  ⟨3731794,4000853⟩,
  ⟨3731740,4000803⟩,
  ⟨3731687,4000754⟩,
  ⟨3731634,4000704⟩,
  ⟨3731580,4000655⟩,
  ⟨3731527,4000605⟩,
  ⟨3731474,4000556⟩,
  ⟨3731421,4000506⟩,
  ⟨3731367,4000457⟩,
  ⟨3731314,4000407⟩,
  ⟨3731261,4000358⟩,
  ⟨3731207,4000308⟩,
  ⟨3731154,4000259⟩,
  ⟨3731101,4000209⟩,
  ⟨3731047,4000160⟩,
  ⟨3730994,4000110⟩,
  ⟨3730941,4000061⟩,
  ⟨3730888,4000011⟩,
  ⟨3730834,3999962⟩
]

theorem screenA482200Block09536_09568 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09536 screenA482200Boundary09568 screenA482200Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9536 screenA482200Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09568_09600 : List CellEndpoint := [
  ⟨3730781,3999912⟩,
  ⟨3730728,3999863⟩,
  ⟨3730675,3999813⟩,
  ⟨3730621,3999764⟩,
  ⟨3730568,3999714⟩,
  ⟨3730515,3999665⟩,
  ⟨3730462,3999616⟩,
  ⟨3730408,3999566⟩,
  ⟨3730355,3999517⟩,
  ⟨3730302,3999467⟩,
  ⟨3730249,3999418⟩,
  ⟨3730195,3999368⟩,
  ⟨3730142,3999319⟩,
  ⟨3730089,3999270⟩,
  ⟨3730036,3999220⟩,
  ⟨3729983,3999171⟩,
  ⟨3729929,3999121⟩,
  ⟨3729876,3999072⟩,
  ⟨3729823,3999023⟩,
  ⟨3729770,3998973⟩,
  ⟨3729717,3998924⟩,
  ⟨3729664,3998874⟩,
  ⟨3729610,3998825⟩,
  ⟨3729557,3998776⟩,
  ⟨3729504,3998726⟩,
  ⟨3729451,3998677⟩,
  ⟨3729398,3998628⟩,
  ⟨3729345,3998578⟩,
  ⟨3729292,3998529⟩,
  ⟨3729238,3998480⟩,
  ⟨3729185,3998430⟩,
  ⟨3729132,3998381⟩
]

theorem screenA482200Block09568_09600 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09568 screenA482200Boundary09600 screenA482200Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9568 screenA482200Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09600_09632 : List CellEndpoint := [
  ⟨3729079,3998332⟩,
  ⟨3729026,3998282⟩,
  ⟨3728973,3998233⟩,
  ⟨3728920,3998184⟩,
  ⟨3728867,3998134⟩,
  ⟨3728814,3998085⟩,
  ⟨3728760,3998036⟩,
  ⟨3728707,3997987⟩,
  ⟨3728654,3997937⟩,
  ⟨3728601,3997888⟩,
  ⟨3728548,3997839⟩,
  ⟨3728495,3997789⟩,
  ⟨3728442,3997740⟩,
  ⟨3728389,3997691⟩,
  ⟨3728336,3997642⟩,
  ⟨3728283,3997592⟩,
  ⟨3728230,3997543⟩,
  ⟨3728177,3997494⟩,
  ⟨3728124,3997445⟩,
  ⟨3728071,3997395⟩,
  ⟨3728018,3997346⟩,
  ⟨3727965,3997297⟩,
  ⟨3727912,3997248⟩,
  ⟨3727859,3997199⟩,
  ⟨3727806,3997149⟩,
  ⟨3727753,3997100⟩,
  ⟨3727700,3997051⟩,
  ⟨3727647,3997002⟩,
  ⟨3727594,3996952⟩,
  ⟨3727541,3996903⟩,
  ⟨3727488,3996854⟩,
  ⟨3727435,3996805⟩
]

theorem screenA482200Block09600_09632 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09600 screenA482200Boundary09632 screenA482200Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9600 screenA482200Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09632_09664 : List CellEndpoint := [
  ⟨3727382,3996756⟩,
  ⟨3727329,3996707⟩,
  ⟨3727276,3996657⟩,
  ⟨3727223,3996608⟩,
  ⟨3727170,3996559⟩,
  ⟨3727117,3996510⟩,
  ⟨3727064,3996461⟩,
  ⟨3727011,3996412⟩,
  ⟨3726958,3996362⟩,
  ⟨3726905,3996313⟩,
  ⟨3726852,3996264⟩,
  ⟨3726799,3996215⟩,
  ⟨3726746,3996166⟩,
  ⟨3726694,3996117⟩,
  ⟨3726641,3996068⟩,
  ⟨3726588,3996019⟩,
  ⟨3726535,3995970⟩,
  ⟨3726482,3995920⟩,
  ⟨3726429,3995871⟩,
  ⟨3726376,3995822⟩,
  ⟨3726323,3995773⟩,
  ⟨3726270,3995724⟩,
  ⟨3726218,3995675⟩,
  ⟨3726165,3995626⟩,
  ⟨3726112,3995577⟩,
  ⟨3726059,3995528⟩,
  ⟨3726006,3995479⟩,
  ⟨3725953,3995430⟩,
  ⟨3725900,3995381⟩,
  ⟨3725848,3995332⟩,
  ⟨3725795,3995283⟩,
  ⟨3725742,3995234⟩
]

theorem screenA482200Block09632_09664 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09632 screenA482200Boundary09664 screenA482200Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9632 screenA482200Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09664_09696 : List CellEndpoint := [
  ⟨3725689,3995184⟩,
  ⟨3725636,3995135⟩,
  ⟨3725584,3995086⟩,
  ⟨3725531,3995037⟩,
  ⟨3725478,3994988⟩,
  ⟨3725425,3994939⟩,
  ⟨3725372,3994890⟩,
  ⟨3725320,3994841⟩,
  ⟨3725267,3994792⟩,
  ⟨3725214,3994743⟩,
  ⟨3725161,3994694⟩,
  ⟨3725108,3994645⟩,
  ⟨3725056,3994596⟩,
  ⟨3725003,3994547⟩,
  ⟨3724950,3994499⟩,
  ⟨3724897,3994450⟩,
  ⟨3724845,3994401⟩,
  ⟨3724792,3994352⟩,
  ⟨3724739,3994303⟩,
  ⟨3724686,3994254⟩,
  ⟨3724634,3994205⟩,
  ⟨3724581,3994156⟩,
  ⟨3724528,3994107⟩,
  ⟨3724475,3994058⟩,
  ⟨3724423,3994009⟩,
  ⟨3724370,3993960⟩,
  ⟨3724317,3993911⟩,
  ⟨3724265,3993862⟩,
  ⟨3724212,3993813⟩,
  ⟨3724159,3993765⟩,
  ⟨3724107,3993716⟩,
  ⟨3724054,3993667⟩
]

theorem screenA482200Block09664_09696 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09664 screenA482200Boundary09696 screenA482200Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9664 screenA482200Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09696_09728 : List CellEndpoint := [
  ⟨3724001,3993618⟩,
  ⟨3723948,3993569⟩,
  ⟨3723896,3993520⟩,
  ⟨3723843,3993471⟩,
  ⟨3723790,3993422⟩,
  ⟨3723738,3993373⟩,
  ⟨3723685,3993325⟩,
  ⟨3723633,3993276⟩,
  ⟨3723580,3993227⟩,
  ⟨3723527,3993178⟩,
  ⟨3723475,3993129⟩,
  ⟨3723422,3993080⟩,
  ⟨3723369,3993032⟩,
  ⟨3723317,3992983⟩,
  ⟨3723264,3992934⟩,
  ⟨3723211,3992885⟩,
  ⟨3723159,3992836⟩,
  ⟨3723106,3992787⟩,
  ⟨3723054,3992739⟩,
  ⟨3723001,3992690⟩,
  ⟨3722948,3992641⟩,
  ⟨3722896,3992592⟩,
  ⟨3722843,3992543⟩,
  ⟨3722791,3992495⟩,
  ⟨3722738,3992446⟩,
  ⟨3722686,3992397⟩,
  ⟨3722633,3992348⟩,
  ⟨3722580,3992300⟩,
  ⟨3722528,3992251⟩,
  ⟨3722475,3992202⟩,
  ⟨3722423,3992153⟩,
  ⟨3722370,3992105⟩
]

theorem screenA482200Block09696_09728 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09696 screenA482200Boundary09728 screenA482200Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 9696 screenA482200Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows09216_09280 : List CellEndpoint := screenA482200Rows09216_09248++screenA482200Rows09248_09280
theorem screenA482200Block09216_09280 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09216 screenA482200Boundary09280 screenA482200Rows09216_09280 :=
  screenA482200Block09216_09248.append screenA482200Block09248_09280

def screenA482200Rows09280_09344 : List CellEndpoint := screenA482200Rows09280_09312++screenA482200Rows09312_09344
theorem screenA482200Block09280_09344 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09280 screenA482200Boundary09344 screenA482200Rows09280_09344 :=
  screenA482200Block09280_09312.append screenA482200Block09312_09344

def screenA482200Rows09216_09344 : List CellEndpoint := screenA482200Rows09216_09280++screenA482200Rows09280_09344
theorem screenA482200Block09216_09344 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09216 screenA482200Boundary09344 screenA482200Rows09216_09344 :=
  screenA482200Block09216_09280.append screenA482200Block09280_09344

def screenA482200Rows09344_09408 : List CellEndpoint := screenA482200Rows09344_09376++screenA482200Rows09376_09408
theorem screenA482200Block09344_09408 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09344 screenA482200Boundary09408 screenA482200Rows09344_09408 :=
  screenA482200Block09344_09376.append screenA482200Block09376_09408

def screenA482200Rows09408_09472 : List CellEndpoint := screenA482200Rows09408_09440++screenA482200Rows09440_09472
theorem screenA482200Block09408_09472 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09408 screenA482200Boundary09472 screenA482200Rows09408_09472 :=
  screenA482200Block09408_09440.append screenA482200Block09440_09472

def screenA482200Rows09344_09472 : List CellEndpoint := screenA482200Rows09344_09408++screenA482200Rows09408_09472
theorem screenA482200Block09344_09472 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09344 screenA482200Boundary09472 screenA482200Rows09344_09472 :=
  screenA482200Block09344_09408.append screenA482200Block09408_09472

def screenA482200Rows09216_09472 : List CellEndpoint := screenA482200Rows09216_09344++screenA482200Rows09344_09472
theorem screenA482200Block09216_09472 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09216 screenA482200Boundary09472 screenA482200Rows09216_09472 :=
  screenA482200Block09216_09344.append screenA482200Block09344_09472

def screenA482200Rows09472_09536 : List CellEndpoint := screenA482200Rows09472_09504++screenA482200Rows09504_09536
theorem screenA482200Block09472_09536 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09472 screenA482200Boundary09536 screenA482200Rows09472_09536 :=
  screenA482200Block09472_09504.append screenA482200Block09504_09536

def screenA482200Rows09536_09600 : List CellEndpoint := screenA482200Rows09536_09568++screenA482200Rows09568_09600
theorem screenA482200Block09536_09600 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09536 screenA482200Boundary09600 screenA482200Rows09536_09600 :=
  screenA482200Block09536_09568.append screenA482200Block09568_09600

def screenA482200Rows09472_09600 : List CellEndpoint := screenA482200Rows09472_09536++screenA482200Rows09536_09600
theorem screenA482200Block09472_09600 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09472 screenA482200Boundary09600 screenA482200Rows09472_09600 :=
  screenA482200Block09472_09536.append screenA482200Block09536_09600

def screenA482200Rows09600_09664 : List CellEndpoint := screenA482200Rows09600_09632++screenA482200Rows09632_09664
theorem screenA482200Block09600_09664 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09600 screenA482200Boundary09664 screenA482200Rows09600_09664 :=
  screenA482200Block09600_09632.append screenA482200Block09632_09664

def screenA482200Rows09664_09728 : List CellEndpoint := screenA482200Rows09664_09696++screenA482200Rows09696_09728
theorem screenA482200Block09664_09728 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09664 screenA482200Boundary09728 screenA482200Rows09664_09728 :=
  screenA482200Block09664_09696.append screenA482200Block09696_09728

def screenA482200Rows09600_09728 : List CellEndpoint := screenA482200Rows09600_09664++screenA482200Rows09664_09728
theorem screenA482200Block09600_09728 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09600 screenA482200Boundary09728 screenA482200Rows09600_09728 :=
  screenA482200Block09600_09664.append screenA482200Block09664_09728

def screenA482200Rows09472_09728 : List CellEndpoint := screenA482200Rows09472_09600++screenA482200Rows09600_09728
theorem screenA482200Block09472_09728 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09472 screenA482200Boundary09728 screenA482200Rows09472_09728 :=
  screenA482200Block09472_09600.append screenA482200Block09600_09728

def screenA482200Rows09216_09728 : List CellEndpoint := screenA482200Rows09216_09472++screenA482200Rows09472_09728
theorem screenA482200Block09216_09728 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09216 screenA482200Boundary09728 screenA482200Rows09216_09728 :=
  screenA482200Block09216_09472.append screenA482200Block09472_09728

end V8.RealModel.ScreenGrid
