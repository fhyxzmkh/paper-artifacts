import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows06144_06176 : List CellEndpoint := [
  ⟨3893824,4152603⟩,
  ⟨3893745,4152529⟩,
  ⟨3893666,4152454⟩,
  ⟨3893587,4152380⟩,
  ⟨3893508,4152305⟩,
  ⟨3893430,4152231⟩,
  ⟨3893351,4152157⟩,
  ⟨3893272,4152082⟩,
  ⟨3893193,4152008⟩,
  ⟨3893114,4151933⟩,
  ⟨3893035,4151859⟩,
  ⟨3892956,4151785⟩,
  ⟨3892877,4151710⟩,
  ⟨3892798,4151636⟩,
  ⟨3892719,4151562⟩,
  ⟨3892641,4151487⟩,
  ⟨3892562,4151413⟩,
  ⟨3892483,4151339⟩,
  ⟨3892404,4151264⟩,
  ⟨3892325,4151190⟩,
  ⟨3892247,4151116⟩,
  ⟨3892168,4151042⟩,
  ⟨3892089,4150967⟩,
  ⟨3892010,4150893⟩,
  ⟨3891932,4150819⟩,
  ⟨3891853,4150745⟩,
  ⟨3891774,4150671⟩,
  ⟨3891696,4150596⟩,
  ⟨3891617,4150522⟩,
  ⟨3891538,4150448⟩,
  ⟨3891459,4150374⟩,
  ⟨3891381,4150300⟩
]

theorem screenA387000Block06144_06176 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06144 screenA387000Boundary06176 screenA387000Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6144 screenA387000Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06176_06208 : List CellEndpoint := [
  ⟨3891302,4150226⟩,
  ⟨3891224,4150152⟩,
  ⟨3891145,4150078⟩,
  ⟨3891066,4150003⟩,
  ⟨3890988,4149929⟩,
  ⟨3890909,4149855⟩,
  ⟨3890831,4149781⟩,
  ⟨3890752,4149707⟩,
  ⟨3890673,4149633⟩,
  ⟨3890595,4149559⟩,
  ⟨3890516,4149485⟩,
  ⟨3890438,4149411⟩,
  ⟨3890359,4149337⟩,
  ⟨3890281,4149263⟩,
  ⟨3890202,4149189⟩,
  ⟨3890124,4149115⟩,
  ⟨3890045,4149041⟩,
  ⟨3889967,4148967⟩,
  ⟨3889888,4148893⟩,
  ⟨3889810,4148819⟩,
  ⟨3889732,4148745⟩,
  ⟨3889653,4148672⟩,
  ⟨3889575,4148598⟩,
  ⟨3889496,4148524⟩,
  ⟨3889418,4148450⟩,
  ⟨3889340,4148376⟩,
  ⟨3889261,4148302⟩,
  ⟨3889183,4148228⟩,
  ⟨3889105,4148155⟩,
  ⟨3889026,4148081⟩,
  ⟨3888948,4148007⟩,
  ⟨3888870,4147933⟩
]

theorem screenA387000Block06176_06208 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06176 screenA387000Boundary06208 screenA387000Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6176 screenA387000Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06208_06240 : List CellEndpoint := [
  ⟨3888791,4147859⟩,
  ⟨3888713,4147786⟩,
  ⟨3888635,4147712⟩,
  ⟨3888557,4147638⟩,
  ⟨3888478,4147564⟩,
  ⟨3888400,4147491⟩,
  ⟨3888322,4147417⟩,
  ⟨3888244,4147343⟩,
  ⟨3888166,4147270⟩,
  ⟨3888087,4147196⟩,
  ⟨3888009,4147122⟩,
  ⟨3887931,4147048⟩,
  ⟨3887853,4146975⟩,
  ⟨3887775,4146901⟩,
  ⟨3887697,4146828⟩,
  ⟨3887618,4146754⟩,
  ⟨3887540,4146680⟩,
  ⟨3887462,4146607⟩,
  ⟨3887384,4146533⟩,
  ⟨3887306,4146460⟩,
  ⟨3887228,4146386⟩,
  ⟨3887150,4146312⟩,
  ⟨3887072,4146239⟩,
  ⟨3886994,4146165⟩,
  ⟨3886916,4146092⟩,
  ⟨3886838,4146018⟩,
  ⟨3886760,4145945⟩,
  ⟨3886682,4145871⟩,
  ⟨3886604,4145798⟩,
  ⟨3886526,4145724⟩,
  ⟨3886448,4145651⟩,
  ⟨3886370,4145577⟩
]

theorem screenA387000Block06208_06240 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06208 screenA387000Boundary06240 screenA387000Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6208 screenA387000Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06240_06272 : List CellEndpoint := [
  ⟨3886292,4145504⟩,
  ⟨3886214,4145431⟩,
  ⟨3886136,4145357⟩,
  ⟨3886058,4145284⟩,
  ⟨3885980,4145210⟩,
  ⟨3885903,4145137⟩,
  ⟨3885825,4145064⟩,
  ⟨3885747,4144990⟩,
  ⟨3885669,4144917⟩,
  ⟨3885591,4144843⟩,
  ⟨3885513,4144770⟩,
  ⟨3885436,4144697⟩,
  ⟨3885358,4144623⟩,
  ⟨3885280,4144550⟩,
  ⟨3885202,4144477⟩,
  ⟨3885124,4144404⟩,
  ⟨3885047,4144330⟩,
  ⟨3884969,4144257⟩,
  ⟨3884891,4144184⟩,
  ⟨3884813,4144111⟩,
  ⟨3884736,4144037⟩,
  ⟨3884658,4143964⟩,
  ⟨3884580,4143891⟩,
  ⟨3884503,4143818⟩,
  ⟨3884425,4143745⟩,
  ⟨3884347,4143671⟩,
  ⟨3884270,4143598⟩,
  ⟨3884192,4143525⟩,
  ⟨3884114,4143452⟩,
  ⟨3884037,4143379⟩,
  ⟨3883959,4143306⟩,
  ⟨3883882,4143233⟩
]

theorem screenA387000Block06240_06272 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06240 screenA387000Boundary06272 screenA387000Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6240 screenA387000Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06272_06304 : List CellEndpoint := [
  ⟨3883804,4143159⟩,
  ⟨3883726,4143086⟩,
  ⟨3883649,4143013⟩,
  ⟨3883571,4142940⟩,
  ⟨3883494,4142867⟩,
  ⟨3883416,4142794⟩,
  ⟨3883339,4142721⟩,
  ⟨3883261,4142648⟩,
  ⟨3883184,4142575⟩,
  ⟨3883106,4142502⟩,
  ⟨3883029,4142429⟩,
  ⟨3882951,4142356⟩,
  ⟨3882874,4142283⟩,
  ⟨3882796,4142210⟩,
  ⟨3882719,4142137⟩,
  ⟨3882642,4142064⟩,
  ⟨3882564,4141991⟩,
  ⟨3882487,4141918⟩,
  ⟨3882409,4141845⟩,
  ⟨3882332,4141772⟩,
  ⟨3882255,4141700⟩,
  ⟨3882177,4141627⟩,
  ⟨3882100,4141554⟩,
  ⟨3882023,4141481⟩,
  ⟨3881945,4141408⟩,
  ⟨3881868,4141335⟩,
  ⟨3881791,4141262⟩,
  ⟨3881713,4141190⟩,
  ⟨3881636,4141117⟩,
  ⟨3881559,4141044⟩,
  ⟨3881481,4140971⟩,
  ⟨3881404,4140898⟩
]

theorem screenA387000Block06272_06304 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06272 screenA387000Boundary06304 screenA387000Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6272 screenA387000Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06304_06336 : List CellEndpoint := [
  ⟨3881327,4140826⟩,
  ⟨3881250,4140753⟩,
  ⟨3881173,4140680⟩,
  ⟨3881095,4140607⟩,
  ⟨3881018,4140535⟩,
  ⟨3880941,4140462⟩,
  ⟨3880864,4140389⟩,
  ⟨3880787,4140316⟩,
  ⟨3880709,4140244⟩,
  ⟨3880632,4140171⟩,
  ⟨3880555,4140098⟩,
  ⟨3880478,4140026⟩,
  ⟨3880401,4139953⟩,
  ⟨3880324,4139881⟩,
  ⟨3880247,4139808⟩,
  ⟨3880170,4139735⟩,
  ⟨3880093,4139663⟩,
  ⟨3880016,4139590⟩,
  ⟨3879938,4139517⟩,
  ⟨3879861,4139445⟩,
  ⟨3879784,4139372⟩,
  ⟨3879707,4139300⟩,
  ⟨3879630,4139227⟩,
  ⟨3879553,4139155⟩,
  ⟨3879476,4139082⟩,
  ⟨3879399,4139010⟩,
  ⟨3879323,4138937⟩,
  ⟨3879246,4138865⟩,
  ⟨3879169,4138792⟩,
  ⟨3879092,4138720⟩,
  ⟨3879015,4138647⟩,
  ⟨3878938,4138575⟩
]

theorem screenA387000Block06304_06336 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06304 screenA387000Boundary06336 screenA387000Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6304 screenA387000Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06336_06368 : List CellEndpoint := [
  ⟨3878861,4138502⟩,
  ⟨3878784,4138430⟩,
  ⟨3878707,4138358⟩,
  ⟨3878630,4138285⟩,
  ⟨3878553,4138213⟩,
  ⟨3878477,4138140⟩,
  ⟨3878400,4138068⟩,
  ⟨3878323,4137996⟩,
  ⟨3878246,4137923⟩,
  ⟨3878169,4137851⟩,
  ⟨3878093,4137779⟩,
  ⟨3878016,4137706⟩,
  ⟨3877939,4137634⟩,
  ⟨3877862,4137562⟩,
  ⟨3877786,4137489⟩,
  ⟨3877709,4137417⟩,
  ⟨3877632,4137345⟩,
  ⟨3877555,4137272⟩,
  ⟨3877479,4137200⟩,
  ⟨3877402,4137128⟩,
  ⟨3877325,4137056⟩,
  ⟨3877249,4136984⟩,
  ⟨3877172,4136911⟩,
  ⟨3877095,4136839⟩,
  ⟨3877019,4136767⟩,
  ⟨3876942,4136695⟩,
  ⟨3876865,4136623⟩,
  ⟨3876789,4136550⟩,
  ⟨3876712,4136478⟩,
  ⟨3876636,4136406⟩,
  ⟨3876559,4136334⟩,
  ⟨3876482,4136262⟩
]

theorem screenA387000Block06336_06368 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06336 screenA387000Boundary06368 screenA387000Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6336 screenA387000Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06368_06400 : List CellEndpoint := [
  ⟨3876406,4136190⟩,
  ⟨3876329,4136118⟩,
  ⟨3876253,4136046⟩,
  ⟨3876176,4135973⟩,
  ⟨3876100,4135901⟩,
  ⟨3876023,4135829⟩,
  ⟨3875947,4135757⟩,
  ⟨3875870,4135685⟩,
  ⟨3875794,4135613⟩,
  ⟨3875717,4135541⟩,
  ⟨3875641,4135469⟩,
  ⟨3875565,4135397⟩,
  ⟨3875488,4135325⟩,
  ⟨3875412,4135253⟩,
  ⟨3875335,4135181⟩,
  ⟨3875259,4135109⟩,
  ⟨3875182,4135037⟩,
  ⟨3875106,4134965⟩,
  ⟨3875030,4134893⟩,
  ⟨3874953,4134822⟩,
  ⟨3874877,4134750⟩,
  ⟨3874801,4134678⟩,
  ⟨3874724,4134606⟩,
  ⟨3874648,4134534⟩,
  ⟨3874572,4134462⟩,
  ⟨3874495,4134390⟩,
  ⟨3874419,4134318⟩,
  ⟨3874343,4134247⟩,
  ⟨3874267,4134175⟩,
  ⟨3874190,4134103⟩,
  ⟨3874114,4134031⟩,
  ⟨3874038,4133959⟩
]

theorem screenA387000Block06368_06400 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06368 screenA387000Boundary06400 screenA387000Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6368 screenA387000Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06400_06432 : List CellEndpoint := [
  ⟨3873962,4133888⟩,
  ⟨3873885,4133816⟩,
  ⟨3873809,4133744⟩,
  ⟨3873733,4133672⟩,
  ⟨3873657,4133600⟩,
  ⟨3873581,4133529⟩,
  ⟨3873505,4133457⟩,
  ⟨3873428,4133385⟩,
  ⟨3873352,4133314⟩,
  ⟨3873276,4133242⟩,
  ⟨3873200,4133170⟩,
  ⟨3873124,4133099⟩,
  ⟨3873048,4133027⟩,
  ⟨3872972,4132955⟩,
  ⟨3872896,4132884⟩,
  ⟨3872820,4132812⟩,
  ⟨3872744,4132740⟩,
  ⟨3872667,4132669⟩,
  ⟨3872591,4132597⟩,
  ⟨3872515,4132525⟩,
  ⟨3872439,4132454⟩,
  ⟨3872363,4132382⟩,
  ⟨3872287,4132311⟩,
  ⟨3872211,4132239⟩,
  ⟨3872135,4132168⟩,
  ⟨3872060,4132096⟩,
  ⟨3871984,4132025⟩,
  ⟨3871908,4131953⟩,
  ⟨3871832,4131882⟩,
  ⟨3871756,4131810⟩,
  ⟨3871680,4131739⟩,
  ⟨3871604,4131667⟩
]

theorem screenA387000Block06400_06432 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06400 screenA387000Boundary06432 screenA387000Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6400 screenA387000Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06432_06464 : List CellEndpoint := [
  ⟨3871528,4131596⟩,
  ⟨3871452,4131524⟩,
  ⟨3871376,4131453⟩,
  ⟨3871300,4131381⟩,
  ⟨3871225,4131310⟩,
  ⟨3871149,4131238⟩,
  ⟨3871073,4131167⟩,
  ⟨3870997,4131096⟩,
  ⟨3870921,4131024⟩,
  ⟨3870846,4130953⟩,
  ⟨3870770,4130881⟩,
  ⟨3870694,4130810⟩,
  ⟨3870618,4130739⟩,
  ⟨3870542,4130667⟩,
  ⟨3870467,4130596⟩,
  ⟨3870391,4130525⟩,
  ⟨3870315,4130453⟩,
  ⟨3870240,4130382⟩,
  ⟨3870164,4130311⟩,
  ⟨3870088,4130240⟩,
  ⟨3870012,4130168⟩,
  ⟨3869937,4130097⟩,
  ⟨3869861,4130026⟩,
  ⟨3869785,4129955⟩,
  ⟨3869710,4129883⟩,
  ⟨3869634,4129812⟩,
  ⟨3869559,4129741⟩,
  ⟨3869483,4129670⟩,
  ⟨3869407,4129599⟩,
  ⟨3869332,4129527⟩,
  ⟨3869256,4129456⟩,
  ⟨3869181,4129385⟩
]

theorem screenA387000Block06432_06464 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06432 screenA387000Boundary06464 screenA387000Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6432 screenA387000Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06464_06496 : List CellEndpoint := [
  ⟨3869105,4129314⟩,
  ⟨3869030,4129243⟩,
  ⟨3868954,4129172⟩,
  ⟨3868878,4129101⟩,
  ⟨3868803,4129029⟩,
  ⟨3868727,4128958⟩,
  ⟨3868652,4128887⟩,
  ⟨3868576,4128816⟩,
  ⟨3868501,4128745⟩,
  ⟨3868426,4128674⟩,
  ⟨3868350,4128603⟩,
  ⟨3868275,4128532⟩,
  ⟨3868199,4128461⟩,
  ⟨3868124,4128390⟩,
  ⟨3868048,4128319⟩,
  ⟨3867973,4128248⟩,
  ⟨3867898,4128177⟩,
  ⟨3867822,4128106⟩,
  ⟨3867747,4128035⟩,
  ⟨3867671,4127964⟩,
  ⟨3867596,4127893⟩,
  ⟨3867521,4127822⟩,
  ⟨3867445,4127751⟩,
  ⟨3867370,4127680⟩,
  ⟨3867295,4127609⟩,
  ⟨3867219,4127538⟩,
  ⟨3867144,4127468⟩,
  ⟨3867069,4127397⟩,
  ⟨3866994,4127326⟩,
  ⟨3866918,4127255⟩,
  ⟨3866843,4127184⟩,
  ⟨3866768,4127113⟩
]

theorem screenA387000Block06464_06496 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06464 screenA387000Boundary06496 screenA387000Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6464 screenA387000Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06496_06528 : List CellEndpoint := [
  ⟨3866693,4127042⟩,
  ⟨3866617,4126972⟩,
  ⟨3866542,4126901⟩,
  ⟨3866467,4126830⟩,
  ⟨3866392,4126759⟩,
  ⟨3866317,4126688⟩,
  ⟨3866241,4126618⟩,
  ⟨3866166,4126547⟩,
  ⟨3866091,4126476⟩,
  ⟨3866016,4126405⟩,
  ⟨3865941,4126335⟩,
  ⟨3865866,4126264⟩,
  ⟨3865791,4126193⟩,
  ⟨3865715,4126122⟩,
  ⟨3865640,4126052⟩,
  ⟨3865565,4125981⟩,
  ⟨3865490,4125910⟩,
  ⟨3865415,4125840⟩,
  ⟨3865340,4125769⟩,
  ⟨3865265,4125698⟩,
  ⟨3865190,4125628⟩,
  ⟨3865115,4125557⟩,
  ⟨3865040,4125487⟩,
  ⟨3864965,4125416⟩,
  ⟨3864890,4125345⟩,
  ⟨3864815,4125275⟩,
  ⟨3864740,4125204⟩,
  ⟨3864665,4125134⟩,
  ⟨3864590,4125063⟩,
  ⟨3864515,4124992⟩,
  ⟨3864440,4124922⟩,
  ⟨3864365,4124851⟩
]

theorem screenA387000Block06496_06528 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06496 screenA387000Boundary06528 screenA387000Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6496 screenA387000Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06528_06560 : List CellEndpoint := [
  ⟨3864290,4124781⟩,
  ⟨3864216,4124710⟩,
  ⟨3864141,4124640⟩,
  ⟨3864066,4124569⟩,
  ⟨3863991,4124499⟩,
  ⟨3863916,4124428⟩,
  ⟨3863841,4124358⟩,
  ⟨3863766,4124287⟩,
  ⟨3863692,4124217⟩,
  ⟨3863617,4124147⟩,
  ⟨3863542,4124076⟩,
  ⟨3863467,4124006⟩,
  ⟨3863392,4123935⟩,
  ⟨3863318,4123865⟩,
  ⟨3863243,4123795⟩,
  ⟨3863168,4123724⟩,
  ⟨3863093,4123654⟩,
  ⟨3863018,4123583⟩,
  ⟨3862944,4123513⟩,
  ⟨3862869,4123443⟩,
  ⟨3862794,4123372⟩,
  ⟨3862720,4123302⟩,
  ⟨3862645,4123232⟩,
  ⟨3862570,4123162⟩,
  ⟨3862496,4123091⟩,
  ⟨3862421,4123021⟩,
  ⟨3862346,4122951⟩,
  ⟨3862272,4122880⟩,
  ⟨3862197,4122810⟩,
  ⟨3862122,4122740⟩,
  ⟨3862048,4122670⟩,
  ⟨3861973,4122600⟩
]

theorem screenA387000Block06528_06560 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06528 screenA387000Boundary06560 screenA387000Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6528 screenA387000Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06560_06592 : List CellEndpoint := [
  ⟨3861899,4122529⟩,
  ⟨3861824,4122459⟩,
  ⟨3861749,4122389⟩,
  ⟨3861675,4122319⟩,
  ⟨3861600,4122249⟩,
  ⟨3861526,4122178⟩,
  ⟨3861451,4122108⟩,
  ⟨3861377,4122038⟩,
  ⟨3861302,4121968⟩,
  ⟨3861228,4121898⟩,
  ⟨3861153,4121828⟩,
  ⟨3861079,4121758⟩,
  ⟨3861004,4121687⟩,
  ⟨3860930,4121617⟩,
  ⟨3860855,4121547⟩,
  ⟨3860781,4121477⟩,
  ⟨3860707,4121407⟩,
  ⟨3860632,4121337⟩,
  ⟨3860558,4121267⟩,
  ⟨3860483,4121197⟩,
  ⟨3860409,4121127⟩,
  ⟨3860335,4121057⟩,
  ⟨3860260,4120987⟩,
  ⟨3860186,4120917⟩,
  ⟨3860111,4120847⟩,
  ⟨3860037,4120777⟩,
  ⟨3859963,4120707⟩,
  ⟨3859888,4120637⟩,
  ⟨3859814,4120567⟩,
  ⟨3859740,4120497⟩,
  ⟨3859666,4120427⟩,
  ⟨3859591,4120357⟩
]

theorem screenA387000Block06560_06592 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06560 screenA387000Boundary06592 screenA387000Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6560 screenA387000Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06592_06624 : List CellEndpoint := [
  ⟨3859517,4120288⟩,
  ⟨3859443,4120218⟩,
  ⟨3859368,4120148⟩,
  ⟨3859294,4120078⟩,
  ⟨3859220,4120008⟩,
  ⟨3859146,4119938⟩,
  ⟨3859072,4119868⟩,
  ⟨3858997,4119798⟩,
  ⟨3858923,4119729⟩,
  ⟨3858849,4119659⟩,
  ⟨3858775,4119589⟩,
  ⟨3858701,4119519⟩,
  ⟨3858626,4119449⟩,
  ⟨3858552,4119380⟩,
  ⟨3858478,4119310⟩,
  ⟨3858404,4119240⟩,
  ⟨3858330,4119170⟩,
  ⟨3858256,4119101⟩,
  ⟨3858182,4119031⟩,
  ⟨3858108,4118961⟩,
  ⟨3858034,4118891⟩,
  ⟨3857960,4118822⟩,
  ⟨3857885,4118752⟩,
  ⟨3857811,4118682⟩,
  ⟨3857737,4118613⟩,
  ⟨3857663,4118543⟩,
  ⟨3857589,4118473⟩,
  ⟨3857515,4118404⟩,
  ⟨3857441,4118334⟩,
  ⟨3857367,4118264⟩,
  ⟨3857293,4118195⟩,
  ⟨3857219,4118125⟩
]

theorem screenA387000Block06592_06624 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06592 screenA387000Boundary06624 screenA387000Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6592 screenA387000Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06624_06656 : List CellEndpoint := [
  ⟨3857145,4118056⟩,
  ⟨3857071,4117986⟩,
  ⟨3856997,4117916⟩,
  ⟨3856924,4117847⟩,
  ⟨3856850,4117777⟩,
  ⟨3856776,4117708⟩,
  ⟨3856702,4117638⟩,
  ⟨3856628,4117569⟩,
  ⟨3856554,4117499⟩,
  ⟨3856480,4117430⟩,
  ⟨3856406,4117360⟩,
  ⟨3856332,4117291⟩,
  ⟨3856259,4117221⟩,
  ⟨3856185,4117152⟩,
  ⟨3856111,4117082⟩,
  ⟨3856037,4117013⟩,
  ⟨3855963,4116943⟩,
  ⟨3855890,4116874⟩,
  ⟨3855816,4116804⟩,
  ⟨3855742,4116735⟩,
  ⟨3855668,4116666⟩,
  ⟨3855594,4116596⟩,
  ⟨3855521,4116527⟩,
  ⟨3855447,4116457⟩,
  ⟨3855373,4116388⟩,
  ⟨3855300,4116319⟩,
  ⟨3855226,4116249⟩,
  ⟨3855152,4116180⟩,
  ⟨3855078,4116111⟩,
  ⟨3855005,4116041⟩,
  ⟨3854931,4115972⟩,
  ⟨3854857,4115903⟩
]

theorem screenA387000Block06624_06656 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06624 screenA387000Boundary06656 screenA387000Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6624 screenA387000Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06144_06208 : List CellEndpoint := screenA387000Rows06144_06176++screenA387000Rows06176_06208
theorem screenA387000Block06144_06208 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06144 screenA387000Boundary06208 screenA387000Rows06144_06208 :=
  screenA387000Block06144_06176.append screenA387000Block06176_06208

def screenA387000Rows06208_06272 : List CellEndpoint := screenA387000Rows06208_06240++screenA387000Rows06240_06272
theorem screenA387000Block06208_06272 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06208 screenA387000Boundary06272 screenA387000Rows06208_06272 :=
  screenA387000Block06208_06240.append screenA387000Block06240_06272

def screenA387000Rows06144_06272 : List CellEndpoint := screenA387000Rows06144_06208++screenA387000Rows06208_06272
theorem screenA387000Block06144_06272 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06144 screenA387000Boundary06272 screenA387000Rows06144_06272 :=
  screenA387000Block06144_06208.append screenA387000Block06208_06272

def screenA387000Rows06272_06336 : List CellEndpoint := screenA387000Rows06272_06304++screenA387000Rows06304_06336
theorem screenA387000Block06272_06336 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06272 screenA387000Boundary06336 screenA387000Rows06272_06336 :=
  screenA387000Block06272_06304.append screenA387000Block06304_06336

def screenA387000Rows06336_06400 : List CellEndpoint := screenA387000Rows06336_06368++screenA387000Rows06368_06400
theorem screenA387000Block06336_06400 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06336 screenA387000Boundary06400 screenA387000Rows06336_06400 :=
  screenA387000Block06336_06368.append screenA387000Block06368_06400

def screenA387000Rows06272_06400 : List CellEndpoint := screenA387000Rows06272_06336++screenA387000Rows06336_06400
theorem screenA387000Block06272_06400 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06272 screenA387000Boundary06400 screenA387000Rows06272_06400 :=
  screenA387000Block06272_06336.append screenA387000Block06336_06400

def screenA387000Rows06144_06400 : List CellEndpoint := screenA387000Rows06144_06272++screenA387000Rows06272_06400
theorem screenA387000Block06144_06400 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06144 screenA387000Boundary06400 screenA387000Rows06144_06400 :=
  screenA387000Block06144_06272.append screenA387000Block06272_06400

def screenA387000Rows06400_06464 : List CellEndpoint := screenA387000Rows06400_06432++screenA387000Rows06432_06464
theorem screenA387000Block06400_06464 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06400 screenA387000Boundary06464 screenA387000Rows06400_06464 :=
  screenA387000Block06400_06432.append screenA387000Block06432_06464

def screenA387000Rows06464_06528 : List CellEndpoint := screenA387000Rows06464_06496++screenA387000Rows06496_06528
theorem screenA387000Block06464_06528 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06464 screenA387000Boundary06528 screenA387000Rows06464_06528 :=
  screenA387000Block06464_06496.append screenA387000Block06496_06528

def screenA387000Rows06400_06528 : List CellEndpoint := screenA387000Rows06400_06464++screenA387000Rows06464_06528
theorem screenA387000Block06400_06528 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06400 screenA387000Boundary06528 screenA387000Rows06400_06528 :=
  screenA387000Block06400_06464.append screenA387000Block06464_06528

def screenA387000Rows06528_06592 : List CellEndpoint := screenA387000Rows06528_06560++screenA387000Rows06560_06592
theorem screenA387000Block06528_06592 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06528 screenA387000Boundary06592 screenA387000Rows06528_06592 :=
  screenA387000Block06528_06560.append screenA387000Block06560_06592

def screenA387000Rows06592_06656 : List CellEndpoint := screenA387000Rows06592_06624++screenA387000Rows06624_06656
theorem screenA387000Block06592_06656 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06592 screenA387000Boundary06656 screenA387000Rows06592_06656 :=
  screenA387000Block06592_06624.append screenA387000Block06624_06656

def screenA387000Rows06528_06656 : List CellEndpoint := screenA387000Rows06528_06592++screenA387000Rows06592_06656
theorem screenA387000Block06528_06656 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06528 screenA387000Boundary06656 screenA387000Rows06528_06656 :=
  screenA387000Block06528_06592.append screenA387000Block06592_06656

def screenA387000Rows06400_06656 : List CellEndpoint := screenA387000Rows06400_06528++screenA387000Rows06528_06656
theorem screenA387000Block06400_06656 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06400 screenA387000Boundary06656 screenA387000Rows06400_06656 :=
  screenA387000Block06400_06528.append screenA387000Block06528_06656

def screenA387000Rows06144_06656 : List CellEndpoint := screenA387000Rows06144_06400++screenA387000Rows06400_06656
theorem screenA387000Block06144_06656 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06144 screenA387000Boundary06656 screenA387000Rows06144_06656 :=
  screenA387000Block06144_06400.append screenA387000Block06400_06656

end V8.RealModel.ScreenGrid
