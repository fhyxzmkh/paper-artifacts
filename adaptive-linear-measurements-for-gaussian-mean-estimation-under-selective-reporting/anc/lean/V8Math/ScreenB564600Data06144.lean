import V8Math.ScreenB564600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB564600Rows06144_06176 : List CellEndpoint := [
  ⟨3989535,4242985⟩,
  ⟨3989458,4242912⟩,
  ⟨3989380,4242839⟩,
  ⟨3989303,4242766⟩,
  ⟨3989226,4242693⟩,
  ⟨3989149,4242620⟩,
  ⟨3989071,4242547⟩,
  ⟨3988994,4242474⟩,
  ⟨3988917,4242401⟩,
  ⟨3988840,4242328⟩,
  ⟨3988763,4242255⟩,
  ⟨3988686,4242183⟩,
  ⟨3988608,4242110⟩,
  ⟨3988531,4242037⟩,
  ⟨3988454,4241964⟩,
  ⟨3988377,4241891⟩,
  ⟨3988300,4241818⟩,
  ⟨3988223,4241745⟩,
  ⟨3988146,4241672⟩,
  ⟨3988069,4241600⟩,
  ⟨3987992,4241527⟩,
  ⟨3987915,4241454⟩,
  ⟨3987838,4241381⟩,
  ⟨3987761,4241308⟩,
  ⟨3987684,4241236⟩,
  ⟨3987607,4241163⟩,
  ⟨3987530,4241090⟩,
  ⟨3987453,4241017⟩,
  ⟨3987376,4240945⟩,
  ⟨3987299,4240872⟩,
  ⟨3987222,4240799⟩,
  ⟨3987145,4240727⟩
]

theorem screenB564600Block06144_06176 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06144 screenB564600Boundary06176 screenB564600Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6144 screenB564600Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06176_06208 : List CellEndpoint := [
  ⟨3987068,4240654⟩,
  ⟨3986991,4240581⟩,
  ⟨3986914,4240509⟩,
  ⟨3986837,4240436⟩,
  ⟨3986761,4240363⟩,
  ⟨3986684,4240291⟩,
  ⟨3986607,4240218⟩,
  ⟨3986530,4240145⟩,
  ⟨3986453,4240073⟩,
  ⟨3986376,4240000⟩,
  ⟨3986300,4239928⟩,
  ⟨3986223,4239855⟩,
  ⟨3986146,4239783⟩,
  ⟨3986069,4239710⟩,
  ⟨3985993,4239637⟩,
  ⟨3985916,4239565⟩,
  ⟨3985839,4239492⟩,
  ⟨3985762,4239420⟩,
  ⟨3985686,4239347⟩,
  ⟨3985609,4239275⟩,
  ⟨3985532,4239202⟩,
  ⟨3985456,4239130⟩,
  ⟨3985379,4239057⟩,
  ⟨3985302,4238985⟩,
  ⟨3985226,4238913⟩,
  ⟨3985149,4238840⟩,
  ⟨3985072,4238768⟩,
  ⟨3984996,4238695⟩,
  ⟨3984919,4238623⟩,
  ⟨3984842,4238551⟩,
  ⟨3984766,4238478⟩,
  ⟨3984689,4238406⟩
]

theorem screenB564600Block06176_06208 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06176 screenB564600Boundary06208 screenB564600Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6176 screenB564600Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06208_06240 : List CellEndpoint := [
  ⟨3984613,4238334⟩,
  ⟨3984536,4238261⟩,
  ⟨3984460,4238189⟩,
  ⟨3984383,4238117⟩,
  ⟨3984307,4238044⟩,
  ⟨3984230,4237972⟩,
  ⟨3984154,4237900⟩,
  ⟨3984077,4237827⟩,
  ⟨3984001,4237755⟩,
  ⟨3983924,4237683⟩,
  ⟨3983848,4237611⟩,
  ⟨3983771,4237538⟩,
  ⟨3983695,4237466⟩,
  ⟨3983618,4237394⟩,
  ⟨3983542,4237322⟩,
  ⟨3983466,4237250⟩,
  ⟨3983389,4237177⟩,
  ⟨3983313,4237105⟩,
  ⟨3983237,4237033⟩,
  ⟨3983160,4236961⟩,
  ⟨3983084,4236889⟩,
  ⟨3983008,4236817⟩,
  ⟨3982931,4236745⟩,
  ⟨3982855,4236672⟩,
  ⟨3982779,4236600⟩,
  ⟨3982702,4236528⟩,
  ⟨3982626,4236456⟩,
  ⟨3982550,4236384⟩,
  ⟨3982474,4236312⟩,
  ⟨3982397,4236240⟩,
  ⟨3982321,4236168⟩,
  ⟨3982245,4236096⟩
]

theorem screenB564600Block06208_06240 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06208 screenB564600Boundary06240 screenB564600Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6208 screenB564600Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06240_06272 : List CellEndpoint := [
  ⟨3982169,4236024⟩,
  ⟨3982092,4235952⟩,
  ⟨3982016,4235880⟩,
  ⟨3981940,4235808⟩,
  ⟨3981864,4235736⟩,
  ⟨3981788,4235664⟩,
  ⟨3981712,4235592⟩,
  ⟨3981635,4235520⟩,
  ⟨3981559,4235448⟩,
  ⟨3981483,4235376⟩,
  ⟨3981407,4235304⟩,
  ⟨3981331,4235232⟩,
  ⟨3981255,4235161⟩,
  ⟨3981179,4235089⟩,
  ⟨3981103,4235017⟩,
  ⟨3981027,4234945⟩,
  ⟨3980951,4234873⟩,
  ⟨3980875,4234801⟩,
  ⟨3980799,4234729⟩,
  ⟨3980723,4234658⟩,
  ⟨3980647,4234586⟩,
  ⟨3980571,4234514⟩,
  ⟨3980495,4234442⟩,
  ⟨3980419,4234371⟩,
  ⟨3980343,4234299⟩,
  ⟨3980267,4234227⟩,
  ⟨3980191,4234155⟩,
  ⟨3980115,4234084⟩,
  ⟨3980039,4234012⟩,
  ⟨3979963,4233940⟩,
  ⟨3979887,4233868⟩,
  ⟨3979811,4233797⟩
]

theorem screenB564600Block06240_06272 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06240 screenB564600Boundary06272 screenB564600Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6240 screenB564600Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06272_06304 : List CellEndpoint := [
  ⟨3979735,4233725⟩,
  ⟨3979660,4233653⟩,
  ⟨3979584,4233582⟩,
  ⟨3979508,4233510⟩,
  ⟨3979432,4233438⟩,
  ⟨3979356,4233367⟩,
  ⟨3979280,4233295⟩,
  ⟨3979205,4233224⟩,
  ⟨3979129,4233152⟩,
  ⟨3979053,4233080⟩,
  ⟨3978977,4233009⟩,
  ⟨3978902,4232937⟩,
  ⟨3978826,4232866⟩,
  ⟨3978750,4232794⟩,
  ⟨3978674,4232723⟩,
  ⟨3978599,4232651⟩,
  ⟨3978523,4232580⟩,
  ⟨3978447,4232508⟩,
  ⟨3978372,4232437⟩,
  ⟨3978296,4232365⟩,
  ⟨3978220,4232294⟩,
  ⟨3978145,4232222⟩,
  ⟨3978069,4232151⟩,
  ⟨3977993,4232079⟩,
  ⟨3977918,4232008⟩,
  ⟨3977842,4231936⟩,
  ⟨3977767,4231865⟩,
  ⟨3977691,4231794⟩,
  ⟨3977615,4231722⟩,
  ⟨3977540,4231651⟩,
  ⟨3977464,4231579⟩,
  ⟨3977389,4231508⟩
]

theorem screenB564600Block06272_06304 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06272 screenB564600Boundary06304 screenB564600Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6272 screenB564600Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06304_06336 : List CellEndpoint := [
  ⟨3977313,4231437⟩,
  ⟨3977238,4231365⟩,
  ⟨3977162,4231294⟩,
  ⟨3977087,4231223⟩,
  ⟨3977011,4231151⟩,
  ⟨3976936,4231080⟩,
  ⟨3976860,4231009⟩,
  ⟨3976785,4230937⟩,
  ⟨3976709,4230866⟩,
  ⟨3976634,4230795⟩,
  ⟨3976559,4230724⟩,
  ⟨3976483,4230652⟩,
  ⟨3976408,4230581⟩,
  ⟨3976332,4230510⟩,
  ⟨3976257,4230439⟩,
  ⟨3976182,4230368⟩,
  ⟨3976106,4230296⟩,
  ⟨3976031,4230225⟩,
  ⟨3975956,4230154⟩,
  ⟨3975880,4230083⟩,
  ⟨3975805,4230012⟩,
  ⟨3975730,4229941⟩,
  ⟨3975654,4229869⟩,
  ⟨3975579,4229798⟩,
  ⟨3975504,4229727⟩,
  ⟨3975429,4229656⟩,
  ⟨3975353,4229585⟩,
  ⟨3975278,4229514⟩,
  ⟨3975203,4229443⟩,
  ⟨3975128,4229372⟩,
  ⟨3975052,4229301⟩,
  ⟨3974977,4229230⟩
]

theorem screenB564600Block06304_06336 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06304 screenB564600Boundary06336 screenB564600Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6304 screenB564600Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06336_06368 : List CellEndpoint := [
  ⟨3974902,4229159⟩,
  ⟨3974827,4229088⟩,
  ⟨3974752,4229017⟩,
  ⟨3974676,4228946⟩,
  ⟨3974601,4228875⟩,
  ⟨3974526,4228804⟩,
  ⟨3974451,4228733⟩,
  ⟨3974376,4228662⟩,
  ⟨3974301,4228591⟩,
  ⟨3974226,4228520⟩,
  ⟨3974151,4228449⟩,
  ⟨3974076,4228378⟩,
  ⟨3974000,4228307⟩,
  ⟨3973925,4228236⟩,
  ⟨3973850,4228165⟩,
  ⟨3973775,4228095⟩,
  ⟨3973700,4228024⟩,
  ⟨3973625,4227953⟩,
  ⟨3973550,4227882⟩,
  ⟨3973475,4227811⟩,
  ⟨3973400,4227740⟩,
  ⟨3973325,4227670⟩,
  ⟨3973250,4227599⟩,
  ⟨3973175,4227528⟩,
  ⟨3973101,4227457⟩,
  ⟨3973026,4227386⟩,
  ⟨3972951,4227316⟩,
  ⟨3972876,4227245⟩,
  ⟨3972801,4227174⟩,
  ⟨3972726,4227103⟩,
  ⟨3972651,4227033⟩,
  ⟨3972576,4226962⟩
]

theorem screenB564600Block06336_06368 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06336 screenB564600Boundary06368 screenB564600Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6336 screenB564600Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06368_06400 : List CellEndpoint := [
  ⟨3972501,4226891⟩,
  ⟨3972427,4226821⟩,
  ⟨3972352,4226750⟩,
  ⟨3972277,4226679⟩,
  ⟨3972202,4226609⟩,
  ⟨3972127,4226538⟩,
  ⟨3972052,4226467⟩,
  ⟨3971978,4226397⟩,
  ⟨3971903,4226326⟩,
  ⟨3971828,4226255⟩,
  ⟨3971753,4226185⟩,
  ⟨3971679,4226114⟩,
  ⟨3971604,4226044⟩,
  ⟨3971529,4225973⟩,
  ⟨3971454,4225902⟩,
  ⟨3971380,4225832⟩,
  ⟨3971305,4225761⟩,
  ⟨3971230,4225691⟩,
  ⟨3971156,4225620⟩,
  ⟨3971081,4225550⟩,
  ⟨3971006,4225479⟩,
  ⟨3970932,4225409⟩,
  ⟨3970857,4225338⟩,
  ⟨3970783,4225268⟩,
  ⟨3970708,4225197⟩,
  ⟨3970633,4225127⟩,
  ⟨3970559,4225056⟩,
  ⟨3970484,4224986⟩,
  ⟨3970410,4224916⟩,
  ⟨3970335,4224845⟩,
  ⟨3970260,4224775⟩,
  ⟨3970186,4224704⟩
]

theorem screenB564600Block06368_06400 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06368 screenB564600Boundary06400 screenB564600Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6368 screenB564600Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06400_06432 : List CellEndpoint := [
  ⟨3970111,4224634⟩,
  ⟨3970037,4224564⟩,
  ⟨3969962,4224493⟩,
  ⟨3969888,4224423⟩,
  ⟨3969813,4224353⟩,
  ⟨3969739,4224282⟩,
  ⟨3969664,4224212⟩,
  ⟨3969590,4224142⟩,
  ⟨3969516,4224071⟩,
  ⟨3969441,4224001⟩,
  ⟨3969367,4223931⟩,
  ⟨3969292,4223860⟩,
  ⟨3969218,4223790⟩,
  ⟨3969144,4223720⟩,
  ⟨3969069,4223650⟩,
  ⟨3968995,4223579⟩,
  ⟨3968920,4223509⟩,
  ⟨3968846,4223439⟩,
  ⟨3968772,4223369⟩,
  ⟨3968697,4223299⟩,
  ⟨3968623,4223228⟩,
  ⟨3968549,4223158⟩,
  ⟨3968474,4223088⟩,
  ⟨3968400,4223018⟩,
  ⟨3968326,4222948⟩,
  ⟨3968252,4222878⟩,
  ⟨3968177,4222807⟩,
  ⟨3968103,4222737⟩,
  ⟨3968029,4222667⟩,
  ⟨3967955,4222597⟩,
  ⟨3967880,4222527⟩,
  ⟨3967806,4222457⟩
]

theorem screenB564600Block06400_06432 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06400 screenB564600Boundary06432 screenB564600Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6400 screenB564600Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06432_06464 : List CellEndpoint := [
  ⟨3967732,4222387⟩,
  ⟨3967658,4222317⟩,
  ⟨3967584,4222247⟩,
  ⟨3967510,4222177⟩,
  ⟨3967435,4222107⟩,
  ⟨3967361,4222037⟩,
  ⟨3967287,4221967⟩,
  ⟨3967213,4221897⟩,
  ⟨3967139,4221827⟩,
  ⟨3967065,4221757⟩,
  ⟨3966991,4221687⟩,
  ⟨3966917,4221617⟩,
  ⟨3966842,4221547⟩,
  ⟨3966768,4221477⟩,
  ⟨3966694,4221407⟩,
  ⟨3966620,4221337⟩,
  ⟨3966546,4221267⟩,
  ⟨3966472,4221197⟩,
  ⟨3966398,4221127⟩,
  ⟨3966324,4221057⟩,
  ⟨3966250,4220988⟩,
  ⟨3966176,4220918⟩,
  ⟨3966102,4220848⟩,
  ⟨3966028,4220778⟩,
  ⟨3965954,4220708⟩,
  ⟨3965880,4220638⟩,
  ⟨3965806,4220569⟩,
  ⟨3965733,4220499⟩,
  ⟨3965659,4220429⟩,
  ⟨3965585,4220359⟩,
  ⟨3965511,4220289⟩,
  ⟨3965437,4220220⟩
]

theorem screenB564600Block06432_06464 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06432 screenB564600Boundary06464 screenB564600Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6432 screenB564600Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06464_06496 : List CellEndpoint := [
  ⟨3965363,4220150⟩,
  ⟨3965289,4220080⟩,
  ⟨3965215,4220010⟩,
  ⟨3965141,4219941⟩,
  ⟨3965068,4219871⟩,
  ⟨3964994,4219801⟩,
  ⟨3964920,4219732⟩,
  ⟨3964846,4219662⟩,
  ⟨3964772,4219592⟩,
  ⟨3964699,4219523⟩,
  ⟨3964625,4219453⟩,
  ⟨3964551,4219383⟩,
  ⟨3964477,4219314⟩,
  ⟨3964404,4219244⟩,
  ⟨3964330,4219174⟩,
  ⟨3964256,4219105⟩,
  ⟨3964182,4219035⟩,
  ⟨3964109,4218966⟩,
  ⟨3964035,4218896⟩,
  ⟨3963961,4218826⟩,
  ⟨3963888,4218757⟩,
  ⟨3963814,4218687⟩,
  ⟨3963740,4218618⟩,
  ⟨3963667,4218548⟩,
  ⟨3963593,4218479⟩,
  ⟨3963519,4218409⟩,
  ⟨3963446,4218340⟩,
  ⟨3963372,4218270⟩,
  ⟨3963299,4218201⟩,
  ⟨3963225,4218131⟩,
  ⟨3963151,4218062⟩,
  ⟨3963078,4217992⟩
]

theorem screenB564600Block06464_06496 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06464 screenB564600Boundary06496 screenB564600Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6464 screenB564600Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06496_06528 : List CellEndpoint := [
  ⟨3963004,4217923⟩,
  ⟨3962931,4217853⟩,
  ⟨3962857,4217784⟩,
  ⟨3962784,4217715⟩,
  ⟨3962710,4217645⟩,
  ⟨3962637,4217576⟩,
  ⟨3962563,4217506⟩,
  ⟨3962490,4217437⟩,
  ⟨3962416,4217368⟩,
  ⟨3962343,4217298⟩,
  ⟨3962269,4217229⟩,
  ⟨3962196,4217160⟩,
  ⟨3962123,4217090⟩,
  ⟨3962049,4217021⟩,
  ⟨3961976,4216952⟩,
  ⟨3961902,4216882⟩,
  ⟨3961829,4216813⟩,
  ⟨3961756,4216744⟩,
  ⟨3961682,4216674⟩,
  ⟨3961609,4216605⟩,
  ⟨3961535,4216536⟩,
  ⟨3961462,4216467⟩,
  ⟨3961389,4216397⟩,
  ⟨3961315,4216328⟩,
  ⟨3961242,4216259⟩,
  ⟨3961169,4216190⟩,
  ⟨3961096,4216121⟩,
  ⟨3961022,4216051⟩,
  ⟨3960949,4215982⟩,
  ⟨3960876,4215913⟩,
  ⟨3960802,4215844⟩,
  ⟨3960729,4215775⟩
]

theorem screenB564600Block06496_06528 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06496 screenB564600Boundary06528 screenB564600Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6496 screenB564600Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06528_06560 : List CellEndpoint := [
  ⟨3960656,4215706⟩,
  ⟨3960583,4215637⟩,
  ⟨3960510,4215567⟩,
  ⟨3960436,4215498⟩,
  ⟨3960363,4215429⟩,
  ⟨3960290,4215360⟩,
  ⟨3960217,4215291⟩,
  ⟨3960144,4215222⟩,
  ⟨3960070,4215153⟩,
  ⟨3959997,4215084⟩,
  ⟨3959924,4215015⟩,
  ⟨3959851,4214946⟩,
  ⟨3959778,4214877⟩,
  ⟨3959705,4214808⟩,
  ⟨3959632,4214739⟩,
  ⟨3959559,4214670⟩,
  ⟨3959486,4214601⟩,
  ⟨3959413,4214532⟩,
  ⟨3959339,4214463⟩,
  ⟨3959266,4214394⟩,
  ⟨3959193,4214325⟩,
  ⟨3959120,4214256⟩,
  ⟨3959047,4214187⟩,
  ⟨3958974,4214118⟩,
  ⟨3958901,4214049⟩,
  ⟨3958828,4213980⟩,
  ⟨3958755,4213911⟩,
  ⟨3958682,4213843⟩,
  ⟨3958609,4213774⟩,
  ⟨3958537,4213705⟩,
  ⟨3958464,4213636⟩,
  ⟨3958391,4213567⟩
]

theorem screenB564600Block06528_06560 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06528 screenB564600Boundary06560 screenB564600Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6528 screenB564600Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06560_06592 : List CellEndpoint := [
  ⟨3958318,4213498⟩,
  ⟨3958245,4213429⟩,
  ⟨3958172,4213361⟩,
  ⟨3958099,4213292⟩,
  ⟨3958026,4213223⟩,
  ⟨3957953,4213154⟩,
  ⟨3957880,4213085⟩,
  ⟨3957808,4213017⟩,
  ⟨3957735,4212948⟩,
  ⟨3957662,4212879⟩,
  ⟨3957589,4212810⟩,
  ⟨3957516,4212742⟩,
  ⟨3957443,4212673⟩,
  ⟨3957371,4212604⟩,
  ⟨3957298,4212536⟩,
  ⟨3957225,4212467⟩,
  ⟨3957152,4212398⟩,
  ⟨3957080,4212330⟩,
  ⟨3957007,4212261⟩,
  ⟨3956934,4212192⟩,
  ⟨3956861,4212124⟩,
  ⟨3956789,4212055⟩,
  ⟨3956716,4211986⟩,
  ⟨3956643,4211918⟩,
  ⟨3956571,4211849⟩,
  ⟨3956498,4211781⟩,
  ⟨3956425,4211712⟩,
  ⟨3956353,4211643⟩,
  ⟨3956280,4211575⟩,
  ⟨3956207,4211506⟩,
  ⟨3956135,4211438⟩,
  ⟨3956062,4211369⟩
]

theorem screenB564600Block06560_06592 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06560 screenB564600Boundary06592 screenB564600Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6560 screenB564600Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06592_06624 : List CellEndpoint := [
  ⟨3955989,4211301⟩,
  ⟨3955917,4211232⟩,
  ⟨3955844,4211164⟩,
  ⟨3955772,4211095⟩,
  ⟨3955699,4211027⟩,
  ⟨3955626,4210958⟩,
  ⟨3955554,4210890⟩,
  ⟨3955481,4210821⟩,
  ⟨3955409,4210753⟩,
  ⟨3955336,4210684⟩,
  ⟨3955264,4210616⟩,
  ⟨3955191,4210547⟩,
  ⟨3955119,4210479⟩,
  ⟨3955046,4210411⟩,
  ⟨3954974,4210342⟩,
  ⟨3954901,4210274⟩,
  ⟨3954829,4210205⟩,
  ⟨3954757,4210137⟩,
  ⟨3954684,4210069⟩,
  ⟨3954612,4210000⟩,
  ⟨3954539,4209932⟩,
  ⟨3954467,4209864⟩,
  ⟨3954394,4209795⟩,
  ⟨3954322,4209727⟩,
  ⟨3954250,4209659⟩,
  ⟨3954177,4209590⟩,
  ⟨3954105,4209522⟩,
  ⟨3954033,4209454⟩,
  ⟨3953960,4209386⟩,
  ⟨3953888,4209317⟩,
  ⟨3953816,4209249⟩,
  ⟨3953743,4209181⟩
]

theorem screenB564600Block06592_06624 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06592 screenB564600Boundary06624 screenB564600Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6592 screenB564600Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06624_06656 : List CellEndpoint := [
  ⟨3953671,4209113⟩,
  ⟨3953599,4209044⟩,
  ⟨3953527,4208976⟩,
  ⟨3953454,4208908⟩,
  ⟨3953382,4208840⟩,
  ⟨3953310,4208772⟩,
  ⟨3953238,4208703⟩,
  ⟨3953165,4208635⟩,
  ⟨3953093,4208567⟩,
  ⟨3953021,4208499⟩,
  ⟨3952949,4208431⟩,
  ⟨3952876,4208363⟩,
  ⟨3952804,4208294⟩,
  ⟨3952732,4208226⟩,
  ⟨3952660,4208158⟩,
  ⟨3952588,4208090⟩,
  ⟨3952516,4208022⟩,
  ⟨3952444,4207954⟩,
  ⟨3952371,4207886⟩,
  ⟨3952299,4207818⟩,
  ⟨3952227,4207750⟩,
  ⟨3952155,4207682⟩,
  ⟨3952083,4207614⟩,
  ⟨3952011,4207546⟩,
  ⟨3951939,4207478⟩,
  ⟨3951867,4207410⟩,
  ⟨3951795,4207342⟩,
  ⟨3951723,4207274⟩,
  ⟨3951651,4207206⟩,
  ⟨3951579,4207138⟩,
  ⟨3951507,4207070⟩,
  ⟨3951435,4207002⟩
]

theorem screenB564600Block06624_06656 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06624 screenB564600Boundary06656 screenB564600Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6624 screenB564600Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06656_06688 : List CellEndpoint := [
  ⟨3951363,4206934⟩,
  ⟨3951291,4206866⟩,
  ⟨3951219,4206798⟩,
  ⟨3951147,4206730⟩,
  ⟨3951075,4206662⟩,
  ⟨3951003,4206594⟩,
  ⟨3950931,4206527⟩,
  ⟨3950859,4206459⟩,
  ⟨3950787,4206391⟩,
  ⟨3950715,4206323⟩,
  ⟨3950643,4206255⟩,
  ⟨3950571,4206187⟩,
  ⟨3950500,4206119⟩,
  ⟨3950428,4206052⟩,
  ⟨3950356,4205984⟩,
  ⟨3950284,4205916⟩,
  ⟨3950212,4205848⟩,
  ⟨3950140,4205780⟩,
  ⟨3950068,4205713⟩,
  ⟨3949997,4205645⟩,
  ⟨3949925,4205577⟩,
  ⟨3949853,4205509⟩,
  ⟨3949781,4205442⟩,
  ⟨3949709,4205374⟩,
  ⟨3949638,4205306⟩,
  ⟨3949566,4205239⟩,
  ⟨3949494,4205171⟩,
  ⟨3949422,4205103⟩,
  ⟨3949351,4205035⟩,
  ⟨3949279,4204968⟩,
  ⟨3949207,4204900⟩,
  ⟨3949136,4204832⟩
]

theorem screenB564600Block06656_06688 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06656 screenB564600Boundary06688 screenB564600Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6656 screenB564600Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06688_06720 : List CellEndpoint := [
  ⟨3949064,4204765⟩,
  ⟨3948992,4204697⟩,
  ⟨3948921,4204630⟩,
  ⟨3948849,4204562⟩,
  ⟨3948777,4204494⟩,
  ⟨3948706,4204427⟩,
  ⟨3948634,4204359⟩,
  ⟨3948562,4204292⟩,
  ⟨3948491,4204224⟩,
  ⟨3948419,4204156⟩,
  ⟨3948347,4204089⟩,
  ⟨3948276,4204021⟩,
  ⟨3948204,4203954⟩,
  ⟨3948133,4203886⟩,
  ⟨3948061,4203819⟩,
  ⟨3947990,4203751⟩,
  ⟨3947918,4203684⟩,
  ⟨3947847,4203616⟩,
  ⟨3947775,4203549⟩,
  ⟨3947704,4203481⟩,
  ⟨3947632,4203414⟩,
  ⟨3947561,4203346⟩,
  ⟨3947489,4203279⟩,
  ⟨3947418,4203212⟩,
  ⟨3947346,4203144⟩,
  ⟨3947275,4203077⟩,
  ⟨3947203,4203009⟩,
  ⟨3947132,4202942⟩,
  ⟨3947060,4202875⟩,
  ⟨3946989,4202807⟩,
  ⟨3946918,4202740⟩,
  ⟨3946846,4202672⟩
]

theorem screenB564600Block06688_06720 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06688 screenB564600Boundary06720 screenB564600Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6688 screenB564600Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06720_06752 : List CellEndpoint := [
  ⟨3946775,4202605⟩,
  ⟨3946703,4202538⟩,
  ⟨3946632,4202470⟩,
  ⟨3946561,4202403⟩,
  ⟨3946489,4202336⟩,
  ⟨3946418,4202268⟩,
  ⟨3946347,4202201⟩,
  ⟨3946275,4202134⟩,
  ⟨3946204,4202067⟩,
  ⟨3946133,4201999⟩,
  ⟨3946061,4201932⟩,
  ⟨3945990,4201865⟩,
  ⟨3945919,4201798⟩,
  ⟨3945848,4201730⟩,
  ⟨3945776,4201663⟩,
  ⟨3945705,4201596⟩,
  ⟨3945634,4201529⟩,
  ⟨3945563,4201461⟩,
  ⟨3945491,4201394⟩,
  ⟨3945420,4201327⟩,
  ⟨3945349,4201260⟩,
  ⟨3945278,4201193⟩,
  ⟨3945207,4201126⟩,
  ⟨3945135,4201058⟩,
  ⟨3945064,4200991⟩,
  ⟨3944993,4200924⟩,
  ⟨3944922,4200857⟩,
  ⟨3944851,4200790⟩,
  ⟨3944780,4200723⟩,
  ⟨3944709,4200656⟩,
  ⟨3944637,4200589⟩,
  ⟨3944566,4200522⟩
]

theorem screenB564600Block06720_06752 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06720 screenB564600Boundary06752 screenB564600Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6720 screenB564600Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06752_06784 : List CellEndpoint := [
  ⟨3944495,4200455⟩,
  ⟨3944424,4200387⟩,
  ⟨3944353,4200320⟩,
  ⟨3944282,4200253⟩,
  ⟨3944211,4200186⟩,
  ⟨3944140,4200119⟩,
  ⟨3944069,4200052⟩,
  ⟨3943998,4199985⟩,
  ⟨3943927,4199918⟩,
  ⟨3943856,4199851⟩,
  ⟨3943785,4199784⟩,
  ⟨3943714,4199717⟩,
  ⟨3943643,4199650⟩,
  ⟨3943572,4199584⟩,
  ⟨3943501,4199517⟩,
  ⟨3943430,4199450⟩,
  ⟨3943359,4199383⟩,
  ⟨3943288,4199316⟩,
  ⟨3943217,4199249⟩,
  ⟨3943146,4199182⟩,
  ⟨3943075,4199115⟩,
  ⟨3943005,4199048⟩,
  ⟨3942934,4198981⟩,
  ⟨3942863,4198915⟩,
  ⟨3942792,4198848⟩,
  ⟨3942721,4198781⟩,
  ⟨3942650,4198714⟩,
  ⟨3942579,4198647⟩,
  ⟨3942509,4198580⟩,
  ⟨3942438,4198514⟩,
  ⟨3942367,4198447⟩,
  ⟨3942296,4198380⟩
]

theorem screenB564600Block06752_06784 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06752 screenB564600Boundary06784 screenB564600Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6752 screenB564600Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06784_06816 : List CellEndpoint := [
  ⟨3942225,4198313⟩,
  ⟨3942154,4198246⟩,
  ⟨3942084,4198180⟩,
  ⟨3942013,4198113⟩,
  ⟨3941942,4198046⟩,
  ⟨3941871,4197979⟩,
  ⟨3941801,4197913⟩,
  ⟨3941730,4197846⟩,
  ⟨3941659,4197779⟩,
  ⟨3941588,4197713⟩,
  ⟨3941518,4197646⟩,
  ⟨3941447,4197579⟩,
  ⟨3941376,4197513⟩,
  ⟨3941306,4197446⟩,
  ⟨3941235,4197379⟩,
  ⟨3941164,4197313⟩,
  ⟨3941094,4197246⟩,
  ⟨3941023,4197179⟩,
  ⟨3940952,4197113⟩,
  ⟨3940882,4197046⟩,
  ⟨3940811,4196979⟩,
  ⟨3940741,4196913⟩,
  ⟨3940670,4196846⟩,
  ⟨3940599,4196780⟩,
  ⟨3940529,4196713⟩,
  ⟨3940458,4196647⟩,
  ⟨3940388,4196580⟩,
  ⟨3940317,4196513⟩,
  ⟨3940247,4196447⟩,
  ⟨3940176,4196380⟩,
  ⟨3940106,4196314⟩,
  ⟨3940035,4196247⟩
]

theorem screenB564600Block06784_06816 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06784 screenB564600Boundary06816 screenB564600Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6784 screenB564600Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06816_06848 : List CellEndpoint := [
  ⟨3939964,4196181⟩,
  ⟨3939894,4196114⟩,
  ⟨3939824,4196048⟩,
  ⟨3939753,4195981⟩,
  ⟨3939683,4195915⟩,
  ⟨3939612,4195849⟩,
  ⟨3939542,4195782⟩,
  ⟨3939471,4195716⟩,
  ⟨3939401,4195649⟩,
  ⟨3939330,4195583⟩,
  ⟨3939260,4195516⟩,
  ⟨3939190,4195450⟩,
  ⟨3939119,4195384⟩,
  ⟨3939049,4195317⟩,
  ⟨3938978,4195251⟩,
  ⟨3938908,4195185⟩,
  ⟨3938838,4195118⟩,
  ⟨3938767,4195052⟩,
  ⟨3938697,4194985⟩,
  ⟨3938627,4194919⟩,
  ⟨3938556,4194853⟩,
  ⟨3938486,4194787⟩,
  ⟨3938416,4194720⟩,
  ⟨3938345,4194654⟩,
  ⟨3938275,4194588⟩,
  ⟨3938205,4194521⟩,
  ⟨3938135,4194455⟩,
  ⟨3938064,4194389⟩,
  ⟨3937994,4194323⟩,
  ⟨3937924,4194256⟩,
  ⟨3937854,4194190⟩,
  ⟨3937783,4194124⟩
]

theorem screenB564600Block06816_06848 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06816 screenB564600Boundary06848 screenB564600Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6816 screenB564600Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06848_06880 : List CellEndpoint := [
  ⟨3937713,4194058⟩,
  ⟨3937643,4193991⟩,
  ⟨3937573,4193925⟩,
  ⟨3937503,4193859⟩,
  ⟨3937432,4193793⟩,
  ⟨3937362,4193727⟩,
  ⟨3937292,4193661⟩,
  ⟨3937222,4193594⟩,
  ⟨3937152,4193528⟩,
  ⟨3937082,4193462⟩,
  ⟨3937011,4193396⟩,
  ⟨3936941,4193330⟩,
  ⟨3936871,4193264⟩,
  ⟨3936801,4193198⟩,
  ⟨3936731,4193132⟩,
  ⟨3936661,4193065⟩,
  ⟨3936591,4192999⟩,
  ⟨3936521,4192933⟩,
  ⟨3936451,4192867⟩,
  ⟨3936381,4192801⟩,
  ⟨3936311,4192735⟩,
  ⟨3936241,4192669⟩,
  ⟨3936171,4192603⟩,
  ⟨3936101,4192537⟩,
  ⟨3936031,4192471⟩,
  ⟨3935961,4192405⟩,
  ⟨3935891,4192339⟩,
  ⟨3935821,4192273⟩,
  ⟨3935751,4192207⟩,
  ⟨3935681,4192141⟩,
  ⟨3935611,4192075⟩,
  ⟨3935541,4192009⟩
]

theorem screenB564600Block06848_06880 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06848 screenB564600Boundary06880 screenB564600Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6848 screenB564600Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06880_06912 : List CellEndpoint := [
  ⟨3935471,4191943⟩,
  ⟨3935401,4191877⟩,
  ⟨3935331,4191811⟩,
  ⟨3935261,4191746⟩,
  ⟨3935191,4191680⟩,
  ⟨3935122,4191614⟩,
  ⟨3935052,4191548⟩,
  ⟨3934982,4191482⟩,
  ⟨3934912,4191416⟩,
  ⟨3934842,4191350⟩,
  ⟨3934772,4191284⟩,
  ⟨3934702,4191219⟩,
  ⟨3934633,4191153⟩,
  ⟨3934563,4191087⟩,
  ⟨3934493,4191021⟩,
  ⟨3934423,4190955⟩,
  ⟨3934353,4190889⟩,
  ⟨3934284,4190824⟩,
  ⟨3934214,4190758⟩,
  ⟨3934144,4190692⟩,
  ⟨3934074,4190626⟩,
  ⟨3934005,4190561⟩,
  ⟨3933935,4190495⟩,
  ⟨3933865,4190429⟩,
  ⟨3933795,4190363⟩,
  ⟨3933726,4190298⟩,
  ⟨3933656,4190232⟩,
  ⟨3933586,4190166⟩,
  ⟨3933517,4190101⟩,
  ⟨3933447,4190035⟩,
  ⟨3933377,4189969⟩,
  ⟨3933308,4189904⟩
]

theorem screenB564600Block06880_06912 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06880 screenB564600Boundary06912 screenB564600Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6880 screenB564600Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06912_06944 : List CellEndpoint := [
  ⟨3933238,4189838⟩,
  ⟨3933168,4189772⟩,
  ⟨3933099,4189707⟩,
  ⟨3933029,4189641⟩,
  ⟨3932959,4189575⟩,
  ⟨3932890,4189510⟩,
  ⟨3932820,4189444⟩,
  ⟨3932751,4189378⟩,
  ⟨3932681,4189313⟩,
  ⟨3932612,4189247⟩,
  ⟨3932542,4189182⟩,
  ⟨3932472,4189116⟩,
  ⟨3932403,4189051⟩,
  ⟨3932333,4188985⟩,
  ⟨3932264,4188919⟩,
  ⟨3932194,4188854⟩,
  ⟨3932125,4188788⟩,
  ⟨3932055,4188723⟩,
  ⟨3931986,4188657⟩,
  ⟨3931916,4188592⟩,
  ⟨3931847,4188526⟩,
  ⟨3931777,4188461⟩,
  ⟨3931708,4188395⟩,
  ⟨3931639,4188330⟩,
  ⟨3931569,4188264⟩,
  ⟨3931500,4188199⟩,
  ⟨3931430,4188134⟩,
  ⟨3931361,4188068⟩,
  ⟨3931291,4188003⟩,
  ⟨3931222,4187937⟩,
  ⟨3931153,4187872⟩,
  ⟨3931083,4187807⟩
]

theorem screenB564600Block06912_06944 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06912 screenB564600Boundary06944 screenB564600Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6912 screenB564600Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06944_06976 : List CellEndpoint := [
  ⟨3931014,4187741⟩,
  ⟨3930945,4187676⟩,
  ⟨3930875,4187610⟩,
  ⟨3930806,4187545⟩,
  ⟨3930737,4187480⟩,
  ⟨3930667,4187414⟩,
  ⟨3930598,4187349⟩,
  ⟨3930529,4187284⟩,
  ⟨3930459,4187218⟩,
  ⟨3930390,4187153⟩,
  ⟨3930321,4187088⟩,
  ⟨3930252,4187022⟩,
  ⟨3930182,4186957⟩,
  ⟨3930113,4186892⟩,
  ⟨3930044,4186827⟩,
  ⟨3929975,4186761⟩,
  ⟨3929905,4186696⟩,
  ⟨3929836,4186631⟩,
  ⟨3929767,4186566⟩,
  ⟨3929698,4186500⟩,
  ⟨3929629,4186435⟩,
  ⟨3929559,4186370⟩,
  ⟨3929490,4186305⟩,
  ⟨3929421,4186239⟩,
  ⟨3929352,4186174⟩,
  ⟨3929283,4186109⟩,
  ⟨3929214,4186044⟩,
  ⟨3929144,4185979⟩,
  ⟨3929075,4185914⟩,
  ⟨3929006,4185848⟩,
  ⟨3928937,4185783⟩,
  ⟨3928868,4185718⟩
]

theorem screenB564600Block06944_06976 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06944 screenB564600Boundary06976 screenB564600Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6944 screenB564600Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06976_07008 : List CellEndpoint := [
  ⟨3928799,4185653⟩,
  ⟨3928730,4185588⟩,
  ⟨3928661,4185523⟩,
  ⟨3928592,4185458⟩,
  ⟨3928523,4185393⟩,
  ⟨3928454,4185328⟩,
  ⟨3928385,4185263⟩,
  ⟨3928316,4185198⟩,
  ⟨3928247,4185132⟩,
  ⟨3928178,4185067⟩,
  ⟨3928109,4185002⟩,
  ⟨3928040,4184937⟩,
  ⟨3927971,4184872⟩,
  ⟨3927902,4184807⟩,
  ⟨3927833,4184742⟩,
  ⟨3927764,4184677⟩,
  ⟨3927695,4184612⟩,
  ⟨3927626,4184547⟩,
  ⟨3927557,4184482⟩,
  ⟨3927488,4184417⟩,
  ⟨3927419,4184352⟩,
  ⟨3927350,4184288⟩,
  ⟨3927281,4184223⟩,
  ⟨3927212,4184158⟩,
  ⟨3927144,4184093⟩,
  ⟨3927075,4184028⟩,
  ⟨3927006,4183963⟩,
  ⟨3926937,4183898⟩,
  ⟨3926868,4183833⟩,
  ⟨3926799,4183768⟩,
  ⟨3926730,4183703⟩,
  ⟨3926662,4183639⟩
]

theorem screenB564600Block06976_07008 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06976 screenB564600Boundary07008 screenB564600Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 6976 screenB564600Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07008_07040 : List CellEndpoint := [
  ⟨3926593,4183574⟩,
  ⟨3926524,4183509⟩,
  ⟨3926455,4183444⟩,
  ⟨3926386,4183379⟩,
  ⟨3926318,4183314⟩,
  ⟨3926249,4183250⟩,
  ⟨3926180,4183185⟩,
  ⟨3926111,4183120⟩,
  ⟨3926043,4183055⟩,
  ⟨3925974,4182990⟩,
  ⟨3925905,4182926⟩,
  ⟨3925836,4182861⟩,
  ⟨3925768,4182796⟩,
  ⟨3925699,4182731⟩,
  ⟨3925630,4182667⟩,
  ⟨3925562,4182602⟩,
  ⟨3925493,4182537⟩,
  ⟨3925424,4182472⟩,
  ⟨3925356,4182408⟩,
  ⟨3925287,4182343⟩,
  ⟨3925218,4182278⟩,
  ⟨3925150,4182214⟩,
  ⟨3925081,4182149⟩,
  ⟨3925013,4182084⟩,
  ⟨3924944,4182020⟩,
  ⟨3924875,4181955⟩,
  ⟨3924807,4181890⟩,
  ⟨3924738,4181826⟩,
  ⟨3924670,4181761⟩,
  ⟨3924601,4181697⟩,
  ⟨3924532,4181632⟩,
  ⟨3924464,4181567⟩
]

theorem screenB564600Block07008_07040 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07008 screenB564600Boundary07040 screenB564600Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7008 screenB564600Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07040_07072 : List CellEndpoint := [
  ⟨3924395,4181503⟩,
  ⟨3924327,4181438⟩,
  ⟨3924258,4181374⟩,
  ⟨3924190,4181309⟩,
  ⟨3924121,4181245⟩,
  ⟨3924053,4181180⟩,
  ⟨3923984,4181115⟩,
  ⟨3923916,4181051⟩,
  ⟨3923847,4180986⟩,
  ⟨3923779,4180922⟩,
  ⟨3923710,4180857⟩,
  ⟨3923642,4180793⟩,
  ⟨3923574,4180728⟩,
  ⟨3923505,4180664⟩,
  ⟨3923437,4180600⟩,
  ⟨3923368,4180535⟩,
  ⟨3923300,4180471⟩,
  ⟨3923232,4180406⟩,
  ⟨3923163,4180342⟩,
  ⟨3923095,4180277⟩,
  ⟨3923026,4180213⟩,
  ⟨3922958,4180148⟩,
  ⟨3922890,4180084⟩,
  ⟨3922821,4180020⟩,
  ⟨3922753,4179955⟩,
  ⟨3922685,4179891⟩,
  ⟨3922616,4179826⟩,
  ⟨3922548,4179762⟩,
  ⟨3922480,4179698⟩,
  ⟨3922412,4179633⟩,
  ⟨3922343,4179569⟩,
  ⟨3922275,4179505⟩
]

theorem screenB564600Block07040_07072 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07040 screenB564600Boundary07072 screenB564600Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7040 screenB564600Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07072_07104 : List CellEndpoint := [
  ⟨3922207,4179440⟩,
  ⟨3922138,4179376⟩,
  ⟨3922070,4179312⟩,
  ⟨3922002,4179248⟩,
  ⟨3921934,4179183⟩,
  ⟨3921866,4179119⟩,
  ⟨3921797,4179055⟩,
  ⟨3921729,4178990⟩,
  ⟨3921661,4178926⟩,
  ⟨3921593,4178862⟩,
  ⟨3921525,4178798⟩,
  ⟨3921456,4178733⟩,
  ⟨3921388,4178669⟩,
  ⟨3921320,4178605⟩,
  ⟨3921252,4178541⟩,
  ⟨3921184,4178477⟩,
  ⟨3921116,4178412⟩,
  ⟨3921048,4178348⟩,
  ⟨3920979,4178284⟩,
  ⟨3920911,4178220⟩,
  ⟨3920843,4178156⟩,
  ⟨3920775,4178092⟩,
  ⟨3920707,4178027⟩,
  ⟨3920639,4177963⟩,
  ⟨3920571,4177899⟩,
  ⟨3920503,4177835⟩,
  ⟨3920435,4177771⟩,
  ⟨3920367,4177707⟩,
  ⟨3920299,4177643⟩,
  ⟨3920231,4177579⟩,
  ⟨3920163,4177515⟩,
  ⟨3920095,4177450⟩
]

theorem screenB564600Block07072_07104 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07072 screenB564600Boundary07104 screenB564600Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7072 screenB564600Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07104_07136 : List CellEndpoint := [
  ⟨3920027,4177386⟩,
  ⟨3919959,4177322⟩,
  ⟨3919891,4177258⟩,
  ⟨3919823,4177194⟩,
  ⟨3919755,4177130⟩,
  ⟨3919687,4177066⟩,
  ⟨3919619,4177002⟩,
  ⟨3919551,4176938⟩,
  ⟨3919483,4176874⟩,
  ⟨3919415,4176810⟩,
  ⟨3919347,4176746⟩,
  ⟨3919279,4176682⟩,
  ⟨3919211,4176618⟩,
  ⟨3919144,4176554⟩,
  ⟨3919076,4176490⟩,
  ⟨3919008,4176426⟩,
  ⟨3918940,4176363⟩,
  ⟨3918872,4176299⟩,
  ⟨3918804,4176235⟩,
  ⟨3918736,4176171⟩,
  ⟨3918669,4176107⟩,
  ⟨3918601,4176043⟩,
  ⟨3918533,4175979⟩,
  ⟨3918465,4175915⟩,
  ⟨3918397,4175851⟩,
  ⟨3918330,4175788⟩,
  ⟨3918262,4175724⟩,
  ⟨3918194,4175660⟩,
  ⟨3918126,4175596⟩,
  ⟨3918059,4175532⟩,
  ⟨3917991,4175468⟩,
  ⟨3917923,4175405⟩
]

theorem screenB564600Block07104_07136 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07104 screenB564600Boundary07136 screenB564600Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7104 screenB564600Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows07136_07168 : List CellEndpoint := [
  ⟨3917855,4175341⟩,
  ⟨3917788,4175277⟩,
  ⟨3917720,4175213⟩,
  ⟨3917652,4175149⟩,
  ⟨3917584,4175086⟩,
  ⟨3917517,4175022⟩,
  ⟨3917449,4174958⟩,
  ⟨3917381,4174894⟩,
  ⟨3917314,4174831⟩,
  ⟨3917246,4174767⟩,
  ⟨3917178,4174703⟩,
  ⟨3917111,4174639⟩,
  ⟨3917043,4174576⟩,
  ⟨3916976,4174512⟩,
  ⟨3916908,4174448⟩,
  ⟨3916840,4174385⟩,
  ⟨3916773,4174321⟩,
  ⟨3916705,4174257⟩,
  ⟨3916638,4174194⟩,
  ⟨3916570,4174130⟩,
  ⟨3916502,4174066⟩,
  ⟨3916435,4174003⟩,
  ⟨3916367,4173939⟩,
  ⟨3916300,4173875⟩,
  ⟨3916232,4173812⟩,
  ⟨3916165,4173748⟩,
  ⟨3916097,4173685⟩,
  ⟨3916030,4173621⟩,
  ⟨3915962,4173558⟩,
  ⟨3915895,4173494⟩,
  ⟨3915827,4173430⟩,
  ⟨3915760,4173367⟩
]

theorem screenB564600Block07136_07168 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07136 screenB564600Boundary07168 screenB564600Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 7136 screenB564600Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows06144_06208 : List CellEndpoint := screenB564600Rows06144_06176++screenB564600Rows06176_06208
theorem screenB564600Block06144_06208 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06144 screenB564600Boundary06208 screenB564600Rows06144_06208 :=
  screenB564600Block06144_06176.append screenB564600Block06176_06208

def screenB564600Rows06208_06272 : List CellEndpoint := screenB564600Rows06208_06240++screenB564600Rows06240_06272
theorem screenB564600Block06208_06272 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06208 screenB564600Boundary06272 screenB564600Rows06208_06272 :=
  screenB564600Block06208_06240.append screenB564600Block06240_06272

def screenB564600Rows06144_06272 : List CellEndpoint := screenB564600Rows06144_06208++screenB564600Rows06208_06272
theorem screenB564600Block06144_06272 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06144 screenB564600Boundary06272 screenB564600Rows06144_06272 :=
  screenB564600Block06144_06208.append screenB564600Block06208_06272

def screenB564600Rows06272_06336 : List CellEndpoint := screenB564600Rows06272_06304++screenB564600Rows06304_06336
theorem screenB564600Block06272_06336 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06272 screenB564600Boundary06336 screenB564600Rows06272_06336 :=
  screenB564600Block06272_06304.append screenB564600Block06304_06336

def screenB564600Rows06336_06400 : List CellEndpoint := screenB564600Rows06336_06368++screenB564600Rows06368_06400
theorem screenB564600Block06336_06400 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06336 screenB564600Boundary06400 screenB564600Rows06336_06400 :=
  screenB564600Block06336_06368.append screenB564600Block06368_06400

def screenB564600Rows06272_06400 : List CellEndpoint := screenB564600Rows06272_06336++screenB564600Rows06336_06400
theorem screenB564600Block06272_06400 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06272 screenB564600Boundary06400 screenB564600Rows06272_06400 :=
  screenB564600Block06272_06336.append screenB564600Block06336_06400

def screenB564600Rows06144_06400 : List CellEndpoint := screenB564600Rows06144_06272++screenB564600Rows06272_06400
theorem screenB564600Block06144_06400 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06144 screenB564600Boundary06400 screenB564600Rows06144_06400 :=
  screenB564600Block06144_06272.append screenB564600Block06272_06400

def screenB564600Rows06400_06464 : List CellEndpoint := screenB564600Rows06400_06432++screenB564600Rows06432_06464
theorem screenB564600Block06400_06464 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06400 screenB564600Boundary06464 screenB564600Rows06400_06464 :=
  screenB564600Block06400_06432.append screenB564600Block06432_06464

def screenB564600Rows06464_06528 : List CellEndpoint := screenB564600Rows06464_06496++screenB564600Rows06496_06528
theorem screenB564600Block06464_06528 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06464 screenB564600Boundary06528 screenB564600Rows06464_06528 :=
  screenB564600Block06464_06496.append screenB564600Block06496_06528

def screenB564600Rows06400_06528 : List CellEndpoint := screenB564600Rows06400_06464++screenB564600Rows06464_06528
theorem screenB564600Block06400_06528 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06400 screenB564600Boundary06528 screenB564600Rows06400_06528 :=
  screenB564600Block06400_06464.append screenB564600Block06464_06528

def screenB564600Rows06528_06592 : List CellEndpoint := screenB564600Rows06528_06560++screenB564600Rows06560_06592
theorem screenB564600Block06528_06592 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06528 screenB564600Boundary06592 screenB564600Rows06528_06592 :=
  screenB564600Block06528_06560.append screenB564600Block06560_06592

def screenB564600Rows06592_06656 : List CellEndpoint := screenB564600Rows06592_06624++screenB564600Rows06624_06656
theorem screenB564600Block06592_06656 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06592 screenB564600Boundary06656 screenB564600Rows06592_06656 :=
  screenB564600Block06592_06624.append screenB564600Block06624_06656

def screenB564600Rows06528_06656 : List CellEndpoint := screenB564600Rows06528_06592++screenB564600Rows06592_06656
theorem screenB564600Block06528_06656 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06528 screenB564600Boundary06656 screenB564600Rows06528_06656 :=
  screenB564600Block06528_06592.append screenB564600Block06592_06656

def screenB564600Rows06400_06656 : List CellEndpoint := screenB564600Rows06400_06528++screenB564600Rows06528_06656
theorem screenB564600Block06400_06656 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06400 screenB564600Boundary06656 screenB564600Rows06400_06656 :=
  screenB564600Block06400_06528.append screenB564600Block06528_06656

def screenB564600Rows06144_06656 : List CellEndpoint := screenB564600Rows06144_06400++screenB564600Rows06400_06656
theorem screenB564600Block06144_06656 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06144 screenB564600Boundary06656 screenB564600Rows06144_06656 :=
  screenB564600Block06144_06400.append screenB564600Block06400_06656

def screenB564600Rows06656_06720 : List CellEndpoint := screenB564600Rows06656_06688++screenB564600Rows06688_06720
theorem screenB564600Block06656_06720 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06656 screenB564600Boundary06720 screenB564600Rows06656_06720 :=
  screenB564600Block06656_06688.append screenB564600Block06688_06720

def screenB564600Rows06720_06784 : List CellEndpoint := screenB564600Rows06720_06752++screenB564600Rows06752_06784
theorem screenB564600Block06720_06784 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06720 screenB564600Boundary06784 screenB564600Rows06720_06784 :=
  screenB564600Block06720_06752.append screenB564600Block06752_06784

def screenB564600Rows06656_06784 : List CellEndpoint := screenB564600Rows06656_06720++screenB564600Rows06720_06784
theorem screenB564600Block06656_06784 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06656 screenB564600Boundary06784 screenB564600Rows06656_06784 :=
  screenB564600Block06656_06720.append screenB564600Block06720_06784

def screenB564600Rows06784_06848 : List CellEndpoint := screenB564600Rows06784_06816++screenB564600Rows06816_06848
theorem screenB564600Block06784_06848 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06784 screenB564600Boundary06848 screenB564600Rows06784_06848 :=
  screenB564600Block06784_06816.append screenB564600Block06816_06848

def screenB564600Rows06848_06912 : List CellEndpoint := screenB564600Rows06848_06880++screenB564600Rows06880_06912
theorem screenB564600Block06848_06912 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06848 screenB564600Boundary06912 screenB564600Rows06848_06912 :=
  screenB564600Block06848_06880.append screenB564600Block06880_06912

def screenB564600Rows06784_06912 : List CellEndpoint := screenB564600Rows06784_06848++screenB564600Rows06848_06912
theorem screenB564600Block06784_06912 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06784 screenB564600Boundary06912 screenB564600Rows06784_06912 :=
  screenB564600Block06784_06848.append screenB564600Block06848_06912

def screenB564600Rows06656_06912 : List CellEndpoint := screenB564600Rows06656_06784++screenB564600Rows06784_06912
theorem screenB564600Block06656_06912 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06656 screenB564600Boundary06912 screenB564600Rows06656_06912 :=
  screenB564600Block06656_06784.append screenB564600Block06784_06912

def screenB564600Rows06912_06976 : List CellEndpoint := screenB564600Rows06912_06944++screenB564600Rows06944_06976
theorem screenB564600Block06912_06976 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06912 screenB564600Boundary06976 screenB564600Rows06912_06976 :=
  screenB564600Block06912_06944.append screenB564600Block06944_06976

def screenB564600Rows06976_07040 : List CellEndpoint := screenB564600Rows06976_07008++screenB564600Rows07008_07040
theorem screenB564600Block06976_07040 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06976 screenB564600Boundary07040 screenB564600Rows06976_07040 :=
  screenB564600Block06976_07008.append screenB564600Block07008_07040

def screenB564600Rows06912_07040 : List CellEndpoint := screenB564600Rows06912_06976++screenB564600Rows06976_07040
theorem screenB564600Block06912_07040 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06912 screenB564600Boundary07040 screenB564600Rows06912_07040 :=
  screenB564600Block06912_06976.append screenB564600Block06976_07040

def screenB564600Rows07040_07104 : List CellEndpoint := screenB564600Rows07040_07072++screenB564600Rows07072_07104
theorem screenB564600Block07040_07104 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07040 screenB564600Boundary07104 screenB564600Rows07040_07104 :=
  screenB564600Block07040_07072.append screenB564600Block07072_07104

def screenB564600Rows07104_07168 : List CellEndpoint := screenB564600Rows07104_07136++screenB564600Rows07136_07168
theorem screenB564600Block07104_07168 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07104 screenB564600Boundary07168 screenB564600Rows07104_07168 :=
  screenB564600Block07104_07136.append screenB564600Block07136_07168

def screenB564600Rows07040_07168 : List CellEndpoint := screenB564600Rows07040_07104++screenB564600Rows07104_07168
theorem screenB564600Block07040_07168 : GridCertificateBlock screenB564600Parameters screenB564600Boundary07040 screenB564600Boundary07168 screenB564600Rows07040_07168 :=
  screenB564600Block07040_07104.append screenB564600Block07104_07168

def screenB564600Rows06912_07168 : List CellEndpoint := screenB564600Rows06912_07040++screenB564600Rows07040_07168
theorem screenB564600Block06912_07168 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06912 screenB564600Boundary07168 screenB564600Rows06912_07168 :=
  screenB564600Block06912_07040.append screenB564600Block07040_07168

def screenB564600Rows06656_07168 : List CellEndpoint := screenB564600Rows06656_06912++screenB564600Rows06912_07168
theorem screenB564600Block06656_07168 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06656 screenB564600Boundary07168 screenB564600Rows06656_07168 :=
  screenB564600Block06656_06912.append screenB564600Block06912_07168

def screenB564600Rows06144_07168 : List CellEndpoint := screenB564600Rows06144_06656++screenB564600Rows06656_07168
theorem screenB564600Block06144_07168 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06144 screenB564600Boundary07168 screenB564600Rows06144_07168 :=
  screenB564600Block06144_06656.append screenB564600Block06656_07168

end V8.RealModel.ScreenGrid
