import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows06144_06176 : List CellEndpoint := [
  ⟨3869100,4129259⟩,
  ⟨3869021,4129184⟩,
  ⟨3868941,4129110⟩,
  ⟨3868862,4129035⟩,
  ⟨3868782,4128960⟩,
  ⟨3868703,4128885⟩,
  ⟨3868624,4128810⟩,
  ⟨3868544,4128736⟩,
  ⟨3868465,4128661⟩,
  ⟨3868386,4128586⟩,
  ⟨3868306,4128511⟩,
  ⟨3868227,4128436⟩,
  ⟨3868148,4128362⟩,
  ⟨3868069,4128287⟩,
  ⟨3867989,4128212⟩,
  ⟨3867910,4128138⟩,
  ⟨3867831,4128063⟩,
  ⟨3867752,4127988⟩,
  ⟨3867672,4127914⟩,
  ⟨3867593,4127839⟩,
  ⟨3867514,4127764⟩,
  ⟨3867435,4127690⟩,
  ⟨3867355,4127615⟩,
  ⟨3867276,4127541⟩,
  ⟨3867197,4127466⟩,
  ⟨3867118,4127391⟩,
  ⟨3867039,4127317⟩,
  ⟨3866960,4127242⟩,
  ⟨3866881,4127168⟩,
  ⟨3866802,4127093⟩,
  ⟨3866722,4127019⟩,
  ⟨3866643,4126944⟩
]

theorem screenA353500Block06144_06176 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06144 screenA353500Boundary06176 screenA353500Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6144 screenA353500Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06176_06208 : List CellEndpoint := [
  ⟨3866564,4126870⟩,
  ⟨3866485,4126795⟩,
  ⟨3866406,4126721⟩,
  ⟨3866327,4126646⟩,
  ⟨3866248,4126572⟩,
  ⟨3866169,4126497⟩,
  ⟨3866090,4126423⟩,
  ⟨3866011,4126348⟩,
  ⟨3865932,4126274⟩,
  ⟨3865853,4126200⟩,
  ⟨3865774,4126125⟩,
  ⟨3865695,4126051⟩,
  ⟨3865616,4125976⟩,
  ⟨3865537,4125902⟩,
  ⟨3865459,4125828⟩,
  ⟨3865380,4125753⟩,
  ⟨3865301,4125679⟩,
  ⟨3865222,4125605⟩,
  ⟨3865143,4125530⟩,
  ⟨3865064,4125456⟩,
  ⟨3864985,4125382⟩,
  ⟨3864907,4125307⟩,
  ⟨3864828,4125233⟩,
  ⟨3864749,4125159⟩,
  ⟨3864670,4125085⟩,
  ⟨3864591,4125010⟩,
  ⟨3864513,4124936⟩,
  ⟨3864434,4124862⟩,
  ⟨3864355,4124788⟩,
  ⟨3864276,4124714⟩,
  ⟨3864198,4124639⟩,
  ⟨3864119,4124565⟩
]

theorem screenA353500Block06176_06208 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06176 screenA353500Boundary06208 screenA353500Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6176 screenA353500Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06208_06240 : List CellEndpoint := [
  ⟨3864040,4124491⟩,
  ⟨3863961,4124417⟩,
  ⟨3863883,4124343⟩,
  ⟨3863804,4124269⟩,
  ⟨3863725,4124195⟩,
  ⟨3863647,4124120⟩,
  ⟨3863568,4124046⟩,
  ⟨3863489,4123972⟩,
  ⟨3863411,4123898⟩,
  ⟨3863332,4123824⟩,
  ⟨3863254,4123750⟩,
  ⟨3863175,4123676⟩,
  ⟨3863096,4123602⟩,
  ⟨3863018,4123528⟩,
  ⟨3862939,4123454⟩,
  ⟨3862861,4123380⟩,
  ⟨3862782,4123306⟩,
  ⟨3862704,4123232⟩,
  ⟨3862625,4123158⟩,
  ⟨3862547,4123084⟩,
  ⟨3862468,4123010⟩,
  ⟨3862390,4122936⟩,
  ⟨3862311,4122862⟩,
  ⟨3862233,4122788⟩,
  ⟨3862154,4122714⟩,
  ⟨3862076,4122641⟩,
  ⟨3861998,4122567⟩,
  ⟨3861919,4122493⟩,
  ⟨3861841,4122419⟩,
  ⟨3861762,4122345⟩,
  ⟨3861684,4122271⟩,
  ⟨3861606,4122197⟩
]

theorem screenA353500Block06208_06240 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06208 screenA353500Boundary06240 screenA353500Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6208 screenA353500Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06240_06272 : List CellEndpoint := [
  ⟨3861527,4122124⟩,
  ⟨3861449,4122050⟩,
  ⟨3861371,4121976⟩,
  ⟨3861292,4121902⟩,
  ⟨3861214,4121828⟩,
  ⟨3861136,4121755⟩,
  ⟨3861057,4121681⟩,
  ⟨3860979,4121607⟩,
  ⟨3860901,4121533⟩,
  ⟨3860823,4121460⟩,
  ⟨3860744,4121386⟩,
  ⟨3860666,4121312⟩,
  ⟨3860588,4121239⟩,
  ⟨3860510,4121165⟩,
  ⟨3860432,4121091⟩,
  ⟨3860353,4121018⟩,
  ⟨3860275,4120944⟩,
  ⟨3860197,4120870⟩,
  ⟨3860119,4120797⟩,
  ⟨3860041,4120723⟩,
  ⟨3859963,4120649⟩,
  ⟨3859884,4120576⟩,
  ⟨3859806,4120502⟩,
  ⟨3859728,4120429⟩,
  ⟨3859650,4120355⟩,
  ⟨3859572,4120282⟩,
  ⟨3859494,4120208⟩,
  ⟨3859416,4120134⟩,
  ⟨3859338,4120061⟩,
  ⟨3859260,4119987⟩,
  ⟨3859182,4119914⟩,
  ⟨3859104,4119840⟩
]

theorem screenA353500Block06240_06272 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06240 screenA353500Boundary06272 screenA353500Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6240 screenA353500Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06272_06304 : List CellEndpoint := [
  ⟨3859026,4119767⟩,
  ⟨3858948,4119693⟩,
  ⟨3858870,4119620⟩,
  ⟨3858792,4119547⟩,
  ⟨3858714,4119473⟩,
  ⟨3858636,4119400⟩,
  ⟨3858558,4119326⟩,
  ⟨3858480,4119253⟩,
  ⟨3858402,4119179⟩,
  ⟨3858324,4119106⟩,
  ⟨3858246,4119033⟩,
  ⟨3858169,4118959⟩,
  ⟨3858091,4118886⟩,
  ⟨3858013,4118813⟩,
  ⟨3857935,4118739⟩,
  ⟨3857857,4118666⟩,
  ⟨3857779,4118593⟩,
  ⟨3857702,4118519⟩,
  ⟨3857624,4118446⟩,
  ⟨3857546,4118373⟩,
  ⟨3857468,4118300⟩,
  ⟨3857390,4118226⟩,
  ⟨3857313,4118153⟩,
  ⟨3857235,4118080⟩,
  ⟨3857157,4118007⟩,
  ⟨3857079,4117933⟩,
  ⟨3857002,4117860⟩,
  ⟨3856924,4117787⟩,
  ⟨3856846,4117714⟩,
  ⟨3856769,4117641⟩,
  ⟨3856691,4117567⟩,
  ⟨3856613,4117494⟩
]

theorem screenA353500Block06272_06304 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06272 screenA353500Boundary06304 screenA353500Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6272 screenA353500Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06304_06336 : List CellEndpoint := [
  ⟨3856536,4117421⟩,
  ⟨3856458,4117348⟩,
  ⟨3856380,4117275⟩,
  ⟨3856303,4117202⟩,
  ⟨3856225,4117129⟩,
  ⟨3856147,4117056⟩,
  ⟨3856070,4116982⟩,
  ⟨3855992,4116909⟩,
  ⟨3855915,4116836⟩,
  ⟨3855837,4116763⟩,
  ⟨3855760,4116690⟩,
  ⟨3855682,4116617⟩,
  ⟨3855605,4116544⟩,
  ⟨3855527,4116471⟩,
  ⟨3855450,4116398⟩,
  ⟨3855372,4116325⟩,
  ⟨3855295,4116252⟩,
  ⟨3855217,4116179⟩,
  ⟨3855140,4116106⟩,
  ⟨3855062,4116033⟩,
  ⟨3854985,4115960⟩,
  ⟨3854907,4115887⟩,
  ⟨3854830,4115815⟩,
  ⟨3854753,4115742⟩,
  ⟨3854675,4115669⟩,
  ⟨3854598,4115596⟩,
  ⟨3854520,4115523⟩,
  ⟨3854443,4115450⟩,
  ⟨3854366,4115377⟩,
  ⟨3854288,4115304⟩,
  ⟨3854211,4115232⟩,
  ⟨3854134,4115159⟩
]

theorem screenA353500Block06304_06336 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06304 screenA353500Boundary06336 screenA353500Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6304 screenA353500Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06336_06368 : List CellEndpoint := [
  ⟨3854056,4115086⟩,
  ⟨3853979,4115013⟩,
  ⟨3853902,4114940⟩,
  ⟨3853825,4114868⟩,
  ⟨3853747,4114795⟩,
  ⟨3853670,4114722⟩,
  ⟨3853593,4114649⟩,
  ⟨3853516,4114576⟩,
  ⟨3853438,4114504⟩,
  ⟨3853361,4114431⟩,
  ⟨3853284,4114358⟩,
  ⟨3853207,4114286⟩,
  ⟨3853130,4114213⟩,
  ⟨3853052,4114140⟩,
  ⟨3852975,4114068⟩,
  ⟨3852898,4113995⟩,
  ⟨3852821,4113922⟩,
  ⟨3852744,4113850⟩,
  ⟨3852667,4113777⟩,
  ⟨3852590,4113704⟩,
  ⟨3852512,4113632⟩,
  ⟨3852435,4113559⟩,
  ⟨3852358,4113487⟩,
  ⟨3852281,4113414⟩,
  ⟨3852204,4113341⟩,
  ⟨3852127,4113269⟩,
  ⟨3852050,4113196⟩,
  ⟨3851973,4113124⟩,
  ⟨3851896,4113051⟩,
  ⟨3851819,4112979⟩,
  ⟨3851742,4112906⟩,
  ⟨3851665,4112834⟩
]

theorem screenA353500Block06336_06368 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06336 screenA353500Boundary06368 screenA353500Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6336 screenA353500Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06368_06400 : List CellEndpoint := [
  ⟨3851588,4112761⟩,
  ⟨3851511,4112689⟩,
  ⟨3851434,4112616⟩,
  ⟨3851357,4112544⟩,
  ⟨3851280,4112471⟩,
  ⟨3851204,4112399⟩,
  ⟨3851127,4112327⟩,
  ⟨3851050,4112254⟩,
  ⟨3850973,4112182⟩,
  ⟨3850896,4112109⟩,
  ⟨3850819,4112037⟩,
  ⟨3850742,4111965⟩,
  ⟨3850665,4111892⟩,
  ⟨3850589,4111820⟩,
  ⟨3850512,4111748⟩,
  ⟨3850435,4111675⟩,
  ⟨3850358,4111603⟩,
  ⟨3850281,4111531⟩,
  ⟨3850205,4111458⟩,
  ⟨3850128,4111386⟩,
  ⟨3850051,4111314⟩,
  ⟨3849974,4111241⟩,
  ⟨3849898,4111169⟩,
  ⟨3849821,4111097⟩,
  ⟨3849744,4111025⟩,
  ⟨3849667,4110952⟩,
  ⟨3849591,4110880⟩,
  ⟨3849514,4110808⟩,
  ⟨3849437,4110736⟩,
  ⟨3849361,4110664⟩,
  ⟨3849284,4110591⟩,
  ⟨3849208,4110519⟩
]

theorem screenA353500Block06368_06400 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06368 screenA353500Boundary06400 screenA353500Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6368 screenA353500Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06400_06432 : List CellEndpoint := [
  ⟨3849131,4110447⟩,
  ⟨3849054,4110375⟩,
  ⟨3848978,4110303⟩,
  ⟨3848901,4110231⟩,
  ⟨3848824,4110159⟩,
  ⟨3848748,4110087⟩,
  ⟨3848671,4110014⟩,
  ⟨3848595,4109942⟩,
  ⟨3848518,4109870⟩,
  ⟨3848442,4109798⟩,
  ⟨3848365,4109726⟩,
  ⟨3848289,4109654⟩,
  ⟨3848212,4109582⟩,
  ⟨3848136,4109510⟩,
  ⟨3848059,4109438⟩,
  ⟨3847983,4109366⟩,
  ⟨3847906,4109294⟩,
  ⟨3847830,4109222⟩,
  ⟨3847753,4109150⟩,
  ⟨3847677,4109078⟩,
  ⟨3847600,4109006⟩,
  ⟨3847524,4108934⟩,
  ⟨3847448,4108862⟩,
  ⟨3847371,4108790⟩,
  ⟨3847295,4108718⟩,
  ⟨3847219,4108646⟩,
  ⟨3847142,4108575⟩,
  ⟨3847066,4108503⟩,
  ⟨3846990,4108431⟩,
  ⟨3846913,4108359⟩,
  ⟨3846837,4108287⟩,
  ⟨3846761,4108215⟩
]

theorem screenA353500Block06400_06432 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06400 screenA353500Boundary06432 screenA353500Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6400 screenA353500Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06432_06464 : List CellEndpoint := [
  ⟨3846684,4108143⟩,
  ⟨3846608,4108072⟩,
  ⟨3846532,4108000⟩,
  ⟨3846455,4107928⟩,
  ⟨3846379,4107856⟩,
  ⟨3846303,4107784⟩,
  ⟨3846227,4107713⟩,
  ⟨3846151,4107641⟩,
  ⟨3846074,4107569⟩,
  ⟨3845998,4107497⟩,
  ⟨3845922,4107426⟩,
  ⟨3845846,4107354⟩,
  ⟨3845770,4107282⟩,
  ⟨3845693,4107210⟩,
  ⟨3845617,4107139⟩,
  ⟨3845541,4107067⟩,
  ⟨3845465,4106995⟩,
  ⟨3845389,4106924⟩,
  ⟨3845313,4106852⟩,
  ⟨3845237,4106780⟩,
  ⟨3845161,4106709⟩,
  ⟨3845085,4106637⟩,
  ⟨3845008,4106566⟩,
  ⟨3844932,4106494⟩,
  ⟨3844856,4106422⟩,
  ⟨3844780,4106351⟩,
  ⟨3844704,4106279⟩,
  ⟨3844628,4106208⟩,
  ⟨3844552,4106136⟩,
  ⟨3844476,4106064⟩,
  ⟨3844400,4105993⟩,
  ⟨3844324,4105921⟩
]

theorem screenA353500Block06432_06464 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06432 screenA353500Boundary06464 screenA353500Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6432 screenA353500Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06464_06496 : List CellEndpoint := [
  ⟨3844248,4105850⟩,
  ⟨3844172,4105778⟩,
  ⟨3844097,4105707⟩,
  ⟨3844021,4105635⟩,
  ⟨3843945,4105564⟩,
  ⟨3843869,4105492⟩,
  ⟨3843793,4105421⟩,
  ⟨3843717,4105350⟩,
  ⟨3843641,4105278⟩,
  ⟨3843565,4105207⟩,
  ⟨3843489,4105135⟩,
  ⟨3843414,4105064⟩,
  ⟨3843338,4104992⟩,
  ⟨3843262,4104921⟩,
  ⟨3843186,4104850⟩,
  ⟨3843110,4104778⟩,
  ⟨3843034,4104707⟩,
  ⟨3842959,4104636⟩,
  ⟨3842883,4104564⟩,
  ⟨3842807,4104493⟩,
  ⟨3842731,4104422⟩,
  ⟨3842656,4104350⟩,
  ⟨3842580,4104279⟩,
  ⟨3842504,4104208⟩,
  ⟨3842428,4104136⟩,
  ⟨3842353,4104065⟩,
  ⟨3842277,4103994⟩,
  ⟨3842201,4103923⟩,
  ⟨3842126,4103851⟩,
  ⟨3842050,4103780⟩,
  ⟨3841974,4103709⟩,
  ⟨3841899,4103638⟩
]

theorem screenA353500Block06464_06496 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06464 screenA353500Boundary06496 screenA353500Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6464 screenA353500Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06496_06528 : List CellEndpoint := [
  ⟨3841823,4103567⟩,
  ⟨3841747,4103495⟩,
  ⟨3841672,4103424⟩,
  ⟨3841596,4103353⟩,
  ⟨3841521,4103282⟩,
  ⟨3841445,4103211⟩,
  ⟨3841370,4103140⟩,
  ⟨3841294,4103068⟩,
  ⟨3841218,4102997⟩,
  ⟨3841143,4102926⟩,
  ⟨3841067,4102855⟩,
  ⟨3840992,4102784⟩,
  ⟨3840916,4102713⟩,
  ⟨3840841,4102642⟩,
  ⟨3840765,4102571⟩,
  ⟨3840690,4102500⟩,
  ⟨3840614,4102429⟩,
  ⟨3840539,4102358⟩,
  ⟨3840463,4102287⟩,
  ⟨3840388,4102216⟩,
  ⟨3840313,4102145⟩,
  ⟨3840237,4102074⟩,
  ⟨3840162,4102003⟩,
  ⟨3840086,4101932⟩,
  ⟨3840011,4101861⟩,
  ⟨3839936,4101790⟩,
  ⟨3839860,4101719⟩,
  ⟨3839785,4101648⟩,
  ⟨3839709,4101577⟩,
  ⟨3839634,4101506⟩,
  ⟨3839559,4101435⟩,
  ⟨3839483,4101364⟩
]

theorem screenA353500Block06496_06528 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06496 screenA353500Boundary06528 screenA353500Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6496 screenA353500Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06528_06560 : List CellEndpoint := [
  ⟨3839408,4101293⟩,
  ⟨3839333,4101222⟩,
  ⟨3839258,4101152⟩,
  ⟨3839182,4101081⟩,
  ⟨3839107,4101010⟩,
  ⟨3839032,4100939⟩,
  ⟨3838957,4100868⟩,
  ⟨3838881,4100797⟩,
  ⟨3838806,4100727⟩,
  ⟨3838731,4100656⟩,
  ⟨3838656,4100585⟩,
  ⟨3838580,4100514⟩,
  ⟨3838505,4100443⟩,
  ⟨3838430,4100373⟩,
  ⟨3838355,4100302⟩,
  ⟨3838280,4100231⟩,
  ⟨3838205,4100160⟩,
  ⟨3838129,4100090⟩,
  ⟨3838054,4100019⟩,
  ⟨3837979,4099948⟩,
  ⟨3837904,4099878⟩,
  ⟨3837829,4099807⟩,
  ⟨3837754,4099736⟩,
  ⟨3837679,4099666⟩,
  ⟨3837604,4099595⟩,
  ⟨3837529,4099524⟩,
  ⟨3837454,4099454⟩,
  ⟨3837379,4099383⟩,
  ⟨3837304,4099312⟩,
  ⟨3837229,4099242⟩,
  ⟨3837154,4099171⟩,
  ⟨3837079,4099101⟩
]

theorem screenA353500Block06528_06560 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06528 screenA353500Boundary06560 screenA353500Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6528 screenA353500Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06560_06592 : List CellEndpoint := [
  ⟨3837004,4099030⟩,
  ⟨3836929,4098960⟩,
  ⟨3836854,4098889⟩,
  ⟨3836779,4098818⟩,
  ⟨3836704,4098748⟩,
  ⟨3836629,4098677⟩,
  ⟨3836554,4098607⟩,
  ⟨3836479,4098536⟩,
  ⟨3836404,4098466⟩,
  ⟨3836329,4098395⟩,
  ⟨3836254,4098325⟩,
  ⟨3836179,4098254⟩,
  ⟨3836105,4098184⟩,
  ⟨3836030,4098113⟩,
  ⟨3835955,4098043⟩,
  ⟨3835880,4097973⟩,
  ⟨3835805,4097902⟩,
  ⟨3835730,4097832⟩,
  ⟨3835656,4097761⟩,
  ⟨3835581,4097691⟩,
  ⟨3835506,4097621⟩,
  ⟨3835431,4097550⟩,
  ⟨3835356,4097480⟩,
  ⟨3835282,4097409⟩,
  ⟨3835207,4097339⟩,
  ⟨3835132,4097269⟩,
  ⟨3835058,4097198⟩,
  ⟨3834983,4097128⟩,
  ⟨3834908,4097058⟩,
  ⟨3834833,4096988⟩,
  ⟨3834759,4096917⟩,
  ⟨3834684,4096847⟩
]

theorem screenA353500Block06560_06592 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06560 screenA353500Boundary06592 screenA353500Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6560 screenA353500Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06592_06624 : List CellEndpoint := [
  ⟨3834609,4096777⟩,
  ⟨3834535,4096706⟩,
  ⟨3834460,4096636⟩,
  ⟨3834385,4096566⟩,
  ⟨3834311,4096496⟩,
  ⟨3834236,4096425⟩,
  ⟨3834162,4096355⟩,
  ⟨3834087,4096285⟩,
  ⟨3834012,4096215⟩,
  ⟨3833938,4096145⟩,
  ⟨3833863,4096075⟩,
  ⟨3833789,4096004⟩,
  ⟨3833714,4095934⟩,
  ⟨3833640,4095864⟩,
  ⟨3833565,4095794⟩,
  ⟨3833491,4095724⟩,
  ⟨3833416,4095654⟩,
  ⟨3833342,4095584⟩,
  ⟨3833267,4095513⟩,
  ⟨3833193,4095443⟩,
  ⟨3833118,4095373⟩,
  ⟨3833044,4095303⟩,
  ⟨3832969,4095233⟩,
  ⟨3832895,4095163⟩,
  ⟨3832820,4095093⟩,
  ⟨3832746,4095023⟩,
  ⟨3832672,4094953⟩,
  ⟨3832597,4094883⟩,
  ⟨3832523,4094813⟩,
  ⟨3832448,4094743⟩,
  ⟨3832374,4094673⟩,
  ⟨3832300,4094603⟩
]

theorem screenA353500Block06592_06624 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06592 screenA353500Boundary06624 screenA353500Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6592 screenA353500Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06624_06656 : List CellEndpoint := [
  ⟨3832225,4094533⟩,
  ⟨3832151,4094463⟩,
  ⟨3832077,4094393⟩,
  ⟨3832002,4094323⟩,
  ⟨3831928,4094253⟩,
  ⟨3831854,4094183⟩,
  ⟨3831779,4094114⟩,
  ⟨3831705,4094044⟩,
  ⟨3831631,4093974⟩,
  ⟨3831557,4093904⟩,
  ⟨3831482,4093834⟩,
  ⟨3831408,4093764⟩,
  ⟨3831334,4093694⟩,
  ⟨3831260,4093624⟩,
  ⟨3831185,4093555⟩,
  ⟨3831111,4093485⟩,
  ⟨3831037,4093415⟩,
  ⟨3830963,4093345⟩,
  ⟨3830889,4093275⟩,
  ⟨3830814,4093206⟩,
  ⟨3830740,4093136⟩,
  ⟨3830666,4093066⟩,
  ⟨3830592,4092996⟩,
  ⟨3830518,4092927⟩,
  ⟨3830444,4092857⟩,
  ⟨3830370,4092787⟩,
  ⟨3830296,4092717⟩,
  ⟨3830222,4092648⟩,
  ⟨3830147,4092578⟩,
  ⟨3830073,4092508⟩,
  ⟨3829999,4092439⟩,
  ⟨3829925,4092369⟩
]

theorem screenA353500Block06624_06656 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06624 screenA353500Boundary06656 screenA353500Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6624 screenA353500Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06144_06208 : List CellEndpoint := screenA353500Rows06144_06176++screenA353500Rows06176_06208
theorem screenA353500Block06144_06208 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06144 screenA353500Boundary06208 screenA353500Rows06144_06208 :=
  screenA353500Block06144_06176.append screenA353500Block06176_06208

def screenA353500Rows06208_06272 : List CellEndpoint := screenA353500Rows06208_06240++screenA353500Rows06240_06272
theorem screenA353500Block06208_06272 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06208 screenA353500Boundary06272 screenA353500Rows06208_06272 :=
  screenA353500Block06208_06240.append screenA353500Block06240_06272

def screenA353500Rows06144_06272 : List CellEndpoint := screenA353500Rows06144_06208++screenA353500Rows06208_06272
theorem screenA353500Block06144_06272 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06144 screenA353500Boundary06272 screenA353500Rows06144_06272 :=
  screenA353500Block06144_06208.append screenA353500Block06208_06272

def screenA353500Rows06272_06336 : List CellEndpoint := screenA353500Rows06272_06304++screenA353500Rows06304_06336
theorem screenA353500Block06272_06336 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06272 screenA353500Boundary06336 screenA353500Rows06272_06336 :=
  screenA353500Block06272_06304.append screenA353500Block06304_06336

def screenA353500Rows06336_06400 : List CellEndpoint := screenA353500Rows06336_06368++screenA353500Rows06368_06400
theorem screenA353500Block06336_06400 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06336 screenA353500Boundary06400 screenA353500Rows06336_06400 :=
  screenA353500Block06336_06368.append screenA353500Block06368_06400

def screenA353500Rows06272_06400 : List CellEndpoint := screenA353500Rows06272_06336++screenA353500Rows06336_06400
theorem screenA353500Block06272_06400 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06272 screenA353500Boundary06400 screenA353500Rows06272_06400 :=
  screenA353500Block06272_06336.append screenA353500Block06336_06400

def screenA353500Rows06144_06400 : List CellEndpoint := screenA353500Rows06144_06272++screenA353500Rows06272_06400
theorem screenA353500Block06144_06400 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06144 screenA353500Boundary06400 screenA353500Rows06144_06400 :=
  screenA353500Block06144_06272.append screenA353500Block06272_06400

def screenA353500Rows06400_06464 : List CellEndpoint := screenA353500Rows06400_06432++screenA353500Rows06432_06464
theorem screenA353500Block06400_06464 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06400 screenA353500Boundary06464 screenA353500Rows06400_06464 :=
  screenA353500Block06400_06432.append screenA353500Block06432_06464

def screenA353500Rows06464_06528 : List CellEndpoint := screenA353500Rows06464_06496++screenA353500Rows06496_06528
theorem screenA353500Block06464_06528 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06464 screenA353500Boundary06528 screenA353500Rows06464_06528 :=
  screenA353500Block06464_06496.append screenA353500Block06496_06528

def screenA353500Rows06400_06528 : List CellEndpoint := screenA353500Rows06400_06464++screenA353500Rows06464_06528
theorem screenA353500Block06400_06528 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06400 screenA353500Boundary06528 screenA353500Rows06400_06528 :=
  screenA353500Block06400_06464.append screenA353500Block06464_06528

def screenA353500Rows06528_06592 : List CellEndpoint := screenA353500Rows06528_06560++screenA353500Rows06560_06592
theorem screenA353500Block06528_06592 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06528 screenA353500Boundary06592 screenA353500Rows06528_06592 :=
  screenA353500Block06528_06560.append screenA353500Block06560_06592

def screenA353500Rows06592_06656 : List CellEndpoint := screenA353500Rows06592_06624++screenA353500Rows06624_06656
theorem screenA353500Block06592_06656 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06592 screenA353500Boundary06656 screenA353500Rows06592_06656 :=
  screenA353500Block06592_06624.append screenA353500Block06624_06656

def screenA353500Rows06528_06656 : List CellEndpoint := screenA353500Rows06528_06592++screenA353500Rows06592_06656
theorem screenA353500Block06528_06656 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06528 screenA353500Boundary06656 screenA353500Rows06528_06656 :=
  screenA353500Block06528_06592.append screenA353500Block06592_06656

def screenA353500Rows06400_06656 : List CellEndpoint := screenA353500Rows06400_06528++screenA353500Rows06528_06656
theorem screenA353500Block06400_06656 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06400 screenA353500Boundary06656 screenA353500Rows06400_06656 :=
  screenA353500Block06400_06528.append screenA353500Block06528_06656

def screenA353500Rows06144_06656 : List CellEndpoint := screenA353500Rows06144_06400++screenA353500Rows06400_06656
theorem screenA353500Block06144_06656 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06144 screenA353500Boundary06656 screenA353500Rows06144_06656 :=
  screenA353500Block06144_06400.append screenA353500Block06400_06656

end V8.RealModel.ScreenGrid
