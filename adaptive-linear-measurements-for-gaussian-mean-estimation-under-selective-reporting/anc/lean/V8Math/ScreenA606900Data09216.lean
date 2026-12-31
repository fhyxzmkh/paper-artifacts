import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows09216_09248 : List CellEndpoint := [
  ⟨3810273,4074403⟩,
  ⟨3810219,4074353⟩,
  ⟨3810165,4074302⟩,
  ⟨3810110,4074252⟩,
  ⟨3810056,4074201⟩,
  ⟨3810002,4074151⟩,
  ⟨3809948,4074100⟩,
  ⟨3809894,4074050⟩,
  ⟨3809840,4073999⟩,
  ⟨3809786,4073949⟩,
  ⟨3809732,4073898⟩,
  ⟨3809678,4073848⟩,
  ⟨3809624,4073798⟩,
  ⟨3809570,4073747⟩,
  ⟨3809516,4073697⟩,
  ⟨3809462,4073646⟩,
  ⟨3809408,4073596⟩,
  ⟨3809354,4073545⟩,
  ⟨3809300,4073495⟩,
  ⟨3809246,4073445⟩,
  ⟨3809192,4073394⟩,
  ⟨3809138,4073344⟩,
  ⟨3809084,4073293⟩,
  ⟨3809030,4073243⟩,
  ⟨3808976,4073193⟩,
  ⟨3808922,4073142⟩,
  ⟨3808868,4073092⟩,
  ⟨3808814,4073041⟩,
  ⟨3808760,4072991⟩,
  ⟨3808706,4072941⟩,
  ⟨3808652,4072890⟩,
  ⟨3808598,4072840⟩
]

theorem screenA606900Block09216_09248 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09216 screenA606900Boundary09248 screenA606900Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9216 screenA606900Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09248_09280 : List CellEndpoint := [
  ⟨3808544,4072790⟩,
  ⟨3808490,4072739⟩,
  ⟨3808436,4072689⟩,
  ⟨3808382,4072639⟩,
  ⟨3808328,4072588⟩,
  ⟨3808274,4072538⟩,
  ⟨3808220,4072488⟩,
  ⟨3808166,4072437⟩,
  ⟨3808112,4072387⟩,
  ⟨3808059,4072337⟩,
  ⟨3808005,4072286⟩,
  ⟨3807951,4072236⟩,
  ⟨3807897,4072186⟩,
  ⟨3807843,4072135⟩,
  ⟨3807789,4072085⟩,
  ⟨3807735,4072035⟩,
  ⟨3807681,4071985⟩,
  ⟨3807627,4071934⟩,
  ⟨3807574,4071884⟩,
  ⟨3807520,4071834⟩,
  ⟨3807466,4071783⟩,
  ⟨3807412,4071733⟩,
  ⟨3807358,4071683⟩,
  ⟨3807304,4071633⟩,
  ⟨3807250,4071582⟩,
  ⟨3807197,4071532⟩,
  ⟨3807143,4071482⟩,
  ⟨3807089,4071432⟩,
  ⟨3807035,4071382⟩,
  ⟨3806981,4071331⟩,
  ⟨3806928,4071281⟩,
  ⟨3806874,4071231⟩
]

theorem screenA606900Block09248_09280 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09248 screenA606900Boundary09280 screenA606900Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9248 screenA606900Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09280_09312 : List CellEndpoint := [
  ⟨3806820,4071181⟩,
  ⟨3806766,4071131⟩,
  ⟨3806712,4071080⟩,
  ⟨3806659,4071030⟩,
  ⟨3806605,4070980⟩,
  ⟨3806551,4070930⟩,
  ⟨3806497,4070880⟩,
  ⟨3806443,4070830⟩,
  ⟨3806390,4070779⟩,
  ⟨3806336,4070729⟩,
  ⟨3806282,4070679⟩,
  ⟨3806228,4070629⟩,
  ⟨3806175,4070579⟩,
  ⟨3806121,4070529⟩,
  ⟨3806067,4070479⟩,
  ⟨3806014,4070428⟩,
  ⟨3805960,4070378⟩,
  ⟨3805906,4070328⟩,
  ⟨3805852,4070278⟩,
  ⟨3805799,4070228⟩,
  ⟨3805745,4070178⟩,
  ⟨3805691,4070128⟩,
  ⟨3805638,4070078⟩,
  ⟨3805584,4070028⟩,
  ⟨3805530,4069977⟩,
  ⟨3805477,4069927⟩,
  ⟨3805423,4069877⟩,
  ⟨3805369,4069827⟩,
  ⟨3805316,4069777⟩,
  ⟨3805262,4069727⟩,
  ⟨3805208,4069677⟩,
  ⟨3805155,4069627⟩
]

theorem screenA606900Block09280_09312 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09280 screenA606900Boundary09312 screenA606900Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9280 screenA606900Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09312_09344 : List CellEndpoint := [
  ⟨3805101,4069577⟩,
  ⟨3805047,4069527⟩,
  ⟨3804994,4069477⟩,
  ⟨3804940,4069427⟩,
  ⟨3804886,4069377⟩,
  ⟨3804833,4069327⟩,
  ⟨3804779,4069277⟩,
  ⟨3804726,4069227⟩,
  ⟨3804672,4069177⟩,
  ⟨3804618,4069127⟩,
  ⟨3804565,4069077⟩,
  ⟨3804511,4069027⟩,
  ⟨3804458,4068977⟩,
  ⟨3804404,4068927⟩,
  ⟨3804350,4068877⟩,
  ⟨3804297,4068827⟩,
  ⟨3804243,4068777⟩,
  ⟨3804190,4068727⟩,
  ⟨3804136,4068677⟩,
  ⟨3804083,4068627⟩,
  ⟨3804029,4068577⟩,
  ⟨3803976,4068527⟩,
  ⟨3803922,4068477⟩,
  ⟨3803868,4068427⟩,
  ⟨3803815,4068377⟩,
  ⟨3803761,4068327⟩,
  ⟨3803708,4068278⟩,
  ⟨3803654,4068228⟩,
  ⟨3803601,4068178⟩,
  ⟨3803547,4068128⟩,
  ⟨3803494,4068078⟩,
  ⟨3803440,4068028⟩
]

theorem screenA606900Block09312_09344 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09312 screenA606900Boundary09344 screenA606900Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9312 screenA606900Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09344_09376 : List CellEndpoint := [
  ⟨3803387,4067978⟩,
  ⟨3803333,4067928⟩,
  ⟨3803280,4067878⟩,
  ⟨3803226,4067828⟩,
  ⟨3803173,4067779⟩,
  ⟨3803119,4067729⟩,
  ⟨3803066,4067679⟩,
  ⟨3803013,4067629⟩,
  ⟨3802959,4067579⟩,
  ⟨3802906,4067529⟩,
  ⟨3802852,4067479⟩,
  ⟨3802799,4067430⟩,
  ⟨3802745,4067380⟩,
  ⟨3802692,4067330⟩,
  ⟨3802639,4067280⟩,
  ⟨3802585,4067230⟩,
  ⟨3802532,4067181⟩,
  ⟨3802478,4067131⟩,
  ⟨3802425,4067081⟩,
  ⟨3802372,4067031⟩,
  ⟨3802318,4066981⟩,
  ⟨3802265,4066932⟩,
  ⟨3802211,4066882⟩,
  ⟨3802158,4066832⟩,
  ⟨3802105,4066782⟩,
  ⟨3802051,4066732⟩,
  ⟨3801998,4066683⟩,
  ⟨3801945,4066633⟩,
  ⟨3801891,4066583⟩,
  ⟨3801838,4066533⟩,
  ⟨3801785,4066484⟩,
  ⟨3801731,4066434⟩
]

theorem screenA606900Block09344_09376 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09344 screenA606900Boundary09376 screenA606900Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9344 screenA606900Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09376_09408 : List CellEndpoint := [
  ⟨3801678,4066384⟩,
  ⟨3801625,4066334⟩,
  ⟨3801571,4066285⟩,
  ⟨3801518,4066235⟩,
  ⟨3801465,4066185⟩,
  ⟨3801411,4066136⟩,
  ⟨3801358,4066086⟩,
  ⟨3801305,4066036⟩,
  ⟨3801251,4065986⟩,
  ⟨3801198,4065937⟩,
  ⟨3801145,4065887⟩,
  ⟨3801091,4065837⟩,
  ⟨3801038,4065788⟩,
  ⟨3800985,4065738⟩,
  ⟨3800932,4065688⟩,
  ⟨3800878,4065639⟩,
  ⟨3800825,4065589⟩,
  ⟨3800772,4065539⟩,
  ⟨3800719,4065490⟩,
  ⟨3800665,4065440⟩,
  ⟨3800612,4065390⟩,
  ⟨3800559,4065341⟩,
  ⟨3800506,4065291⟩,
  ⟨3800452,4065241⟩,
  ⟨3800399,4065192⟩,
  ⟨3800346,4065142⟩,
  ⟨3800293,4065093⟩,
  ⟨3800239,4065043⟩,
  ⟨3800186,4064993⟩,
  ⟨3800133,4064944⟩,
  ⟨3800080,4064894⟩,
  ⟨3800027,4064845⟩
]

theorem screenA606900Block09376_09408 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09376 screenA606900Boundary09408 screenA606900Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9376 screenA606900Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09408_09440 : List CellEndpoint := [
  ⟨3799974,4064795⟩,
  ⟨3799920,4064745⟩,
  ⟨3799867,4064696⟩,
  ⟨3799814,4064646⟩,
  ⟨3799761,4064597⟩,
  ⟨3799708,4064547⟩,
  ⟨3799654,4064498⟩,
  ⟨3799601,4064448⟩,
  ⟨3799548,4064399⟩,
  ⟨3799495,4064349⟩,
  ⟨3799442,4064299⟩,
  ⟨3799389,4064250⟩,
  ⟨3799336,4064200⟩,
  ⟨3799283,4064151⟩,
  ⟨3799229,4064101⟩,
  ⟨3799176,4064052⟩,
  ⟨3799123,4064002⟩,
  ⟨3799070,4063953⟩,
  ⟨3799017,4063903⟩,
  ⟨3798964,4063854⟩,
  ⟨3798911,4063804⟩,
  ⟨3798858,4063755⟩,
  ⟨3798805,4063705⟩,
  ⟨3798752,4063656⟩,
  ⟨3798699,4063606⟩,
  ⟨3798645,4063557⟩,
  ⟨3798592,4063507⟩,
  ⟨3798539,4063458⟩,
  ⟨3798486,4063409⟩,
  ⟨3798433,4063359⟩,
  ⟨3798380,4063310⟩,
  ⟨3798327,4063260⟩
]

theorem screenA606900Block09408_09440 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09408 screenA606900Boundary09440 screenA606900Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9408 screenA606900Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09440_09472 : List CellEndpoint := [
  ⟨3798274,4063211⟩,
  ⟨3798221,4063161⟩,
  ⟨3798168,4063112⟩,
  ⟨3798115,4063063⟩,
  ⟨3798062,4063013⟩,
  ⟨3798009,4062964⟩,
  ⟨3797956,4062914⟩,
  ⟨3797903,4062865⟩,
  ⟨3797850,4062815⟩,
  ⟨3797797,4062766⟩,
  ⟨3797744,4062717⟩,
  ⟨3797691,4062667⟩,
  ⟨3797638,4062618⟩,
  ⟨3797585,4062569⟩,
  ⟨3797532,4062519⟩,
  ⟨3797479,4062470⟩,
  ⟨3797426,4062420⟩,
  ⟨3797373,4062371⟩,
  ⟨3797320,4062322⟩,
  ⟨3797267,4062272⟩,
  ⟨3797214,4062223⟩,
  ⟨3797161,4062174⟩,
  ⟨3797109,4062124⟩,
  ⟨3797056,4062075⟩,
  ⟨3797003,4062026⟩,
  ⟨3796950,4061976⟩,
  ⟨3796897,4061927⟩,
  ⟨3796844,4061878⟩,
  ⟨3796791,4061829⟩,
  ⟨3796738,4061779⟩,
  ⟨3796685,4061730⟩,
  ⟨3796632,4061681⟩
]

theorem screenA606900Block09440_09472 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09440 screenA606900Boundary09472 screenA606900Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9440 screenA606900Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09472_09504 : List CellEndpoint := [
  ⟨3796579,4061631⟩,
  ⟨3796527,4061582⟩,
  ⟨3796474,4061533⟩,
  ⟨3796421,4061484⟩,
  ⟨3796368,4061434⟩,
  ⟨3796315,4061385⟩,
  ⟨3796262,4061336⟩,
  ⟨3796209,4061286⟩,
  ⟨3796157,4061237⟩,
  ⟨3796104,4061188⟩,
  ⟨3796051,4061139⟩,
  ⟨3795998,4061090⟩,
  ⟨3795945,4061040⟩,
  ⟨3795892,4060991⟩,
  ⟨3795840,4060942⟩,
  ⟨3795787,4060893⟩,
  ⟨3795734,4060843⟩,
  ⟨3795681,4060794⟩,
  ⟨3795628,4060745⟩,
  ⟨3795576,4060696⟩,
  ⟨3795523,4060647⟩,
  ⟨3795470,4060597⟩,
  ⟨3795417,4060548⟩,
  ⟨3795364,4060499⟩,
  ⟨3795312,4060450⟩,
  ⟨3795259,4060401⟩,
  ⟨3795206,4060352⟩,
  ⟨3795153,4060302⟩,
  ⟨3795101,4060253⟩,
  ⟨3795048,4060204⟩,
  ⟨3794995,4060155⟩,
  ⟨3794942,4060106⟩
]

theorem screenA606900Block09472_09504 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09472 screenA606900Boundary09504 screenA606900Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9472 screenA606900Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09504_09536 : List CellEndpoint := [
  ⟨3794890,4060057⟩,
  ⟨3794837,4060008⟩,
  ⟨3794784,4059958⟩,
  ⟨3794732,4059909⟩,
  ⟨3794679,4059860⟩,
  ⟨3794626,4059811⟩,
  ⟨3794573,4059762⟩,
  ⟨3794521,4059713⟩,
  ⟨3794468,4059664⟩,
  ⟨3794415,4059615⟩,
  ⟨3794363,4059566⟩,
  ⟨3794310,4059516⟩,
  ⟨3794257,4059467⟩,
  ⟨3794205,4059418⟩,
  ⟨3794152,4059369⟩,
  ⟨3794099,4059320⟩,
  ⟨3794046,4059271⟩,
  ⟨3793994,4059222⟩,
  ⟨3793941,4059173⟩,
  ⟨3793889,4059124⟩,
  ⟨3793836,4059075⟩,
  ⟨3793783,4059026⟩,
  ⟨3793731,4058977⟩,
  ⟨3793678,4058928⟩,
  ⟨3793625,4058879⟩,
  ⟨3793573,4058830⟩,
  ⟨3793520,4058781⟩,
  ⟨3793468,4058732⟩,
  ⟨3793415,4058683⟩,
  ⟨3793362,4058634⟩,
  ⟨3793310,4058585⟩,
  ⟨3793257,4058536⟩
]

theorem screenA606900Block09504_09536 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09504 screenA606900Boundary09536 screenA606900Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9504 screenA606900Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09536_09568 : List CellEndpoint := [
  ⟨3793205,4058487⟩,
  ⟨3793152,4058438⟩,
  ⟨3793099,4058389⟩,
  ⟨3793047,4058340⟩,
  ⟨3792994,4058291⟩,
  ⟨3792942,4058242⟩,
  ⟨3792889,4058193⟩,
  ⟨3792837,4058144⟩,
  ⟨3792784,4058095⟩,
  ⟨3792731,4058046⟩,
  ⟨3792679,4057997⟩,
  ⟨3792626,4057948⟩,
  ⟨3792574,4057899⟩,
  ⟨3792521,4057850⟩,
  ⟨3792469,4057801⟩,
  ⟨3792416,4057752⟩,
  ⟨3792364,4057704⟩,
  ⟨3792311,4057655⟩,
  ⟨3792259,4057606⟩,
  ⟨3792206,4057557⟩,
  ⟨3792154,4057508⟩,
  ⟨3792101,4057459⟩,
  ⟨3792049,4057410⟩,
  ⟨3791996,4057361⟩,
  ⟨3791944,4057312⟩,
  ⟨3791891,4057263⟩,
  ⟨3791839,4057215⟩,
  ⟨3791786,4057166⟩,
  ⟨3791734,4057117⟩,
  ⟨3791682,4057068⟩,
  ⟨3791629,4057019⟩,
  ⟨3791577,4056970⟩
]

theorem screenA606900Block09536_09568 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09536 screenA606900Boundary09568 screenA606900Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9536 screenA606900Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09568_09600 : List CellEndpoint := [
  ⟨3791524,4056921⟩,
  ⟨3791472,4056873⟩,
  ⟨3791419,4056824⟩,
  ⟨3791367,4056775⟩,
  ⟨3791314,4056726⟩,
  ⟨3791262,4056677⟩,
  ⟨3791210,4056629⟩,
  ⟨3791157,4056580⟩,
  ⟨3791105,4056531⟩,
  ⟨3791052,4056482⟩,
  ⟨3791000,4056433⟩,
  ⟨3790948,4056385⟩,
  ⟨3790895,4056336⟩,
  ⟨3790843,4056287⟩,
  ⟨3790790,4056238⟩,
  ⟨3790738,4056189⟩,
  ⟨3790686,4056141⟩,
  ⟨3790633,4056092⟩,
  ⟨3790581,4056043⟩,
  ⟨3790529,4055994⟩,
  ⟨3790476,4055946⟩,
  ⟨3790424,4055897⟩,
  ⟨3790372,4055848⟩,
  ⟨3790319,4055799⟩,
  ⟨3790267,4055751⟩,
  ⟨3790215,4055702⟩,
  ⟨3790162,4055653⟩,
  ⟨3790110,4055604⟩,
  ⟨3790058,4055556⟩,
  ⟨3790005,4055507⟩,
  ⟨3789953,4055458⟩,
  ⟨3789901,4055410⟩
]

theorem screenA606900Block09568_09600 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09568 screenA606900Boundary09600 screenA606900Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9568 screenA606900Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09600_09632 : List CellEndpoint := [
  ⟨3789848,4055361⟩,
  ⟨3789796,4055312⟩,
  ⟨3789744,4055264⟩,
  ⟨3789692,4055215⟩,
  ⟨3789639,4055166⟩,
  ⟨3789587,4055118⟩,
  ⟨3789535,4055069⟩,
  ⟨3789483,4055020⟩,
  ⟨3789430,4054972⟩,
  ⟨3789378,4054923⟩,
  ⟨3789326,4054874⟩,
  ⟨3789274,4054826⟩,
  ⟨3789221,4054777⟩,
  ⟨3789169,4054728⟩,
  ⟨3789117,4054680⟩,
  ⟨3789065,4054631⟩,
  ⟨3789012,4054582⟩,
  ⟨3788960,4054534⟩,
  ⟨3788908,4054485⟩,
  ⟨3788856,4054437⟩,
  ⟨3788803,4054388⟩,
  ⟨3788751,4054339⟩,
  ⟨3788699,4054291⟩,
  ⟨3788647,4054242⟩,
  ⟨3788595,4054194⟩,
  ⟨3788543,4054145⟩,
  ⟨3788490,4054096⟩,
  ⟨3788438,4054048⟩,
  ⟨3788386,4053999⟩,
  ⟨3788334,4053951⟩,
  ⟨3788282,4053902⟩,
  ⟨3788230,4053854⟩
]

theorem screenA606900Block09600_09632 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09600 screenA606900Boundary09632 screenA606900Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9600 screenA606900Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09632_09664 : List CellEndpoint := [
  ⟨3788177,4053805⟩,
  ⟨3788125,4053757⟩,
  ⟨3788073,4053708⟩,
  ⟨3788021,4053659⟩,
  ⟨3787969,4053611⟩,
  ⟨3787917,4053562⟩,
  ⟨3787865,4053514⟩,
  ⟨3787812,4053465⟩,
  ⟨3787760,4053417⟩,
  ⟨3787708,4053368⟩,
  ⟨3787656,4053320⟩,
  ⟨3787604,4053271⟩,
  ⟨3787552,4053223⟩,
  ⟨3787500,4053174⟩,
  ⟨3787448,4053126⟩,
  ⟨3787396,4053077⟩,
  ⟨3787344,4053029⟩,
  ⟨3787291,4052980⟩,
  ⟨3787239,4052932⟩,
  ⟨3787187,4052883⟩,
  ⟨3787135,4052835⟩,
  ⟨3787083,4052787⟩,
  ⟨3787031,4052738⟩,
  ⟨3786979,4052690⟩,
  ⟨3786927,4052641⟩,
  ⟨3786875,4052593⟩,
  ⟨3786823,4052544⟩,
  ⟨3786771,4052496⟩,
  ⟨3786719,4052447⟩,
  ⟨3786667,4052399⟩,
  ⟨3786615,4052351⟩,
  ⟨3786563,4052302⟩
]

theorem screenA606900Block09632_09664 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09632 screenA606900Boundary09664 screenA606900Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9632 screenA606900Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09664_09696 : List CellEndpoint := [
  ⟨3786511,4052254⟩,
  ⟨3786459,4052205⟩,
  ⟨3786407,4052157⟩,
  ⟨3786355,4052109⟩,
  ⟨3786303,4052060⟩,
  ⟨3786251,4052012⟩,
  ⟨3786199,4051963⟩,
  ⟨3786147,4051915⟩,
  ⟨3786095,4051867⟩,
  ⟨3786043,4051818⟩,
  ⟨3785991,4051770⟩,
  ⟨3785939,4051722⟩,
  ⟨3785887,4051673⟩,
  ⟨3785835,4051625⟩,
  ⟨3785783,4051577⟩,
  ⟨3785731,4051528⟩,
  ⟨3785679,4051480⟩,
  ⟨3785627,4051432⟩,
  ⟨3785576,4051383⟩,
  ⟨3785524,4051335⟩,
  ⟨3785472,4051287⟩,
  ⟨3785420,4051238⟩,
  ⟨3785368,4051190⟩,
  ⟨3785316,4051142⟩,
  ⟨3785264,4051093⟩,
  ⟨3785212,4051045⟩,
  ⟨3785160,4050997⟩,
  ⟨3785108,4050948⟩,
  ⟨3785056,4050900⟩,
  ⟨3785005,4050852⟩,
  ⟨3784953,4050804⟩,
  ⟨3784901,4050755⟩
]

theorem screenA606900Block09664_09696 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09664 screenA606900Boundary09696 screenA606900Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9664 screenA606900Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09696_09728 : List CellEndpoint := [
  ⟨3784849,4050707⟩,
  ⟨3784797,4050659⟩,
  ⟨3784745,4050611⟩,
  ⟨3784693,4050562⟩,
  ⟨3784642,4050514⟩,
  ⟨3784590,4050466⟩,
  ⟨3784538,4050418⟩,
  ⟨3784486,4050369⟩,
  ⟨3784434,4050321⟩,
  ⟨3784382,4050273⟩,
  ⟨3784331,4050225⟩,
  ⟨3784279,4050177⟩,
  ⟨3784227,4050128⟩,
  ⟨3784175,4050080⟩,
  ⟨3784123,4050032⟩,
  ⟨3784072,4049984⟩,
  ⟨3784020,4049935⟩,
  ⟨3783968,4049887⟩,
  ⟨3783916,4049839⟩,
  ⟨3783864,4049791⟩,
  ⟨3783813,4049743⟩,
  ⟨3783761,4049695⟩,
  ⟨3783709,4049646⟩,
  ⟨3783657,4049598⟩,
  ⟨3783606,4049550⟩,
  ⟨3783554,4049502⟩,
  ⟨3783502,4049454⟩,
  ⟨3783450,4049406⟩,
  ⟨3783399,4049358⟩,
  ⟨3783347,4049309⟩,
  ⟨3783295,4049261⟩,
  ⟨3783243,4049213⟩
]

theorem screenA606900Block09696_09728 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09696 screenA606900Boundary09728 screenA606900Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9696 screenA606900Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09216_09280 : List CellEndpoint := screenA606900Rows09216_09248++screenA606900Rows09248_09280
theorem screenA606900Block09216_09280 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09216 screenA606900Boundary09280 screenA606900Rows09216_09280 :=
  screenA606900Block09216_09248.append screenA606900Block09248_09280

def screenA606900Rows09280_09344 : List CellEndpoint := screenA606900Rows09280_09312++screenA606900Rows09312_09344
theorem screenA606900Block09280_09344 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09280 screenA606900Boundary09344 screenA606900Rows09280_09344 :=
  screenA606900Block09280_09312.append screenA606900Block09312_09344

def screenA606900Rows09216_09344 : List CellEndpoint := screenA606900Rows09216_09280++screenA606900Rows09280_09344
theorem screenA606900Block09216_09344 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09216 screenA606900Boundary09344 screenA606900Rows09216_09344 :=
  screenA606900Block09216_09280.append screenA606900Block09280_09344

def screenA606900Rows09344_09408 : List CellEndpoint := screenA606900Rows09344_09376++screenA606900Rows09376_09408
theorem screenA606900Block09344_09408 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09344 screenA606900Boundary09408 screenA606900Rows09344_09408 :=
  screenA606900Block09344_09376.append screenA606900Block09376_09408

def screenA606900Rows09408_09472 : List CellEndpoint := screenA606900Rows09408_09440++screenA606900Rows09440_09472
theorem screenA606900Block09408_09472 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09408 screenA606900Boundary09472 screenA606900Rows09408_09472 :=
  screenA606900Block09408_09440.append screenA606900Block09440_09472

def screenA606900Rows09344_09472 : List CellEndpoint := screenA606900Rows09344_09408++screenA606900Rows09408_09472
theorem screenA606900Block09344_09472 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09344 screenA606900Boundary09472 screenA606900Rows09344_09472 :=
  screenA606900Block09344_09408.append screenA606900Block09408_09472

def screenA606900Rows09216_09472 : List CellEndpoint := screenA606900Rows09216_09344++screenA606900Rows09344_09472
theorem screenA606900Block09216_09472 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09216 screenA606900Boundary09472 screenA606900Rows09216_09472 :=
  screenA606900Block09216_09344.append screenA606900Block09344_09472

def screenA606900Rows09472_09536 : List CellEndpoint := screenA606900Rows09472_09504++screenA606900Rows09504_09536
theorem screenA606900Block09472_09536 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09472 screenA606900Boundary09536 screenA606900Rows09472_09536 :=
  screenA606900Block09472_09504.append screenA606900Block09504_09536

def screenA606900Rows09536_09600 : List CellEndpoint := screenA606900Rows09536_09568++screenA606900Rows09568_09600
theorem screenA606900Block09536_09600 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09536 screenA606900Boundary09600 screenA606900Rows09536_09600 :=
  screenA606900Block09536_09568.append screenA606900Block09568_09600

def screenA606900Rows09472_09600 : List CellEndpoint := screenA606900Rows09472_09536++screenA606900Rows09536_09600
theorem screenA606900Block09472_09600 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09472 screenA606900Boundary09600 screenA606900Rows09472_09600 :=
  screenA606900Block09472_09536.append screenA606900Block09536_09600

def screenA606900Rows09600_09664 : List CellEndpoint := screenA606900Rows09600_09632++screenA606900Rows09632_09664
theorem screenA606900Block09600_09664 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09600 screenA606900Boundary09664 screenA606900Rows09600_09664 :=
  screenA606900Block09600_09632.append screenA606900Block09632_09664

def screenA606900Rows09664_09728 : List CellEndpoint := screenA606900Rows09664_09696++screenA606900Rows09696_09728
theorem screenA606900Block09664_09728 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09664 screenA606900Boundary09728 screenA606900Rows09664_09728 :=
  screenA606900Block09664_09696.append screenA606900Block09696_09728

def screenA606900Rows09600_09728 : List CellEndpoint := screenA606900Rows09600_09664++screenA606900Rows09664_09728
theorem screenA606900Block09600_09728 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09600 screenA606900Boundary09728 screenA606900Rows09600_09728 :=
  screenA606900Block09600_09664.append screenA606900Block09664_09728

def screenA606900Rows09472_09728 : List CellEndpoint := screenA606900Rows09472_09600++screenA606900Rows09600_09728
theorem screenA606900Block09472_09728 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09472 screenA606900Boundary09728 screenA606900Rows09472_09728 :=
  screenA606900Block09472_09600.append screenA606900Block09600_09728

def screenA606900Rows09216_09728 : List CellEndpoint := screenA606900Rows09216_09472++screenA606900Rows09472_09728
theorem screenA606900Block09216_09728 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09216 screenA606900Boundary09728 screenA606900Rows09216_09728 :=
  screenA606900Block09216_09472.append screenA606900Block09472_09728

end V8.RealModel.ScreenGrid
