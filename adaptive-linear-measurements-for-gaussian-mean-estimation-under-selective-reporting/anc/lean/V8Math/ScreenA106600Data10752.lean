import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows10752_10784 : List CellEndpoint := [
  ⟨3237680,3543382⟩,
  ⟨3237625,3543333⟩,
  ⟨3237570,3543284⟩,
  ⟨3237515,3543235⟩,
  ⟨3237461,3543186⟩,
  ⟨3237406,3543137⟩,
  ⟨3237351,3543088⟩,
  ⟨3237297,3543039⟩,
  ⟨3237242,3542990⟩,
  ⟨3237187,3542941⟩,
  ⟨3237132,3542892⟩,
  ⟨3237078,3542843⟩,
  ⟨3237023,3542794⟩,
  ⟨3236968,3542745⟩,
  ⟨3236914,3542696⟩,
  ⟨3236859,3542647⟩,
  ⟨3236804,3542598⟩,
  ⟨3236750,3542549⟩,
  ⟨3236695,3542500⟩,
  ⟨3236640,3542451⟩,
  ⟨3236586,3542402⟩,
  ⟨3236531,3542353⟩,
  ⟨3236477,3542304⟩,
  ⟨3236422,3542255⟩,
  ⟨3236367,3542206⟩,
  ⟨3236313,3542157⟩,
  ⟨3236258,3542108⟩,
  ⟨3236203,3542059⟩,
  ⟨3236149,3542010⟩,
  ⟨3236094,3541961⟩,
  ⟨3236040,3541912⟩,
  ⟨3235985,3541863⟩
]

theorem screenA106600Block10752_10784 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10752 screenA106600Boundary10784 screenA106600Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10752 screenA106600Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10784_10816 : List CellEndpoint := [
  ⟨3235930,3541815⟩,
  ⟨3235876,3541766⟩,
  ⟨3235821,3541717⟩,
  ⟨3235767,3541668⟩,
  ⟨3235712,3541619⟩,
  ⟨3235657,3541570⟩,
  ⟨3235603,3541521⟩,
  ⟨3235548,3541472⟩,
  ⟨3235494,3541423⟩,
  ⟨3235439,3541374⟩,
  ⟨3235384,3541325⟩,
  ⟨3235330,3541277⟩,
  ⟨3235275,3541228⟩,
  ⟨3235221,3541179⟩,
  ⟨3235166,3541130⟩,
  ⟨3235112,3541081⟩,
  ⟨3235057,3541032⟩,
  ⟨3235003,3540983⟩,
  ⟨3234948,3540935⟩,
  ⟨3234894,3540886⟩,
  ⟨3234839,3540837⟩,
  ⟨3234784,3540788⟩,
  ⟨3234730,3540739⟩,
  ⟨3234675,3540690⟩,
  ⟨3234621,3540642⟩,
  ⟨3234566,3540593⟩,
  ⟨3234512,3540544⟩,
  ⟨3234457,3540495⟩,
  ⟨3234403,3540446⟩,
  ⟨3234348,3540397⟩,
  ⟨3234294,3540349⟩,
  ⟨3234239,3540300⟩
]

theorem screenA106600Block10784_10816 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10784 screenA106600Boundary10816 screenA106600Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10784 screenA106600Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10816_10848 : List CellEndpoint := [
  ⟨3234185,3540251⟩,
  ⟨3234130,3540202⟩,
  ⟨3234076,3540153⟩,
  ⟨3234022,3540105⟩,
  ⟨3233967,3540056⟩,
  ⟨3233913,3540007⟩,
  ⟨3233858,3539958⟩,
  ⟨3233804,3539910⟩,
  ⟨3233749,3539861⟩,
  ⟨3233695,3539812⟩,
  ⟨3233640,3539763⟩,
  ⟨3233586,3539714⟩,
  ⟨3233531,3539666⟩,
  ⟨3233477,3539617⟩,
  ⟨3233423,3539568⟩,
  ⟨3233368,3539519⟩,
  ⟨3233314,3539471⟩,
  ⟨3233259,3539422⟩,
  ⟨3233205,3539373⟩,
  ⟨3233151,3539325⟩,
  ⟨3233096,3539276⟩,
  ⟨3233042,3539227⟩,
  ⟨3232987,3539178⟩,
  ⟨3232933,3539130⟩,
  ⟨3232879,3539081⟩,
  ⟨3232824,3539032⟩,
  ⟨3232770,3538984⟩,
  ⟨3232715,3538935⟩,
  ⟨3232661,3538886⟩,
  ⟨3232607,3538838⟩,
  ⟨3232552,3538789⟩,
  ⟨3232498,3538740⟩
]

theorem screenA106600Block10816_10848 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10816 screenA106600Boundary10848 screenA106600Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10816 screenA106600Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10848_10880 : List CellEndpoint := [
  ⟨3232444,3538691⟩,
  ⟨3232389,3538643⟩,
  ⟨3232335,3538594⟩,
  ⟨3232281,3538545⟩,
  ⟨3232226,3538497⟩,
  ⟨3232172,3538448⟩,
  ⟨3232118,3538400⟩,
  ⟨3232063,3538351⟩,
  ⟨3232009,3538302⟩,
  ⟨3231955,3538254⟩,
  ⟨3231900,3538205⟩,
  ⟨3231846,3538156⟩,
  ⟨3231792,3538108⟩,
  ⟨3231737,3538059⟩,
  ⟨3231683,3538010⟩,
  ⟨3231629,3537962⟩,
  ⟨3231574,3537913⟩,
  ⟨3231520,3537865⟩,
  ⟨3231466,3537816⟩,
  ⟨3231412,3537767⟩,
  ⟨3231357,3537719⟩,
  ⟨3231303,3537670⟩,
  ⟨3231249,3537622⟩,
  ⟨3231194,3537573⟩,
  ⟨3231140,3537524⟩,
  ⟨3231086,3537476⟩,
  ⟨3231032,3537427⟩,
  ⟨3230977,3537379⟩,
  ⟨3230923,3537330⟩,
  ⟨3230869,3537282⟩,
  ⟨3230815,3537233⟩,
  ⟨3230760,3537185⟩
]

theorem screenA106600Block10848_10880 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10848 screenA106600Boundary10880 screenA106600Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10848 screenA106600Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10880_10912 : List CellEndpoint := [
  ⟨3230706,3537136⟩,
  ⟨3230652,3537087⟩,
  ⟨3230598,3537039⟩,
  ⟨3230543,3536990⟩,
  ⟨3230489,3536942⟩,
  ⟨3230435,3536893⟩,
  ⟨3230381,3536845⟩,
  ⟨3230327,3536796⟩,
  ⟨3230272,3536748⟩,
  ⟨3230218,3536699⟩,
  ⟨3230164,3536651⟩,
  ⟨3230110,3536602⟩,
  ⟨3230056,3536554⟩,
  ⟨3230001,3536505⟩,
  ⟨3229947,3536457⟩,
  ⟨3229893,3536408⟩,
  ⟨3229839,3536360⟩,
  ⟨3229785,3536311⟩,
  ⟨3229730,3536263⟩,
  ⟨3229676,3536214⟩,
  ⟨3229622,3536166⟩,
  ⟨3229568,3536117⟩,
  ⟨3229514,3536069⟩,
  ⟨3229460,3536020⟩,
  ⟨3229405,3535972⟩,
  ⟨3229351,3535923⟩,
  ⟨3229297,3535875⟩,
  ⟨3229243,3535827⟩,
  ⟨3229189,3535778⟩,
  ⟨3229135,3535730⟩,
  ⟨3229081,3535681⟩,
  ⟨3229027,3535633⟩
]

theorem screenA106600Block10880_10912 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10880 screenA106600Boundary10912 screenA106600Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10880 screenA106600Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10912_10944 : List CellEndpoint := [
  ⟨3228972,3535584⟩,
  ⟨3228918,3535536⟩,
  ⟨3228864,3535488⟩,
  ⟨3228810,3535439⟩,
  ⟨3228756,3535391⟩,
  ⟨3228702,3535342⟩,
  ⟨3228648,3535294⟩,
  ⟨3228594,3535246⟩,
  ⟨3228540,3535197⟩,
  ⟨3228485,3535149⟩,
  ⟨3228431,3535100⟩,
  ⟨3228377,3535052⟩,
  ⟨3228323,3535004⟩,
  ⟨3228269,3534955⟩,
  ⟨3228215,3534907⟩,
  ⟨3228161,3534858⟩,
  ⟨3228107,3534810⟩,
  ⟨3228053,3534762⟩,
  ⟨3227999,3534713⟩,
  ⟨3227945,3534665⟩,
  ⟨3227891,3534617⟩,
  ⟨3227837,3534568⟩,
  ⟨3227783,3534520⟩,
  ⟨3227729,3534472⟩,
  ⟨3227675,3534423⟩,
  ⟨3227621,3534375⟩,
  ⟨3227567,3534327⟩,
  ⟨3227513,3534278⟩,
  ⟨3227459,3534230⟩,
  ⟨3227405,3534182⟩,
  ⟨3227351,3534133⟩,
  ⟨3227297,3534085⟩
]

theorem screenA106600Block10912_10944 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10912 screenA106600Boundary10944 screenA106600Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10912 screenA106600Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10944_10976 : List CellEndpoint := [
  ⟨3227243,3534037⟩,
  ⟨3227189,3533988⟩,
  ⟨3227135,3533940⟩,
  ⟨3227081,3533892⟩,
  ⟨3227027,3533844⟩,
  ⟨3226973,3533795⟩,
  ⟨3226919,3533747⟩,
  ⟨3226865,3533699⟩,
  ⟨3226811,3533651⟩,
  ⟨3226757,3533602⟩,
  ⟨3226703,3533554⟩,
  ⟨3226649,3533506⟩,
  ⟨3226595,3533457⟩,
  ⟨3226541,3533409⟩,
  ⟨3226487,3533361⟩,
  ⟨3226433,3533313⟩,
  ⟨3226379,3533264⟩,
  ⟨3226325,3533216⟩,
  ⟨3226271,3533168⟩,
  ⟨3226217,3533120⟩,
  ⟨3226163,3533072⟩,
  ⟨3226109,3533023⟩,
  ⟨3226056,3532975⟩,
  ⟨3226002,3532927⟩,
  ⟨3225948,3532879⟩,
  ⟨3225894,3532830⟩,
  ⟨3225840,3532782⟩,
  ⟨3225786,3532734⟩,
  ⟨3225732,3532686⟩,
  ⟨3225678,3532638⟩,
  ⟨3225624,3532589⟩,
  ⟨3225570,3532541⟩
]

theorem screenA106600Block10944_10976 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10944 screenA106600Boundary10976 screenA106600Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10944 screenA106600Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10976_11008 : List CellEndpoint := [
  ⟨3225517,3532493⟩,
  ⟨3225463,3532445⟩,
  ⟨3225409,3532397⟩,
  ⟨3225355,3532349⟩,
  ⟨3225301,3532300⟩,
  ⟨3225247,3532252⟩,
  ⟨3225193,3532204⟩,
  ⟨3225140,3532156⟩,
  ⟨3225086,3532108⟩,
  ⟨3225032,3532060⟩,
  ⟨3224978,3532012⟩,
  ⟨3224924,3531963⟩,
  ⟨3224870,3531915⟩,
  ⟨3224817,3531867⟩,
  ⟨3224763,3531819⟩,
  ⟨3224709,3531771⟩,
  ⟨3224655,3531723⟩,
  ⟨3224601,3531675⟩,
  ⟨3224547,3531627⟩,
  ⟨3224494,3531578⟩,
  ⟨3224440,3531530⟩,
  ⟨3224386,3531482⟩,
  ⟨3224332,3531434⟩,
  ⟨3224278,3531386⟩,
  ⟨3224225,3531338⟩,
  ⟨3224171,3531290⟩,
  ⟨3224117,3531242⟩,
  ⟨3224063,3531194⟩,
  ⟨3224009,3531146⟩,
  ⟨3223956,3531098⟩,
  ⟨3223902,3531049⟩,
  ⟨3223848,3531001⟩
]

theorem screenA106600Block10976_11008 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10976 screenA106600Boundary11008 screenA106600Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 10976 screenA106600Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11008_11040 : List CellEndpoint := [
  ⟨3223794,3530953⟩,
  ⟨3223741,3530905⟩,
  ⟨3223687,3530857⟩,
  ⟨3223633,3530809⟩,
  ⟨3223579,3530761⟩,
  ⟨3223526,3530713⟩,
  ⟨3223472,3530665⟩,
  ⟨3223418,3530617⟩,
  ⟨3223364,3530569⟩,
  ⟨3223311,3530521⟩,
  ⟨3223257,3530473⟩,
  ⟨3223203,3530425⟩,
  ⟨3223150,3530377⟩,
  ⟨3223096,3530329⟩,
  ⟨3223042,3530281⟩,
  ⟨3222988,3530233⟩,
  ⟨3222935,3530185⟩,
  ⟨3222881,3530137⟩,
  ⟨3222827,3530089⟩,
  ⟨3222774,3530041⟩,
  ⟨3222720,3529993⟩,
  ⟨3222666,3529945⟩,
  ⟨3222613,3529897⟩,
  ⟨3222559,3529849⟩,
  ⟨3222505,3529801⟩,
  ⟨3222452,3529753⟩,
  ⟨3222398,3529705⟩,
  ⟨3222344,3529657⟩,
  ⟨3222291,3529609⟩,
  ⟨3222237,3529561⟩,
  ⟨3222183,3529513⟩,
  ⟨3222130,3529465⟩
]

theorem screenA106600Block11008_11040 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11008 screenA106600Boundary11040 screenA106600Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11008 screenA106600Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11040_11072 : List CellEndpoint := [
  ⟨3222076,3529417⟩,
  ⟨3222022,3529369⟩,
  ⟨3221969,3529322⟩,
  ⟨3221915,3529274⟩,
  ⟨3221861,3529226⟩,
  ⟨3221808,3529178⟩,
  ⟨3221754,3529130⟩,
  ⟨3221701,3529082⟩,
  ⟨3221647,3529034⟩,
  ⟨3221593,3528986⟩,
  ⟨3221540,3528938⟩,
  ⟨3221486,3528890⟩,
  ⟨3221432,3528842⟩,
  ⟨3221379,3528795⟩,
  ⟨3221325,3528747⟩,
  ⟨3221272,3528699⟩,
  ⟨3221218,3528651⟩,
  ⟨3221165,3528603⟩,
  ⟨3221111,3528555⟩,
  ⟨3221057,3528507⟩,
  ⟨3221004,3528459⟩,
  ⟨3220950,3528412⟩,
  ⟨3220897,3528364⟩,
  ⟨3220843,3528316⟩,
  ⟨3220790,3528268⟩,
  ⟨3220736,3528220⟩,
  ⟨3220682,3528172⟩,
  ⟨3220629,3528124⟩,
  ⟨3220575,3528077⟩,
  ⟨3220522,3528029⟩,
  ⟨3220468,3527981⟩,
  ⟨3220415,3527933⟩
]

theorem screenA106600Block11040_11072 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11040 screenA106600Boundary11072 screenA106600Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11040 screenA106600Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11072_11104 : List CellEndpoint := [
  ⟨3220361,3527885⟩,
  ⟨3220308,3527838⟩,
  ⟨3220254,3527790⟩,
  ⟨3220201,3527742⟩,
  ⟨3220147,3527694⟩,
  ⟨3220094,3527646⟩,
  ⟨3220040,3527599⟩,
  ⟨3219987,3527551⟩,
  ⟨3219933,3527503⟩,
  ⟨3219880,3527455⟩,
  ⟨3219826,3527407⟩,
  ⟨3219773,3527360⟩,
  ⟨3219719,3527312⟩,
  ⟨3219666,3527264⟩,
  ⟨3219612,3527216⟩,
  ⟨3219559,3527169⟩,
  ⟨3219505,3527121⟩,
  ⟨3219452,3527073⟩,
  ⟨3219398,3527025⟩,
  ⟨3219345,3526978⟩,
  ⟨3219291,3526930⟩,
  ⟨3219238,3526882⟩,
  ⟨3219184,3526834⟩,
  ⟨3219131,3526787⟩,
  ⟨3219078,3526739⟩,
  ⟨3219024,3526691⟩,
  ⟨3218971,3526643⟩,
  ⟨3218917,3526596⟩,
  ⟨3218864,3526548⟩,
  ⟨3218810,3526500⟩,
  ⟨3218757,3526453⟩,
  ⟨3218704,3526405⟩
]

theorem screenA106600Block11072_11104 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11072 screenA106600Boundary11104 screenA106600Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11072 screenA106600Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11104_11136 : List CellEndpoint := [
  ⟨3218650,3526357⟩,
  ⟨3218597,3526309⟩,
  ⟨3218543,3526262⟩,
  ⟨3218490,3526214⟩,
  ⟨3218437,3526166⟩,
  ⟨3218383,3526119⟩,
  ⟨3218330,3526071⟩,
  ⟨3218276,3526023⟩,
  ⟨3218223,3525976⟩,
  ⟨3218170,3525928⟩,
  ⟨3218116,3525880⟩,
  ⟨3218063,3525833⟩,
  ⟨3218010,3525785⟩,
  ⟨3217956,3525737⟩,
  ⟨3217903,3525690⟩,
  ⟨3217850,3525642⟩,
  ⟨3217796,3525594⟩,
  ⟨3217743,3525547⟩,
  ⟨3217689,3525499⟩,
  ⟨3217636,3525452⟩,
  ⟨3217583,3525404⟩,
  ⟨3217529,3525356⟩,
  ⟨3217476,3525309⟩,
  ⟨3217423,3525261⟩,
  ⟨3217369,3525214⟩,
  ⟨3217316,3525166⟩,
  ⟨3217263,3525118⟩,
  ⟨3217210,3525071⟩,
  ⟨3217156,3525023⟩,
  ⟨3217103,3524976⟩,
  ⟨3217050,3524928⟩,
  ⟨3216996,3524880⟩
]

theorem screenA106600Block11104_11136 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11104 screenA106600Boundary11136 screenA106600Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11104 screenA106600Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11136_11168 : List CellEndpoint := [
  ⟨3216943,3524833⟩,
  ⟨3216890,3524785⟩,
  ⟨3216836,3524738⟩,
  ⟨3216783,3524690⟩,
  ⟨3216730,3524642⟩,
  ⟨3216677,3524595⟩,
  ⟨3216623,3524547⟩,
  ⟨3216570,3524500⟩,
  ⟨3216517,3524452⟩,
  ⟨3216463,3524405⟩,
  ⟨3216410,3524357⟩,
  ⟨3216357,3524310⟩,
  ⟨3216304,3524262⟩,
  ⟨3216250,3524215⟩,
  ⟨3216197,3524167⟩,
  ⟨3216144,3524120⟩,
  ⟨3216091,3524072⟩,
  ⟨3216037,3524024⟩,
  ⟨3215984,3523977⟩,
  ⟨3215931,3523929⟩,
  ⟨3215878,3523882⟩,
  ⟨3215825,3523834⟩,
  ⟨3215771,3523787⟩,
  ⟨3215718,3523739⟩,
  ⟨3215665,3523692⟩,
  ⟨3215612,3523644⟩,
  ⟨3215558,3523597⟩,
  ⟨3215505,3523550⟩,
  ⟨3215452,3523502⟩,
  ⟨3215399,3523455⟩,
  ⟨3215346,3523407⟩,
  ⟨3215292,3523360⟩
]

theorem screenA106600Block11136_11168 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11136 screenA106600Boundary11168 screenA106600Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11136 screenA106600Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11168_11200 : List CellEndpoint := [
  ⟨3215239,3523312⟩,
  ⟨3215186,3523265⟩,
  ⟨3215133,3523217⟩,
  ⟨3215080,3523170⟩,
  ⟨3215027,3523122⟩,
  ⟨3214973,3523075⟩,
  ⟨3214920,3523027⟩,
  ⟨3214867,3522980⟩,
  ⟨3214814,3522933⟩,
  ⟨3214761,3522885⟩,
  ⟨3214708,3522838⟩,
  ⟨3214654,3522790⟩,
  ⟨3214601,3522743⟩,
  ⟨3214548,3522696⟩,
  ⟨3214495,3522648⟩,
  ⟨3214442,3522601⟩,
  ⟨3214389,3522553⟩,
  ⟨3214336,3522506⟩,
  ⟨3214283,3522458⟩,
  ⟨3214229,3522411⟩,
  ⟨3214176,3522364⟩,
  ⟨3214123,3522316⟩,
  ⟨3214070,3522269⟩,
  ⟨3214017,3522222⟩,
  ⟨3213964,3522174⟩,
  ⟨3213911,3522127⟩,
  ⟨3213858,3522079⟩,
  ⟨3213805,3522032⟩,
  ⟨3213752,3521985⟩,
  ⟨3213699,3521937⟩,
  ⟨3213645,3521890⟩,
  ⟨3213592,3521843⟩
]

theorem screenA106600Block11168_11200 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11168 screenA106600Boundary11200 screenA106600Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11168 screenA106600Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11200_11232 : List CellEndpoint := [
  ⟨3213539,3521795⟩,
  ⟨3213486,3521748⟩,
  ⟨3213433,3521701⟩,
  ⟨3213380,3521653⟩,
  ⟨3213327,3521606⟩,
  ⟨3213274,3521559⟩,
  ⟨3213221,3521511⟩,
  ⟨3213168,3521464⟩,
  ⟨3213115,3521417⟩,
  ⟨3213062,3521369⟩,
  ⟨3213009,3521322⟩,
  ⟨3212956,3521275⟩,
  ⟨3212903,3521228⟩,
  ⟨3212850,3521180⟩,
  ⟨3212797,3521133⟩,
  ⟨3212744,3521086⟩,
  ⟨3212691,3521038⟩,
  ⟨3212638,3520991⟩,
  ⟨3212585,3520944⟩,
  ⟨3212532,3520897⟩,
  ⟨3212479,3520849⟩,
  ⟨3212426,3520802⟩,
  ⟨3212373,3520755⟩,
  ⟨3212320,3520707⟩,
  ⟨3212267,3520660⟩,
  ⟨3212214,3520613⟩,
  ⟨3212161,3520566⟩,
  ⟨3212108,3520518⟩,
  ⟨3212055,3520471⟩,
  ⟨3212002,3520424⟩,
  ⟨3211949,3520377⟩,
  ⟨3211896,3520330⟩
]

theorem screenA106600Block11200_11232 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11200 screenA106600Boundary11232 screenA106600Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11200 screenA106600Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11232_11264 : List CellEndpoint := [
  ⟨3211843,3520282⟩,
  ⟨3211790,3520235⟩,
  ⟨3211737,3520188⟩,
  ⟨3211684,3520141⟩,
  ⟨3211631,3520093⟩,
  ⟨3211579,3520046⟩,
  ⟨3211526,3519999⟩,
  ⟨3211473,3519952⟩,
  ⟨3211420,3519905⟩,
  ⟨3211367,3519857⟩,
  ⟨3211314,3519810⟩,
  ⟨3211261,3519763⟩,
  ⟨3211208,3519716⟩,
  ⟨3211155,3519669⟩,
  ⟨3211102,3519621⟩,
  ⟨3211049,3519574⟩,
  ⟨3210996,3519527⟩,
  ⟨3210944,3519480⟩,
  ⟨3210891,3519433⟩,
  ⟨3210838,3519386⟩,
  ⟨3210785,3519339⟩,
  ⟨3210732,3519291⟩,
  ⟨3210679,3519244⟩,
  ⟨3210626,3519197⟩,
  ⟨3210573,3519150⟩,
  ⟨3210520,3519103⟩,
  ⟨3210468,3519056⟩,
  ⟨3210415,3519009⟩,
  ⟨3210362,3518961⟩,
  ⟨3210309,3518914⟩,
  ⟨3210256,3518867⟩,
  ⟨3210203,3518820⟩
]

theorem screenA106600Block11232_11264 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11232 screenA106600Boundary11264 screenA106600Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11232 screenA106600Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows10752_10816 : List CellEndpoint := screenA106600Rows10752_10784++screenA106600Rows10784_10816
theorem screenA106600Block10752_10816 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10752 screenA106600Boundary10816 screenA106600Rows10752_10816 :=
  screenA106600Block10752_10784.append screenA106600Block10784_10816

def screenA106600Rows10816_10880 : List CellEndpoint := screenA106600Rows10816_10848++screenA106600Rows10848_10880
theorem screenA106600Block10816_10880 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10816 screenA106600Boundary10880 screenA106600Rows10816_10880 :=
  screenA106600Block10816_10848.append screenA106600Block10848_10880

def screenA106600Rows10752_10880 : List CellEndpoint := screenA106600Rows10752_10816++screenA106600Rows10816_10880
theorem screenA106600Block10752_10880 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10752 screenA106600Boundary10880 screenA106600Rows10752_10880 :=
  screenA106600Block10752_10816.append screenA106600Block10816_10880

def screenA106600Rows10880_10944 : List CellEndpoint := screenA106600Rows10880_10912++screenA106600Rows10912_10944
theorem screenA106600Block10880_10944 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10880 screenA106600Boundary10944 screenA106600Rows10880_10944 :=
  screenA106600Block10880_10912.append screenA106600Block10912_10944

def screenA106600Rows10944_11008 : List CellEndpoint := screenA106600Rows10944_10976++screenA106600Rows10976_11008
theorem screenA106600Block10944_11008 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10944 screenA106600Boundary11008 screenA106600Rows10944_11008 :=
  screenA106600Block10944_10976.append screenA106600Block10976_11008

def screenA106600Rows10880_11008 : List CellEndpoint := screenA106600Rows10880_10944++screenA106600Rows10944_11008
theorem screenA106600Block10880_11008 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10880 screenA106600Boundary11008 screenA106600Rows10880_11008 :=
  screenA106600Block10880_10944.append screenA106600Block10944_11008

def screenA106600Rows10752_11008 : List CellEndpoint := screenA106600Rows10752_10880++screenA106600Rows10880_11008
theorem screenA106600Block10752_11008 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10752 screenA106600Boundary11008 screenA106600Rows10752_11008 :=
  screenA106600Block10752_10880.append screenA106600Block10880_11008

def screenA106600Rows11008_11072 : List CellEndpoint := screenA106600Rows11008_11040++screenA106600Rows11040_11072
theorem screenA106600Block11008_11072 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11008 screenA106600Boundary11072 screenA106600Rows11008_11072 :=
  screenA106600Block11008_11040.append screenA106600Block11040_11072

def screenA106600Rows11072_11136 : List CellEndpoint := screenA106600Rows11072_11104++screenA106600Rows11104_11136
theorem screenA106600Block11072_11136 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11072 screenA106600Boundary11136 screenA106600Rows11072_11136 :=
  screenA106600Block11072_11104.append screenA106600Block11104_11136

def screenA106600Rows11008_11136 : List CellEndpoint := screenA106600Rows11008_11072++screenA106600Rows11072_11136
theorem screenA106600Block11008_11136 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11008 screenA106600Boundary11136 screenA106600Rows11008_11136 :=
  screenA106600Block11008_11072.append screenA106600Block11072_11136

def screenA106600Rows11136_11200 : List CellEndpoint := screenA106600Rows11136_11168++screenA106600Rows11168_11200
theorem screenA106600Block11136_11200 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11136 screenA106600Boundary11200 screenA106600Rows11136_11200 :=
  screenA106600Block11136_11168.append screenA106600Block11168_11200

def screenA106600Rows11200_11264 : List CellEndpoint := screenA106600Rows11200_11232++screenA106600Rows11232_11264
theorem screenA106600Block11200_11264 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11200 screenA106600Boundary11264 screenA106600Rows11200_11264 :=
  screenA106600Block11200_11232.append screenA106600Block11232_11264

def screenA106600Rows11136_11264 : List CellEndpoint := screenA106600Rows11136_11200++screenA106600Rows11200_11264
theorem screenA106600Block11136_11264 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11136 screenA106600Boundary11264 screenA106600Rows11136_11264 :=
  screenA106600Block11136_11200.append screenA106600Block11200_11264

def screenA106600Rows11008_11264 : List CellEndpoint := screenA106600Rows11008_11136++screenA106600Rows11136_11264
theorem screenA106600Block11008_11264 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11008 screenA106600Boundary11264 screenA106600Rows11008_11264 :=
  screenA106600Block11008_11136.append screenA106600Block11136_11264

def screenA106600Rows10752_11264 : List CellEndpoint := screenA106600Rows10752_11008++screenA106600Rows11008_11264
theorem screenA106600Block10752_11264 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10752 screenA106600Boundary11264 screenA106600Rows10752_11264 :=
  screenA106600Block10752_11008.append screenA106600Block11008_11264

end V8.RealModel.ScreenGrid
