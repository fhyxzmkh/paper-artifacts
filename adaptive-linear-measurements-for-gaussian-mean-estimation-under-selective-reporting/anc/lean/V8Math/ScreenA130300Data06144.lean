import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows06144_06176 : List CellEndpoint := [
  ⟨3604829,3881109⟩,
  ⟨3604744,3881030⟩,
  ⟨3604660,3880951⟩,
  ⟨3604575,3880872⟩,
  ⟨3604490,3880793⟩,
  ⟨3604405,3880713⟩,
  ⟨3604321,3880634⟩,
  ⟨3604236,3880555⟩,
  ⟨3604151,3880476⟩,
  ⟨3604067,3880397⟩,
  ⟨3603982,3880318⟩,
  ⟨3603897,3880239⟩,
  ⟨3603813,3880160⟩,
  ⟨3603728,3880081⟩,
  ⟨3603643,3880002⟩,
  ⟨3603559,3879923⟩,
  ⟨3603474,3879844⟩,
  ⟨3603390,3879765⟩,
  ⟨3603305,3879686⟩,
  ⟨3603220,3879607⟩,
  ⟨3603136,3879528⟩,
  ⟨3603051,3879449⟩,
  ⟨3602967,3879370⟩,
  ⟨3602882,3879292⟩,
  ⟨3602798,3879213⟩,
  ⟨3602713,3879134⟩,
  ⟨3602629,3879055⟩,
  ⟨3602544,3878976⟩,
  ⟨3602460,3878897⟩,
  ⟨3602375,3878818⟩,
  ⟨3602291,3878740⟩,
  ⟨3602207,3878661⟩
]

theorem screenA130300Block06144_06176 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06144 screenA130300Boundary06176 screenA130300Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6144 screenA130300Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06176_06208 : List CellEndpoint := [
  ⟨3602122,3878582⟩,
  ⟨3602038,3878503⟩,
  ⟨3601953,3878424⟩,
  ⟨3601869,3878346⟩,
  ⟨3601785,3878267⟩,
  ⟨3601700,3878188⟩,
  ⟨3601616,3878109⟩,
  ⟨3601532,3878031⟩,
  ⟨3601447,3877952⟩,
  ⟨3601363,3877873⟩,
  ⟨3601279,3877795⟩,
  ⟨3601194,3877716⟩,
  ⟨3601110,3877637⟩,
  ⟨3601026,3877559⟩,
  ⟨3600942,3877480⟩,
  ⟨3600857,3877401⟩,
  ⟨3600773,3877323⟩,
  ⟨3600689,3877244⟩,
  ⟨3600605,3877166⟩,
  ⟨3600521,3877087⟩,
  ⟨3600436,3877008⟩,
  ⟨3600352,3876930⟩,
  ⟨3600268,3876851⟩,
  ⟨3600184,3876773⟩,
  ⟨3600100,3876694⟩,
  ⟨3600016,3876616⟩,
  ⟨3599932,3876537⟩,
  ⟨3599847,3876459⟩,
  ⟨3599763,3876380⟩,
  ⟨3599679,3876302⟩,
  ⟨3599595,3876223⟩,
  ⟨3599511,3876145⟩
]

theorem screenA130300Block06176_06208 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06176 screenA130300Boundary06208 screenA130300Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6176 screenA130300Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06208_06240 : List CellEndpoint := [
  ⟨3599427,3876066⟩,
  ⟨3599343,3875988⟩,
  ⟨3599259,3875910⟩,
  ⟨3599175,3875831⟩,
  ⟨3599091,3875753⟩,
  ⟨3599007,3875674⟩,
  ⟨3598923,3875596⟩,
  ⟨3598839,3875518⟩,
  ⟨3598755,3875439⟩,
  ⟨3598671,3875361⟩,
  ⟨3598587,3875283⟩,
  ⟨3598503,3875204⟩,
  ⟨3598419,3875126⟩,
  ⟨3598336,3875048⟩,
  ⟨3598252,3874969⟩,
  ⟨3598168,3874891⟩,
  ⟨3598084,3874813⟩,
  ⟨3598000,3874735⟩,
  ⟨3597916,3874656⟩,
  ⟨3597832,3874578⟩,
  ⟨3597749,3874500⟩,
  ⟨3597665,3874422⟩,
  ⟨3597581,3874344⟩,
  ⟨3597497,3874265⟩,
  ⟨3597414,3874187⟩,
  ⟨3597330,3874109⟩,
  ⟨3597246,3874031⟩,
  ⟨3597162,3873953⟩,
  ⟨3597079,3873875⟩,
  ⟨3596995,3873797⟩,
  ⟨3596911,3873718⟩,
  ⟨3596828,3873640⟩
]

theorem screenA130300Block06208_06240 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06208 screenA130300Boundary06240 screenA130300Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6208 screenA130300Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06240_06272 : List CellEndpoint := [
  ⟨3596744,3873562⟩,
  ⟨3596660,3873484⟩,
  ⟨3596577,3873406⟩,
  ⟨3596493,3873328⟩,
  ⟨3596409,3873250⟩,
  ⟨3596326,3873172⟩,
  ⟨3596242,3873094⟩,
  ⟨3596158,3873016⟩,
  ⟨3596075,3872938⟩,
  ⟨3595991,3872860⟩,
  ⟨3595908,3872782⟩,
  ⟨3595824,3872704⟩,
  ⟨3595741,3872626⟩,
  ⟨3595657,3872548⟩,
  ⟨3595574,3872470⟩,
  ⟨3595490,3872392⟩,
  ⟨3595407,3872315⟩,
  ⟨3595323,3872237⟩,
  ⟨3595240,3872159⟩,
  ⟨3595156,3872081⟩,
  ⟨3595073,3872003⟩,
  ⟨3594989,3871925⟩,
  ⟨3594906,3871847⟩,
  ⟨3594823,3871770⟩,
  ⟨3594739,3871692⟩,
  ⟨3594656,3871614⟩,
  ⟨3594572,3871536⟩,
  ⟨3594489,3871458⟩,
  ⟨3594406,3871381⟩,
  ⟨3594322,3871303⟩,
  ⟨3594239,3871225⟩,
  ⟨3594156,3871147⟩
]

theorem screenA130300Block06240_06272 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06240 screenA130300Boundary06272 screenA130300Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6240 screenA130300Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06272_06304 : List CellEndpoint := [
  ⟨3594073,3871070⟩,
  ⟨3593989,3870992⟩,
  ⟨3593906,3870914⟩,
  ⟨3593823,3870836⟩,
  ⟨3593739,3870759⟩,
  ⟨3593656,3870681⟩,
  ⟨3593573,3870603⟩,
  ⟨3593490,3870526⟩,
  ⟨3593406,3870448⟩,
  ⟨3593323,3870371⟩,
  ⟨3593240,3870293⟩,
  ⟨3593157,3870215⟩,
  ⟨3593074,3870138⟩,
  ⟨3592991,3870060⟩,
  ⟨3592907,3869983⟩,
  ⟨3592824,3869905⟩,
  ⟨3592741,3869827⟩,
  ⟨3592658,3869750⟩,
  ⟨3592575,3869672⟩,
  ⟨3592492,3869595⟩,
  ⟨3592409,3869517⟩,
  ⟨3592326,3869440⟩,
  ⟨3592243,3869362⟩,
  ⟨3592160,3869285⟩,
  ⟨3592077,3869207⟩,
  ⟨3591994,3869130⟩,
  ⟨3591911,3869053⟩,
  ⟨3591828,3868975⟩,
  ⟨3591745,3868898⟩,
  ⟨3591662,3868820⟩,
  ⟨3591579,3868743⟩,
  ⟨3591496,3868666⟩
]

theorem screenA130300Block06272_06304 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06272 screenA130300Boundary06304 screenA130300Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6272 screenA130300Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06304_06336 : List CellEndpoint := [
  ⟨3591413,3868588⟩,
  ⟨3591330,3868511⟩,
  ⟨3591247,3868433⟩,
  ⟨3591164,3868356⟩,
  ⟨3591081,3868279⟩,
  ⟨3590998,3868201⟩,
  ⟨3590915,3868124⟩,
  ⟨3590832,3868047⟩,
  ⟨3590749,3867970⟩,
  ⟨3590667,3867892⟩,
  ⟨3590584,3867815⟩,
  ⟨3590501,3867738⟩,
  ⟨3590418,3867660⟩,
  ⟨3590335,3867583⟩,
  ⟨3590253,3867506⟩,
  ⟨3590170,3867429⟩,
  ⟨3590087,3867352⟩,
  ⟨3590004,3867274⟩,
  ⟨3589921,3867197⟩,
  ⟨3589839,3867120⟩,
  ⟨3589756,3867043⟩,
  ⟨3589673,3866966⟩,
  ⟨3589591,3866889⟩,
  ⟨3589508,3866811⟩,
  ⟨3589425,3866734⟩,
  ⟨3589343,3866657⟩,
  ⟨3589260,3866580⟩,
  ⟨3589177,3866503⟩,
  ⟨3589095,3866426⟩,
  ⟨3589012,3866349⟩,
  ⟨3588929,3866272⟩,
  ⟨3588847,3866195⟩
]

theorem screenA130300Block06304_06336 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06304 screenA130300Boundary06336 screenA130300Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6304 screenA130300Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06336_06368 : List CellEndpoint := [
  ⟨3588764,3866118⟩,
  ⟨3588682,3866041⟩,
  ⟨3588599,3865964⟩,
  ⟨3588516,3865887⟩,
  ⟨3588434,3865810⟩,
  ⟨3588351,3865733⟩,
  ⟨3588269,3865656⟩,
  ⟨3588186,3865579⟩,
  ⟨3588104,3865502⟩,
  ⟨3588021,3865425⟩,
  ⟨3587939,3865348⟩,
  ⟨3587856,3865271⟩,
  ⟨3587774,3865194⟩,
  ⟨3587692,3865117⟩,
  ⟨3587609,3865041⟩,
  ⟨3587527,3864964⟩,
  ⟨3587444,3864887⟩,
  ⟨3587362,3864810⟩,
  ⟨3587280,3864733⟩,
  ⟨3587197,3864656⟩,
  ⟨3587115,3864579⟩,
  ⟨3587032,3864503⟩,
  ⟨3586950,3864426⟩,
  ⟨3586868,3864349⟩,
  ⟨3586785,3864272⟩,
  ⟨3586703,3864196⟩,
  ⟨3586621,3864119⟩,
  ⟨3586539,3864042⟩,
  ⟨3586456,3863965⟩,
  ⟨3586374,3863889⟩,
  ⟨3586292,3863812⟩,
  ⟨3586210,3863735⟩
]

theorem screenA130300Block06336_06368 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06336 screenA130300Boundary06368 screenA130300Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6336 screenA130300Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06368_06400 : List CellEndpoint := [
  ⟨3586127,3863659⟩,
  ⟨3586045,3863582⟩,
  ⟨3585963,3863505⟩,
  ⟨3585881,3863429⟩,
  ⟨3585798,3863352⟩,
  ⟨3585716,3863275⟩,
  ⟨3585634,3863199⟩,
  ⟨3585552,3863122⟩,
  ⟨3585470,3863045⟩,
  ⟨3585388,3862969⟩,
  ⟨3585306,3862892⟩,
  ⟨3585223,3862816⟩,
  ⟨3585141,3862739⟩,
  ⟨3585059,3862663⟩,
  ⟨3584977,3862586⟩,
  ⟨3584895,3862510⟩,
  ⟨3584813,3862433⟩,
  ⟨3584731,3862356⟩,
  ⟨3584649,3862280⟩,
  ⟨3584567,3862204⟩,
  ⟨3584485,3862127⟩,
  ⟨3584403,3862051⟩,
  ⟨3584321,3861974⟩,
  ⟨3584239,3861898⟩,
  ⟨3584157,3861821⟩,
  ⟨3584075,3861745⟩,
  ⟨3583993,3861668⟩,
  ⟨3583911,3861592⟩,
  ⟨3583829,3861516⟩,
  ⟨3583747,3861439⟩,
  ⟨3583665,3861363⟩,
  ⟨3583583,3861287⟩
]

theorem screenA130300Block06368_06400 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06368 screenA130300Boundary06400 screenA130300Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6368 screenA130300Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06400_06432 : List CellEndpoint := [
  ⟨3583502,3861210⟩,
  ⟨3583420,3861134⟩,
  ⟨3583338,3861058⟩,
  ⟨3583256,3860981⟩,
  ⟨3583174,3860905⟩,
  ⟨3583092,3860829⟩,
  ⟨3583010,3860752⟩,
  ⟨3582929,3860676⟩,
  ⟨3582847,3860600⟩,
  ⟨3582765,3860524⟩,
  ⟨3582683,3860447⟩,
  ⟨3582601,3860371⟩,
  ⟨3582520,3860295⟩,
  ⟨3582438,3860219⟩,
  ⟨3582356,3860142⟩,
  ⟨3582275,3860066⟩,
  ⟨3582193,3859990⟩,
  ⟨3582111,3859914⟩,
  ⟨3582029,3859838⟩,
  ⟨3581948,3859762⟩,
  ⟨3581866,3859685⟩,
  ⟨3581784,3859609⟩,
  ⟨3581703,3859533⟩,
  ⟨3581621,3859457⟩,
  ⟨3581540,3859381⟩,
  ⟨3581458,3859305⟩,
  ⟨3581376,3859229⟩,
  ⟨3581295,3859153⟩,
  ⟨3581213,3859077⟩,
  ⟨3581132,3859001⟩,
  ⟨3581050,3858925⟩,
  ⟨3580968,3858849⟩
]

theorem screenA130300Block06400_06432 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06400 screenA130300Boundary06432 screenA130300Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6400 screenA130300Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06432_06464 : List CellEndpoint := [
  ⟨3580887,3858773⟩,
  ⟨3580805,3858697⟩,
  ⟨3580724,3858621⟩,
  ⟨3580642,3858545⟩,
  ⟨3580561,3858469⟩,
  ⟨3580479,3858393⟩,
  ⟨3580398,3858317⟩,
  ⟨3580316,3858241⟩,
  ⟨3580235,3858165⟩,
  ⟨3580154,3858089⟩,
  ⟨3580072,3858013⟩,
  ⟨3579991,3857937⟩,
  ⟨3579909,3857861⟩,
  ⟨3579828,3857785⟩,
  ⟨3579747,3857710⟩,
  ⟨3579665,3857634⟩,
  ⟨3579584,3857558⟩,
  ⟨3579502,3857482⟩,
  ⟨3579421,3857406⟩,
  ⟨3579340,3857330⟩,
  ⟨3579258,3857255⟩,
  ⟨3579177,3857179⟩,
  ⟨3579096,3857103⟩,
  ⟨3579015,3857027⟩,
  ⟨3578933,3856952⟩,
  ⟨3578852,3856876⟩,
  ⟨3578771,3856800⟩,
  ⟨3578690,3856724⟩,
  ⟨3578608,3856649⟩,
  ⟨3578527,3856573⟩,
  ⟨3578446,3856497⟩,
  ⟨3578365,3856422⟩
]

theorem screenA130300Block06432_06464 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06432 screenA130300Boundary06464 screenA130300Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6432 screenA130300Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06464_06496 : List CellEndpoint := [
  ⟨3578283,3856346⟩,
  ⟨3578202,3856270⟩,
  ⟨3578121,3856195⟩,
  ⟨3578040,3856119⟩,
  ⟨3577959,3856043⟩,
  ⟨3577878,3855968⟩,
  ⟨3577797,3855892⟩,
  ⟨3577715,3855816⟩,
  ⟨3577634,3855741⟩,
  ⟨3577553,3855665⟩,
  ⟨3577472,3855590⟩,
  ⟨3577391,3855514⟩,
  ⟨3577310,3855439⟩,
  ⟨3577229,3855363⟩,
  ⟨3577148,3855287⟩,
  ⟨3577067,3855212⟩,
  ⟨3576986,3855136⟩,
  ⟨3576905,3855061⟩,
  ⟨3576824,3854985⟩,
  ⟨3576743,3854910⟩,
  ⟨3576662,3854835⟩,
  ⟨3576581,3854759⟩,
  ⟨3576500,3854684⟩,
  ⟨3576419,3854608⟩,
  ⟨3576338,3854533⟩,
  ⟨3576257,3854457⟩,
  ⟨3576176,3854382⟩,
  ⟨3576095,3854307⟩,
  ⟨3576014,3854231⟩,
  ⟨3575933,3854156⟩,
  ⟨3575853,3854080⟩,
  ⟨3575772,3854005⟩
]

theorem screenA130300Block06464_06496 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06464 screenA130300Boundary06496 screenA130300Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6464 screenA130300Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06496_06528 : List CellEndpoint := [
  ⟨3575691,3853930⟩,
  ⟨3575610,3853854⟩,
  ⟨3575529,3853779⟩,
  ⟨3575448,3853704⟩,
  ⟨3575368,3853628⟩,
  ⟨3575287,3853553⟩,
  ⟨3575206,3853478⟩,
  ⟨3575125,3853403⟩,
  ⟨3575044,3853327⟩,
  ⟨3574964,3853252⟩,
  ⟨3574883,3853177⟩,
  ⟨3574802,3853102⟩,
  ⟨3574721,3853026⟩,
  ⟨3574641,3852951⟩,
  ⟨3574560,3852876⟩,
  ⟨3574479,3852801⟩,
  ⟨3574399,3852726⟩,
  ⟨3574318,3852650⟩,
  ⟨3574237,3852575⟩,
  ⟨3574157,3852500⟩,
  ⟨3574076,3852425⟩,
  ⟨3573995,3852350⟩,
  ⟨3573915,3852275⟩,
  ⟨3573834,3852200⟩,
  ⟨3573753,3852124⟩,
  ⟨3573673,3852049⟩,
  ⟨3573592,3851974⟩,
  ⟨3573512,3851899⟩,
  ⟨3573431,3851824⟩,
  ⟨3573351,3851749⟩,
  ⟨3573270,3851674⟩,
  ⟨3573190,3851599⟩
]

theorem screenA130300Block06496_06528 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06496 screenA130300Boundary06528 screenA130300Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6496 screenA130300Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06528_06560 : List CellEndpoint := [
  ⟨3573109,3851524⟩,
  ⟨3573029,3851449⟩,
  ⟨3572948,3851374⟩,
  ⟨3572868,3851299⟩,
  ⟨3572787,3851224⟩,
  ⟨3572707,3851149⟩,
  ⟨3572626,3851074⟩,
  ⟨3572546,3850999⟩,
  ⟨3572465,3850924⟩,
  ⟨3572385,3850849⟩,
  ⟨3572304,3850774⟩,
  ⟨3572224,3850700⟩,
  ⟨3572144,3850625⟩,
  ⟨3572063,3850550⟩,
  ⟨3571983,3850475⟩,
  ⟨3571903,3850400⟩,
  ⟨3571822,3850325⟩,
  ⟨3571742,3850250⟩,
  ⟨3571662,3850175⟩,
  ⟨3571581,3850101⟩,
  ⟨3571501,3850026⟩,
  ⟨3571421,3849951⟩,
  ⟨3571340,3849876⟩,
  ⟨3571260,3849801⟩,
  ⟨3571180,3849727⟩,
  ⟨3571100,3849652⟩,
  ⟨3571019,3849577⟩,
  ⟨3570939,3849502⟩,
  ⟨3570859,3849428⟩,
  ⟨3570779,3849353⟩,
  ⟨3570698,3849278⟩,
  ⟨3570618,3849204⟩
]

theorem screenA130300Block06528_06560 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06528 screenA130300Boundary06560 screenA130300Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6528 screenA130300Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06560_06592 : List CellEndpoint := [
  ⟨3570538,3849129⟩,
  ⟨3570458,3849054⟩,
  ⟨3570378,3848979⟩,
  ⟨3570298,3848905⟩,
  ⟨3570217,3848830⟩,
  ⟨3570137,3848756⟩,
  ⟨3570057,3848681⟩,
  ⟨3569977,3848606⟩,
  ⟨3569897,3848532⟩,
  ⟨3569817,3848457⟩,
  ⟨3569737,3848382⟩,
  ⟨3569657,3848308⟩,
  ⟨3569577,3848233⟩,
  ⟨3569497,3848159⟩,
  ⟨3569417,3848084⟩,
  ⟨3569337,3848010⟩,
  ⟨3569257,3847935⟩,
  ⟨3569177,3847861⟩,
  ⟨3569097,3847786⟩,
  ⟨3569017,3847712⟩,
  ⟨3568937,3847637⟩,
  ⟨3568857,3847563⟩,
  ⟨3568777,3847488⟩,
  ⟨3568697,3847414⟩,
  ⟨3568617,3847339⟩,
  ⟨3568537,3847265⟩,
  ⟨3568457,3847190⟩,
  ⟨3568377,3847116⟩,
  ⟨3568297,3847041⟩,
  ⟨3568217,3846967⟩,
  ⟨3568137,3846893⟩,
  ⟨3568058,3846818⟩
]

theorem screenA130300Block06560_06592 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06560 screenA130300Boundary06592 screenA130300Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6560 screenA130300Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06592_06624 : List CellEndpoint := [
  ⟨3567978,3846744⟩,
  ⟨3567898,3846670⟩,
  ⟨3567818,3846595⟩,
  ⟨3567738,3846521⟩,
  ⟨3567658,3846447⟩,
  ⟨3567579,3846372⟩,
  ⟨3567499,3846298⟩,
  ⟨3567419,3846224⟩,
  ⟨3567339,3846149⟩,
  ⟨3567259,3846075⟩,
  ⟨3567180,3846001⟩,
  ⟨3567100,3845927⟩,
  ⟨3567020,3845852⟩,
  ⟨3566940,3845778⟩,
  ⟨3566861,3845704⟩,
  ⟨3566781,3845630⟩,
  ⟨3566701,3845555⟩,
  ⟨3566622,3845481⟩,
  ⟨3566542,3845407⟩,
  ⟨3566462,3845333⟩,
  ⟨3566383,3845259⟩,
  ⟨3566303,3845184⟩,
  ⟨3566223,3845110⟩,
  ⟨3566144,3845036⟩,
  ⟨3566064,3844962⟩,
  ⟨3565985,3844888⟩,
  ⟨3565905,3844814⟩,
  ⟨3565825,3844740⟩,
  ⟨3565746,3844666⟩,
  ⟨3565666,3844591⟩,
  ⟨3565587,3844517⟩,
  ⟨3565507,3844443⟩
]

theorem screenA130300Block06592_06624 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06592 screenA130300Boundary06624 screenA130300Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6592 screenA130300Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06624_06656 : List CellEndpoint := [
  ⟨3565428,3844369⟩,
  ⟨3565348,3844295⟩,
  ⟨3565269,3844221⟩,
  ⟨3565189,3844147⟩,
  ⟨3565110,3844073⟩,
  ⟨3565030,3843999⟩,
  ⟨3564951,3843925⟩,
  ⟨3564871,3843851⟩,
  ⟨3564792,3843777⟩,
  ⟨3564712,3843703⟩,
  ⟨3564633,3843629⟩,
  ⟨3564554,3843555⟩,
  ⟨3564474,3843481⟩,
  ⟨3564395,3843407⟩,
  ⟨3564315,3843334⟩,
  ⟨3564236,3843260⟩,
  ⟨3564157,3843186⟩,
  ⟨3564077,3843112⟩,
  ⟨3563998,3843038⟩,
  ⟨3563919,3842964⟩,
  ⟨3563839,3842890⟩,
  ⟨3563760,3842816⟩,
  ⟨3563681,3842743⟩,
  ⟨3563601,3842669⟩,
  ⟨3563522,3842595⟩,
  ⟨3563443,3842521⟩,
  ⟨3563364,3842447⟩,
  ⟨3563284,3842374⟩,
  ⟨3563205,3842300⟩,
  ⟨3563126,3842226⟩,
  ⟨3563047,3842152⟩,
  ⟨3562967,3842079⟩
]

theorem screenA130300Block06624_06656 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06624 screenA130300Boundary06656 screenA130300Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6624 screenA130300Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06144_06208 : List CellEndpoint := screenA130300Rows06144_06176++screenA130300Rows06176_06208
theorem screenA130300Block06144_06208 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06144 screenA130300Boundary06208 screenA130300Rows06144_06208 :=
  screenA130300Block06144_06176.append screenA130300Block06176_06208

def screenA130300Rows06208_06272 : List CellEndpoint := screenA130300Rows06208_06240++screenA130300Rows06240_06272
theorem screenA130300Block06208_06272 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06208 screenA130300Boundary06272 screenA130300Rows06208_06272 :=
  screenA130300Block06208_06240.append screenA130300Block06240_06272

def screenA130300Rows06144_06272 : List CellEndpoint := screenA130300Rows06144_06208++screenA130300Rows06208_06272
theorem screenA130300Block06144_06272 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06144 screenA130300Boundary06272 screenA130300Rows06144_06272 :=
  screenA130300Block06144_06208.append screenA130300Block06208_06272

def screenA130300Rows06272_06336 : List CellEndpoint := screenA130300Rows06272_06304++screenA130300Rows06304_06336
theorem screenA130300Block06272_06336 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06272 screenA130300Boundary06336 screenA130300Rows06272_06336 :=
  screenA130300Block06272_06304.append screenA130300Block06304_06336

def screenA130300Rows06336_06400 : List CellEndpoint := screenA130300Rows06336_06368++screenA130300Rows06368_06400
theorem screenA130300Block06336_06400 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06336 screenA130300Boundary06400 screenA130300Rows06336_06400 :=
  screenA130300Block06336_06368.append screenA130300Block06368_06400

def screenA130300Rows06272_06400 : List CellEndpoint := screenA130300Rows06272_06336++screenA130300Rows06336_06400
theorem screenA130300Block06272_06400 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06272 screenA130300Boundary06400 screenA130300Rows06272_06400 :=
  screenA130300Block06272_06336.append screenA130300Block06336_06400

def screenA130300Rows06144_06400 : List CellEndpoint := screenA130300Rows06144_06272++screenA130300Rows06272_06400
theorem screenA130300Block06144_06400 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06144 screenA130300Boundary06400 screenA130300Rows06144_06400 :=
  screenA130300Block06144_06272.append screenA130300Block06272_06400

def screenA130300Rows06400_06464 : List CellEndpoint := screenA130300Rows06400_06432++screenA130300Rows06432_06464
theorem screenA130300Block06400_06464 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06400 screenA130300Boundary06464 screenA130300Rows06400_06464 :=
  screenA130300Block06400_06432.append screenA130300Block06432_06464

def screenA130300Rows06464_06528 : List CellEndpoint := screenA130300Rows06464_06496++screenA130300Rows06496_06528
theorem screenA130300Block06464_06528 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06464 screenA130300Boundary06528 screenA130300Rows06464_06528 :=
  screenA130300Block06464_06496.append screenA130300Block06496_06528

def screenA130300Rows06400_06528 : List CellEndpoint := screenA130300Rows06400_06464++screenA130300Rows06464_06528
theorem screenA130300Block06400_06528 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06400 screenA130300Boundary06528 screenA130300Rows06400_06528 :=
  screenA130300Block06400_06464.append screenA130300Block06464_06528

def screenA130300Rows06528_06592 : List CellEndpoint := screenA130300Rows06528_06560++screenA130300Rows06560_06592
theorem screenA130300Block06528_06592 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06528 screenA130300Boundary06592 screenA130300Rows06528_06592 :=
  screenA130300Block06528_06560.append screenA130300Block06560_06592

def screenA130300Rows06592_06656 : List CellEndpoint := screenA130300Rows06592_06624++screenA130300Rows06624_06656
theorem screenA130300Block06592_06656 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06592 screenA130300Boundary06656 screenA130300Rows06592_06656 :=
  screenA130300Block06592_06624.append screenA130300Block06624_06656

def screenA130300Rows06528_06656 : List CellEndpoint := screenA130300Rows06528_06592++screenA130300Rows06592_06656
theorem screenA130300Block06528_06656 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06528 screenA130300Boundary06656 screenA130300Rows06528_06656 :=
  screenA130300Block06528_06592.append screenA130300Block06592_06656

def screenA130300Rows06400_06656 : List CellEndpoint := screenA130300Rows06400_06528++screenA130300Rows06528_06656
theorem screenA130300Block06400_06656 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06400 screenA130300Boundary06656 screenA130300Rows06400_06656 :=
  screenA130300Block06400_06528.append screenA130300Block06528_06656

def screenA130300Rows06144_06656 : List CellEndpoint := screenA130300Rows06144_06400++screenA130300Rows06400_06656
theorem screenA130300Block06144_06656 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06144 screenA130300Boundary06656 screenA130300Rows06144_06656 :=
  screenA130300Block06144_06400.append screenA130300Block06400_06656

end V8.RealModel.ScreenGrid
