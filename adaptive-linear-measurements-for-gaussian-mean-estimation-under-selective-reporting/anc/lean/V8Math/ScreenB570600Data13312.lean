import V8Math.ScreenB570600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB570600Rows13312_13344 : List CellEndpoint := [
  ⟨3603979,3884751⟩,
  ⟨3603938,3884714⟩,
  ⟨3603898,3884678⟩,
  ⟨3603858,3884641⟩,
  ⟨3603817,3884605⟩,
  ⟨3603777,3884568⟩,
  ⟨3603736,3884532⟩,
  ⟨3603696,3884495⟩,
  ⟨3603656,3884459⟩,
  ⟨3603615,3884422⟩,
  ⟨3603575,3884386⟩,
  ⟨3603534,3884349⟩,
  ⟨3603494,3884313⟩,
  ⟨3603454,3884276⟩,
  ⟨3603413,3884240⟩,
  ⟨3603373,3884203⟩,
  ⟨3603332,3884167⟩,
  ⟨3603292,3884131⟩,
  ⟨3603252,3884094⟩,
  ⟨3603211,3884058⟩,
  ⟨3603171,3884021⟩,
  ⟨3603131,3883985⟩,
  ⟨3603090,3883948⟩,
  ⟨3603050,3883912⟩,
  ⟨3603009,3883875⟩,
  ⟨3602969,3883839⟩,
  ⟨3602929,3883802⟩,
  ⟨3602888,3883766⟩,
  ⟨3602848,3883730⟩,
  ⟨3602808,3883693⟩,
  ⟨3602767,3883657⟩,
  ⟨3602727,3883620⟩
]

theorem screenB570600Block13312_13344 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13312 screenB570600Boundary13344 screenB570600Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13312 screenB570600Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13344_13376 : List CellEndpoint := [
  ⟨3602687,3883584⟩,
  ⟨3602646,3883547⟩,
  ⟨3602606,3883511⟩,
  ⟨3602566,3883475⟩,
  ⟨3602525,3883438⟩,
  ⟨3602485,3883402⟩,
  ⟨3602445,3883365⟩,
  ⟨3602404,3883329⟩,
  ⟨3602364,3883293⟩,
  ⟨3602324,3883256⟩,
  ⟨3602283,3883220⟩,
  ⟨3602243,3883183⟩,
  ⟨3602203,3883147⟩,
  ⟨3602162,3883111⟩,
  ⟨3602122,3883074⟩,
  ⟨3602082,3883038⟩,
  ⟨3602041,3883001⟩,
  ⟨3602001,3882965⟩,
  ⟨3601961,3882929⟩,
  ⟨3601920,3882892⟩,
  ⟨3601880,3882856⟩,
  ⟨3601840,3882819⟩,
  ⟨3601800,3882783⟩,
  ⟨3601759,3882747⟩,
  ⟨3601719,3882710⟩,
  ⟨3601679,3882674⟩,
  ⟨3601638,3882638⟩,
  ⟨3601598,3882601⟩,
  ⟨3601558,3882565⟩,
  ⟨3601518,3882529⟩,
  ⟨3601477,3882492⟩,
  ⟨3601437,3882456⟩
]

theorem screenB570600Block13344_13376 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13344 screenB570600Boundary13376 screenB570600Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13344 screenB570600Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13376_13408 : List CellEndpoint := [
  ⟨3601397,3882420⟩,
  ⟨3601356,3882383⟩,
  ⟨3601316,3882347⟩,
  ⟨3601276,3882310⟩,
  ⟨3601236,3882274⟩,
  ⟨3601195,3882238⟩,
  ⟨3601155,3882201⟩,
  ⟨3601115,3882165⟩,
  ⟨3601075,3882129⟩,
  ⟨3601034,3882092⟩,
  ⟨3600994,3882056⟩,
  ⟨3600954,3882020⟩,
  ⟨3600914,3881984⟩,
  ⟨3600873,3881947⟩,
  ⟨3600833,3881911⟩,
  ⟨3600793,3881875⟩,
  ⟨3600753,3881838⟩,
  ⟨3600713,3881802⟩,
  ⟨3600672,3881766⟩,
  ⟨3600632,3881729⟩,
  ⟨3600592,3881693⟩,
  ⟨3600552,3881657⟩,
  ⟨3600511,3881620⟩,
  ⟨3600471,3881584⟩,
  ⟨3600431,3881548⟩,
  ⟨3600391,3881512⟩,
  ⟨3600351,3881475⟩,
  ⟨3600310,3881439⟩,
  ⟨3600270,3881403⟩,
  ⟨3600230,3881366⟩,
  ⟨3600190,3881330⟩,
  ⟨3600150,3881294⟩
]

theorem screenB570600Block13376_13408 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13376 screenB570600Boundary13408 screenB570600Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13376 screenB570600Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13408_13440 : List CellEndpoint := [
  ⟨3600109,3881258⟩,
  ⟨3600069,3881221⟩,
  ⟨3600029,3881185⟩,
  ⟨3599989,3881149⟩,
  ⟨3599949,3881113⟩,
  ⟨3599908,3881076⟩,
  ⟨3599868,3881040⟩,
  ⟨3599828,3881004⟩,
  ⟨3599788,3880968⟩,
  ⟨3599748,3880931⟩,
  ⟨3599707,3880895⟩,
  ⟨3599667,3880859⟩,
  ⟨3599627,3880823⟩,
  ⟨3599587,3880786⟩,
  ⟨3599547,3880750⟩,
  ⟨3599507,3880714⟩,
  ⟨3599466,3880678⟩,
  ⟨3599426,3880641⟩,
  ⟨3599386,3880605⟩,
  ⟨3599346,3880569⟩,
  ⟨3599306,3880533⟩,
  ⟨3599266,3880496⟩,
  ⟨3599226,3880460⟩,
  ⟨3599185,3880424⟩,
  ⟨3599145,3880388⟩,
  ⟨3599105,3880352⟩,
  ⟨3599065,3880315⟩,
  ⟨3599025,3880279⟩,
  ⟨3598985,3880243⟩,
  ⟨3598945,3880207⟩,
  ⟨3598904,3880171⟩,
  ⟨3598864,3880134⟩
]

theorem screenB570600Block13408_13440 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13408 screenB570600Boundary13440 screenB570600Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13408 screenB570600Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13440_13472 : List CellEndpoint := [
  ⟨3598824,3880098⟩,
  ⟨3598784,3880062⟩,
  ⟨3598744,3880026⟩,
  ⟨3598704,3879990⟩,
  ⟨3598664,3879953⟩,
  ⟨3598624,3879917⟩,
  ⟨3598584,3879881⟩,
  ⟨3598543,3879845⟩,
  ⟨3598503,3879809⟩,
  ⟨3598463,3879773⟩,
  ⟨3598423,3879736⟩,
  ⟨3598383,3879700⟩,
  ⟨3598343,3879664⟩,
  ⟨3598303,3879628⟩,
  ⟨3598263,3879592⟩,
  ⟨3598223,3879556⟩,
  ⟨3598183,3879519⟩,
  ⟨3598143,3879483⟩,
  ⟨3598103,3879447⟩,
  ⟨3598062,3879411⟩,
  ⟨3598022,3879375⟩,
  ⟨3597982,3879339⟩,
  ⟨3597942,3879302⟩,
  ⟨3597902,3879266⟩,
  ⟨3597862,3879230⟩,
  ⟨3597822,3879194⟩,
  ⟨3597782,3879158⟩,
  ⟨3597742,3879122⟩,
  ⟨3597702,3879086⟩,
  ⟨3597662,3879050⟩,
  ⟨3597622,3879013⟩,
  ⟨3597582,3878977⟩
]

theorem screenB570600Block13440_13472 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13440 screenB570600Boundary13472 screenB570600Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13440 screenB570600Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13472_13504 : List CellEndpoint := [
  ⟨3597542,3878941⟩,
  ⟨3597502,3878905⟩,
  ⟨3597462,3878869⟩,
  ⟨3597422,3878833⟩,
  ⟨3597381,3878797⟩,
  ⟨3597341,3878761⟩,
  ⟨3597301,3878725⟩,
  ⟨3597261,3878688⟩,
  ⟨3597221,3878652⟩,
  ⟨3597181,3878616⟩,
  ⟨3597141,3878580⟩,
  ⟨3597101,3878544⟩,
  ⟨3597061,3878508⟩,
  ⟨3597021,3878472⟩,
  ⟨3596981,3878436⟩,
  ⟨3596941,3878400⟩,
  ⟨3596901,3878364⟩,
  ⟨3596861,3878328⟩,
  ⟨3596821,3878291⟩,
  ⟨3596781,3878255⟩,
  ⟨3596741,3878219⟩,
  ⟨3596701,3878183⟩,
  ⟨3596661,3878147⟩,
  ⟨3596621,3878111⟩,
  ⟨3596581,3878075⟩,
  ⟨3596541,3878039⟩,
  ⟨3596501,3878003⟩,
  ⟨3596461,3877967⟩,
  ⟨3596421,3877931⟩,
  ⟨3596381,3877895⟩,
  ⟨3596341,3877859⟩,
  ⟨3596301,3877823⟩
]

theorem screenB570600Block13472_13504 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13472 screenB570600Boundary13504 screenB570600Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13472 screenB570600Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13504_13536 : List CellEndpoint := [
  ⟨3596261,3877787⟩,
  ⟨3596221,3877751⟩,
  ⟨3596181,3877715⟩,
  ⟨3596141,3877679⟩,
  ⟨3596102,3877642⟩,
  ⟨3596062,3877606⟩,
  ⟨3596022,3877570⟩,
  ⟨3595982,3877534⟩,
  ⟨3595942,3877498⟩,
  ⟨3595902,3877462⟩,
  ⟨3595862,3877426⟩,
  ⟨3595822,3877390⟩,
  ⟨3595782,3877354⟩,
  ⟨3595742,3877318⟩,
  ⟨3595702,3877282⟩,
  ⟨3595662,3877246⟩,
  ⟨3595622,3877210⟩,
  ⟨3595582,3877174⟩,
  ⟨3595542,3877138⟩,
  ⟨3595502,3877102⟩,
  ⟨3595462,3877066⟩,
  ⟨3595423,3877030⟩,
  ⟨3595383,3876994⟩,
  ⟨3595343,3876958⟩,
  ⟨3595303,3876922⟩,
  ⟨3595263,3876886⟩,
  ⟨3595223,3876850⟩,
  ⟨3595183,3876814⟩,
  ⟨3595143,3876778⟩,
  ⟨3595103,3876742⟩,
  ⟨3595063,3876706⟩,
  ⟨3595023,3876670⟩
]

theorem screenB570600Block13504_13536 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13504 screenB570600Boundary13536 screenB570600Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13504 screenB570600Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13536_13568 : List CellEndpoint := [
  ⟨3594984,3876635⟩,
  ⟨3594944,3876599⟩,
  ⟨3594904,3876563⟩,
  ⟨3594864,3876527⟩,
  ⟨3594824,3876491⟩,
  ⟨3594784,3876455⟩,
  ⟨3594744,3876419⟩,
  ⟨3594704,3876383⟩,
  ⟨3594664,3876347⟩,
  ⟨3594625,3876311⟩,
  ⟨3594585,3876275⟩,
  ⟨3594545,3876239⟩,
  ⟨3594505,3876203⟩,
  ⟨3594465,3876167⟩,
  ⟨3594425,3876131⟩,
  ⟨3594385,3876095⟩,
  ⟨3594345,3876059⟩,
  ⟨3594306,3876023⟩,
  ⟨3594266,3875988⟩,
  ⟨3594226,3875952⟩,
  ⟨3594186,3875916⟩,
  ⟨3594146,3875880⟩,
  ⟨3594106,3875844⟩,
  ⟨3594067,3875808⟩,
  ⟨3594027,3875772⟩,
  ⟨3593987,3875736⟩,
  ⟨3593947,3875700⟩,
  ⟨3593907,3875664⟩,
  ⟨3593867,3875628⟩,
  ⟨3593827,3875592⟩,
  ⟨3593788,3875557⟩,
  ⟨3593748,3875521⟩
]

theorem screenB570600Block13536_13568 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13536 screenB570600Boundary13568 screenB570600Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13536 screenB570600Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13568_13600 : List CellEndpoint := [
  ⟨3593708,3875485⟩,
  ⟨3593668,3875449⟩,
  ⟨3593628,3875413⟩,
  ⟨3593589,3875377⟩,
  ⟨3593549,3875341⟩,
  ⟨3593509,3875305⟩,
  ⟨3593469,3875269⟩,
  ⟨3593429,3875234⟩,
  ⟨3593390,3875198⟩,
  ⟨3593350,3875162⟩,
  ⟨3593310,3875126⟩,
  ⟨3593270,3875090⟩,
  ⟨3593230,3875054⟩,
  ⟨3593191,3875018⟩,
  ⟨3593151,3874983⟩,
  ⟨3593111,3874947⟩,
  ⟨3593071,3874911⟩,
  ⟨3593031,3874875⟩,
  ⟨3592992,3874839⟩,
  ⟨3592952,3874803⟩,
  ⟨3592912,3874767⟩,
  ⟨3592872,3874732⟩,
  ⟨3592832,3874696⟩,
  ⟨3592793,3874660⟩,
  ⟨3592753,3874624⟩,
  ⟨3592713,3874588⟩,
  ⟨3592673,3874552⟩,
  ⟨3592634,3874517⟩,
  ⟨3592594,3874481⟩,
  ⟨3592554,3874445⟩,
  ⟨3592514,3874409⟩,
  ⟨3592475,3874373⟩
]

theorem screenB570600Block13568_13600 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13568 screenB570600Boundary13600 screenB570600Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13568 screenB570600Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13600_13632 : List CellEndpoint := [
  ⟨3592435,3874337⟩,
  ⟨3592395,3874302⟩,
  ⟨3592355,3874266⟩,
  ⟨3592316,3874230⟩,
  ⟨3592276,3874194⟩,
  ⟨3592236,3874158⟩,
  ⟨3592196,3874123⟩,
  ⟨3592157,3874087⟩,
  ⟨3592117,3874051⟩,
  ⟨3592077,3874015⟩,
  ⟨3592038,3873979⟩,
  ⟨3591998,3873944⟩,
  ⟨3591958,3873908⟩,
  ⟨3591918,3873872⟩,
  ⟨3591879,3873836⟩,
  ⟨3591839,3873801⟩,
  ⟨3591799,3873765⟩,
  ⟨3591760,3873729⟩,
  ⟨3591720,3873693⟩,
  ⟨3591680,3873657⟩,
  ⟨3591640,3873622⟩,
  ⟨3591601,3873586⟩,
  ⟨3591561,3873550⟩,
  ⟨3591521,3873514⟩,
  ⟨3591482,3873479⟩,
  ⟨3591442,3873443⟩,
  ⟨3591402,3873407⟩,
  ⟨3591363,3873371⟩,
  ⟨3591323,3873336⟩,
  ⟨3591283,3873300⟩,
  ⟨3591244,3873264⟩,
  ⟨3591204,3873228⟩
]

theorem screenB570600Block13600_13632 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13600 screenB570600Boundary13632 screenB570600Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13600 screenB570600Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13632_13664 : List CellEndpoint := [
  ⟨3591164,3873193⟩,
  ⟨3591125,3873157⟩,
  ⟨3591085,3873121⟩,
  ⟨3591045,3873085⟩,
  ⟨3591006,3873050⟩,
  ⟨3590966,3873014⟩,
  ⟨3590926,3872978⟩,
  ⟨3590887,3872942⟩,
  ⟨3590847,3872907⟩,
  ⟨3590807,3872871⟩,
  ⟨3590768,3872835⟩,
  ⟨3590728,3872800⟩,
  ⟨3590688,3872764⟩,
  ⟨3590649,3872728⟩,
  ⟨3590609,3872692⟩,
  ⟨3590569,3872657⟩,
  ⟨3590530,3872621⟩,
  ⟨3590490,3872585⟩,
  ⟨3590450,3872550⟩,
  ⟨3590411,3872514⟩,
  ⟨3590371,3872478⟩,
  ⟨3590331,3872443⟩,
  ⟨3590292,3872407⟩,
  ⟨3590252,3872371⟩,
  ⟨3590213,3872335⟩,
  ⟨3590173,3872300⟩,
  ⟨3590133,3872264⟩,
  ⟨3590094,3872228⟩,
  ⟨3590054,3872193⟩,
  ⟨3590015,3872157⟩,
  ⟨3589975,3872121⟩,
  ⟨3589935,3872086⟩
]

theorem screenB570600Block13632_13664 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13632 screenB570600Boundary13664 screenB570600Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13632 screenB570600Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13664_13696 : List CellEndpoint := [
  ⟨3589896,3872050⟩,
  ⟨3589856,3872014⟩,
  ⟨3589816,3871979⟩,
  ⟨3589777,3871943⟩,
  ⟨3589737,3871907⟩,
  ⟨3589698,3871872⟩,
  ⟨3589658,3871836⟩,
  ⟨3589619,3871800⟩,
  ⟨3589579,3871765⟩,
  ⟨3589539,3871729⟩,
  ⟨3589500,3871693⟩,
  ⟨3589460,3871658⟩,
  ⟨3589421,3871622⟩,
  ⟨3589381,3871587⟩,
  ⟨3589341,3871551⟩,
  ⟨3589302,3871515⟩,
  ⟨3589262,3871480⟩,
  ⟨3589223,3871444⟩,
  ⟨3589183,3871408⟩,
  ⟨3589144,3871373⟩,
  ⟨3589104,3871337⟩,
  ⟨3589065,3871302⟩,
  ⟨3589025,3871266⟩,
  ⟨3588985,3871230⟩,
  ⟨3588946,3871195⟩,
  ⟨3588906,3871159⟩,
  ⟨3588867,3871123⟩,
  ⟨3588827,3871088⟩,
  ⟨3588788,3871052⟩,
  ⟨3588748,3871017⟩,
  ⟨3588709,3870981⟩,
  ⟨3588669,3870945⟩
]

theorem screenB570600Block13664_13696 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13664 screenB570600Boundary13696 screenB570600Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13664 screenB570600Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13696_13728 : List CellEndpoint := [
  ⟨3588630,3870910⟩,
  ⟨3588590,3870874⟩,
  ⟨3588550,3870839⟩,
  ⟨3588511,3870803⟩,
  ⟨3588471,3870768⟩,
  ⟨3588432,3870732⟩,
  ⟨3588392,3870696⟩,
  ⟨3588353,3870661⟩,
  ⟨3588313,3870625⟩,
  ⟨3588274,3870590⟩,
  ⟨3588234,3870554⟩,
  ⟨3588195,3870518⟩,
  ⟨3588155,3870483⟩,
  ⟨3588116,3870447⟩,
  ⟨3588076,3870412⟩,
  ⟨3588037,3870376⟩,
  ⟨3587997,3870341⟩,
  ⟨3587958,3870305⟩,
  ⟨3587918,3870270⟩,
  ⟨3587879,3870234⟩,
  ⟨3587839,3870198⟩,
  ⟨3587800,3870163⟩,
  ⟨3587760,3870127⟩,
  ⟨3587721,3870092⟩,
  ⟨3587681,3870056⟩,
  ⟨3587642,3870021⟩,
  ⟨3587602,3869985⟩,
  ⟨3587563,3869950⟩,
  ⟨3587524,3869914⟩,
  ⟨3587484,3869879⟩,
  ⟨3587445,3869843⟩,
  ⟨3587405,3869808⟩
]

theorem screenB570600Block13696_13728 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13696 screenB570600Boundary13728 screenB570600Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13696 screenB570600Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13728_13760 : List CellEndpoint := [
  ⟨3587366,3869772⟩,
  ⟨3587326,3869737⟩,
  ⟨3587287,3869701⟩,
  ⟨3587247,3869666⟩,
  ⟨3587208,3869630⟩,
  ⟨3587168,3869594⟩,
  ⟨3587129,3869559⟩,
  ⟨3587090,3869523⟩,
  ⟨3587050,3869488⟩,
  ⟨3587011,3869452⟩,
  ⟨3586971,3869417⟩,
  ⟨3586932,3869381⟩,
  ⟨3586892,3869346⟩,
  ⟨3586853,3869311⟩,
  ⟨3586814,3869275⟩,
  ⟨3586774,3869240⟩,
  ⟨3586735,3869204⟩,
  ⟨3586695,3869169⟩,
  ⟨3586656,3869133⟩,
  ⟨3586616,3869098⟩,
  ⟨3586577,3869062⟩,
  ⟨3586538,3869027⟩,
  ⟨3586498,3868991⟩,
  ⟨3586459,3868956⟩,
  ⟨3586419,3868920⟩,
  ⟨3586380,3868885⟩,
  ⟨3586341,3868849⟩,
  ⟨3586301,3868814⟩,
  ⟨3586262,3868778⟩,
  ⟨3586222,3868743⟩,
  ⟨3586183,3868708⟩,
  ⟨3586144,3868672⟩
]

theorem screenB570600Block13728_13760 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13728 screenB570600Boundary13760 screenB570600Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13728 screenB570600Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13760_13792 : List CellEndpoint := [
  ⟨3586104,3868637⟩,
  ⟨3586065,3868601⟩,
  ⟨3586026,3868566⟩,
  ⟨3585986,3868530⟩,
  ⟨3585947,3868495⟩,
  ⟨3585907,3868459⟩,
  ⟨3585868,3868424⟩,
  ⟨3585829,3868389⟩,
  ⟨3585789,3868353⟩,
  ⟨3585750,3868318⟩,
  ⟨3585711,3868282⟩,
  ⟨3585671,3868247⟩,
  ⟨3585632,3868211⟩,
  ⟨3585592,3868176⟩,
  ⟨3585553,3868141⟩,
  ⟨3585514,3868105⟩,
  ⟨3585474,3868070⟩,
  ⟨3585435,3868034⟩,
  ⟨3585396,3867999⟩,
  ⟨3585356,3867964⟩,
  ⟨3585317,3867928⟩,
  ⟨3585278,3867893⟩,
  ⟨3585238,3867857⟩,
  ⟨3585199,3867822⟩,
  ⟨3585160,3867787⟩,
  ⟨3585120,3867751⟩,
  ⟨3585081,3867716⟩,
  ⟨3585042,3867680⟩,
  ⟨3585002,3867645⟩,
  ⟨3584963,3867610⟩,
  ⟨3584924,3867574⟩,
  ⟨3584885,3867539⟩
]

theorem screenB570600Block13760_13792 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13760 screenB570600Boundary13792 screenB570600Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13760 screenB570600Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13792_13824 : List CellEndpoint := [
  ⟨3584845,3867503⟩,
  ⟨3584806,3867468⟩,
  ⟨3584767,3867433⟩,
  ⟨3584727,3867397⟩,
  ⟨3584688,3867362⟩,
  ⟨3584649,3867327⟩,
  ⟨3584609,3867291⟩,
  ⟨3584570,3867256⟩,
  ⟨3584531,3867221⟩,
  ⟨3584491,3867185⟩,
  ⟨3584452,3867150⟩,
  ⟨3584413,3867115⟩,
  ⟨3584374,3867079⟩,
  ⟨3584334,3867044⟩,
  ⟨3584295,3867008⟩,
  ⟨3584256,3866973⟩,
  ⟨3584216,3866938⟩,
  ⟨3584177,3866902⟩,
  ⟨3584138,3866867⟩,
  ⟨3584099,3866832⟩,
  ⟨3584059,3866796⟩,
  ⟨3584020,3866761⟩,
  ⟨3583981,3866726⟩,
  ⟨3583942,3866691⟩,
  ⟨3583902,3866655⟩,
  ⟨3583863,3866620⟩,
  ⟨3583824,3866585⟩,
  ⟨3583784,3866549⟩,
  ⟨3583745,3866514⟩,
  ⟨3583706,3866479⟩,
  ⟨3583667,3866443⟩,
  ⟨3583627,3866408⟩
]

theorem screenB570600Block13792_13824 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13792 screenB570600Boundary13824 screenB570600Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13792 screenB570600Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13824_13856 : List CellEndpoint := [
  ⟨3583588,3866373⟩,
  ⟨3583549,3866337⟩,
  ⟨3583510,3866302⟩,
  ⟨3583470,3866267⟩,
  ⟨3583431,3866232⟩,
  ⟨3583392,3866196⟩,
  ⟨3583353,3866161⟩,
  ⟨3583314,3866126⟩,
  ⟨3583274,3866090⟩,
  ⟨3583235,3866055⟩,
  ⟨3583196,3866020⟩,
  ⟨3583157,3865985⟩,
  ⟨3583117,3865949⟩,
  ⟨3583078,3865914⟩,
  ⟨3583039,3865879⟩,
  ⟨3583000,3865843⟩,
  ⟨3582961,3865808⟩,
  ⟨3582921,3865773⟩,
  ⟨3582882,3865738⟩,
  ⟨3582843,3865702⟩,
  ⟨3582804,3865667⟩,
  ⟨3582765,3865632⟩,
  ⟨3582725,3865597⟩,
  ⟨3582686,3865561⟩,
  ⟨3582647,3865526⟩,
  ⟨3582608,3865491⟩,
  ⟨3582569,3865456⟩,
  ⟨3582529,3865420⟩,
  ⟨3582490,3865385⟩,
  ⟨3582451,3865350⟩,
  ⟨3582412,3865315⟩,
  ⟨3582373,3865279⟩
]

theorem screenB570600Block13824_13856 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13824 screenB570600Boundary13856 screenB570600Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13824 screenB570600Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13856_13888 : List CellEndpoint := [
  ⟨3582333,3865244⟩,
  ⟨3582294,3865209⟩,
  ⟨3582255,3865174⟩,
  ⟨3582216,3865139⟩,
  ⟨3582177,3865103⟩,
  ⟨3582138,3865068⟩,
  ⟨3582098,3865033⟩,
  ⟨3582059,3864998⟩,
  ⟨3582020,3864962⟩,
  ⟨3581981,3864927⟩,
  ⟨3581942,3864892⟩,
  ⟨3581903,3864857⟩,
  ⟨3581864,3864822⟩,
  ⟨3581824,3864786⟩,
  ⟨3581785,3864751⟩,
  ⟨3581746,3864716⟩,
  ⟨3581707,3864681⟩,
  ⟨3581668,3864646⟩,
  ⟨3581629,3864610⟩,
  ⟨3581590,3864575⟩,
  ⟨3581550,3864540⟩,
  ⟨3581511,3864505⟩,
  ⟨3581472,3864470⟩,
  ⟨3581433,3864435⟩,
  ⟨3581394,3864399⟩,
  ⟨3581355,3864364⟩,
  ⟨3581316,3864329⟩,
  ⟨3581277,3864294⟩,
  ⟨3581237,3864259⟩,
  ⟨3581198,3864224⟩,
  ⟨3581159,3864188⟩,
  ⟨3581120,3864153⟩
]

theorem screenB570600Block13856_13888 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13856 screenB570600Boundary13888 screenB570600Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13856 screenB570600Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13888_13920 : List CellEndpoint := [
  ⟨3581081,3864118⟩,
  ⟨3581042,3864083⟩,
  ⟨3581003,3864048⟩,
  ⟨3580964,3864013⟩,
  ⟨3580925,3863977⟩,
  ⟨3580886,3863942⟩,
  ⟨3580847,3863907⟩,
  ⟨3580807,3863872⟩,
  ⟨3580768,3863837⟩,
  ⟨3580729,3863802⟩,
  ⟨3580690,3863767⟩,
  ⟨3580651,3863731⟩,
  ⟨3580612,3863696⟩,
  ⟨3580573,3863661⟩,
  ⟨3580534,3863626⟩,
  ⟨3580495,3863591⟩,
  ⟨3580456,3863556⟩,
  ⟨3580417,3863521⟩,
  ⟨3580378,3863486⟩,
  ⟨3580339,3863451⟩,
  ⟨3580300,3863415⟩,
  ⟨3580260,3863380⟩,
  ⟨3580221,3863345⟩,
  ⟨3580182,3863310⟩,
  ⟨3580143,3863275⟩,
  ⟨3580104,3863240⟩,
  ⟨3580065,3863205⟩,
  ⟨3580026,3863170⟩,
  ⟨3579987,3863135⟩,
  ⟨3579948,3863099⟩,
  ⟨3579909,3863064⟩,
  ⟨3579870,3863029⟩
]

theorem screenB570600Block13888_13920 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13888 screenB570600Boundary13920 screenB570600Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13888 screenB570600Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13920_13952 : List CellEndpoint := [
  ⟨3579831,3862994⟩,
  ⟨3579792,3862959⟩,
  ⟨3579753,3862924⟩,
  ⟨3579714,3862889⟩,
  ⟨3579675,3862854⟩,
  ⟨3579636,3862819⟩,
  ⟨3579597,3862784⟩,
  ⟨3579558,3862749⟩,
  ⟨3579519,3862714⟩,
  ⟨3579480,3862679⟩,
  ⟨3579441,3862643⟩,
  ⟨3579402,3862608⟩,
  ⟨3579363,3862573⟩,
  ⟨3579324,3862538⟩,
  ⟨3579285,3862503⟩,
  ⟨3579246,3862468⟩,
  ⟨3579207,3862433⟩,
  ⟨3579168,3862398⟩,
  ⟨3579129,3862363⟩,
  ⟨3579090,3862328⟩,
  ⟨3579051,3862293⟩,
  ⟨3579012,3862258⟩,
  ⟨3578973,3862223⟩,
  ⟨3578934,3862188⟩,
  ⟨3578895,3862153⟩,
  ⟨3578856,3862118⟩,
  ⟨3578817,3862083⟩,
  ⟨3578778,3862048⟩,
  ⟨3578739,3862013⟩,
  ⟨3578700,3861978⟩,
  ⟨3578661,3861943⟩,
  ⟨3578622,3861908⟩
]

theorem screenB570600Block13920_13952 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13920 screenB570600Boundary13952 screenB570600Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13920 screenB570600Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13952_13984 : List CellEndpoint := [
  ⟨3578583,3861873⟩,
  ⟨3578544,3861838⟩,
  ⟨3578505,3861803⟩,
  ⟨3578466,3861768⟩,
  ⟨3578428,3861733⟩,
  ⟨3578389,3861698⟩,
  ⟨3578350,3861663⟩,
  ⟨3578311,3861628⟩,
  ⟨3578272,3861593⟩,
  ⟨3578233,3861558⟩,
  ⟨3578194,3861523⟩,
  ⟨3578155,3861488⟩,
  ⟨3578116,3861453⟩,
  ⟨3578077,3861418⟩,
  ⟨3578038,3861383⟩,
  ⟨3577999,3861348⟩,
  ⟨3577960,3861313⟩,
  ⟨3577921,3861278⟩,
  ⟨3577882,3861243⟩,
  ⟨3577843,3861208⟩,
  ⟨3577804,3861173⟩,
  ⟨3577766,3861138⟩,
  ⟨3577727,3861103⟩,
  ⟨3577688,3861068⟩,
  ⟨3577649,3861033⟩,
  ⟨3577610,3860998⟩,
  ⟨3577571,3860963⟩,
  ⟨3577532,3860928⟩,
  ⟨3577493,3860893⟩,
  ⟨3577454,3860858⟩,
  ⟨3577415,3860823⟩,
  ⟨3577376,3860788⟩
]

theorem screenB570600Block13952_13984 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13952 screenB570600Boundary13984 screenB570600Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13952 screenB570600Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13984_14016 : List CellEndpoint := [
  ⟨3577338,3860753⟩,
  ⟨3577299,3860718⟩,
  ⟨3577260,3860683⟩,
  ⟨3577221,3860649⟩,
  ⟨3577182,3860614⟩,
  ⟨3577143,3860579⟩,
  ⟨3577104,3860544⟩,
  ⟨3577065,3860509⟩,
  ⟨3577027,3860474⟩,
  ⟨3576988,3860439⟩,
  ⟨3576949,3860404⟩,
  ⟨3576910,3860369⟩,
  ⟨3576871,3860334⟩,
  ⟨3576832,3860299⟩,
  ⟨3576793,3860264⟩,
  ⟨3576754,3860229⟩,
  ⟨3576716,3860195⟩,
  ⟨3576677,3860160⟩,
  ⟨3576638,3860125⟩,
  ⟨3576599,3860090⟩,
  ⟨3576560,3860055⟩,
  ⟨3576521,3860020⟩,
  ⟨3576482,3859985⟩,
  ⟨3576444,3859950⟩,
  ⟨3576405,3859915⟩,
  ⟨3576366,3859880⟩,
  ⟨3576327,3859846⟩,
  ⟨3576288,3859811⟩,
  ⟨3576249,3859776⟩,
  ⟨3576211,3859741⟩,
  ⟨3576172,3859706⟩,
  ⟨3576133,3859671⟩
]

theorem screenB570600Block13984_14016 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13984 screenB570600Boundary14016 screenB570600Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13984 screenB570600Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14016_14048 : List CellEndpoint := [
  ⟨3576094,3859636⟩,
  ⟨3576055,3859601⟩,
  ⟨3576017,3859567⟩,
  ⟨3575978,3859532⟩,
  ⟨3575939,3859497⟩,
  ⟨3575900,3859462⟩,
  ⟨3575861,3859427⟩,
  ⟨3575822,3859392⟩,
  ⟨3575784,3859357⟩,
  ⟨3575745,3859323⟩,
  ⟨3575706,3859288⟩,
  ⟨3575667,3859253⟩,
  ⟨3575628,3859218⟩,
  ⟨3575590,3859183⟩,
  ⟨3575551,3859148⟩,
  ⟨3575512,3859114⟩,
  ⟨3575473,3859079⟩,
  ⟨3575434,3859044⟩,
  ⟨3575396,3859009⟩,
  ⟨3575357,3858974⟩,
  ⟨3575318,3858939⟩,
  ⟨3575279,3858905⟩,
  ⟨3575241,3858870⟩,
  ⟨3575202,3858835⟩,
  ⟨3575163,3858800⟩,
  ⟨3575124,3858765⟩,
  ⟨3575085,3858730⟩,
  ⟨3575047,3858696⟩,
  ⟨3575008,3858661⟩,
  ⟨3574969,3858626⟩,
  ⟨3574930,3858591⟩,
  ⟨3574892,3858556⟩
]

theorem screenB570600Block14016_14048 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14016 screenB570600Boundary14048 screenB570600Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14016 screenB570600Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14048_14080 : List CellEndpoint := [
  ⟨3574853,3858522⟩,
  ⟨3574814,3858487⟩,
  ⟨3574775,3858452⟩,
  ⟨3574737,3858417⟩,
  ⟨3574698,3858382⟩,
  ⟨3574659,3858348⟩,
  ⟨3574620,3858313⟩,
  ⟨3574582,3858278⟩,
  ⟨3574543,3858243⟩,
  ⟨3574504,3858208⟩,
  ⟨3574466,3858174⟩,
  ⟨3574427,3858139⟩,
  ⟨3574388,3858104⟩,
  ⟨3574349,3858069⟩,
  ⟨3574311,3858035⟩,
  ⟨3574272,3858000⟩,
  ⟨3574233,3857965⟩,
  ⟨3574194,3857930⟩,
  ⟨3574156,3857896⟩,
  ⟨3574117,3857861⟩,
  ⟨3574078,3857826⟩,
  ⟨3574040,3857791⟩,
  ⟨3574001,3857756⟩,
  ⟨3573962,3857722⟩,
  ⟨3573924,3857687⟩,
  ⟨3573885,3857652⟩,
  ⟨3573846,3857617⟩,
  ⟨3573807,3857583⟩,
  ⟨3573769,3857548⟩,
  ⟨3573730,3857513⟩,
  ⟨3573691,3857479⟩,
  ⟨3573653,3857444⟩
]

theorem screenB570600Block14048_14080 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14048 screenB570600Boundary14080 screenB570600Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14048 screenB570600Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14080_14112 : List CellEndpoint := [
  ⟨3573614,3857409⟩,
  ⟨3573575,3857374⟩,
  ⟨3573537,3857340⟩,
  ⟨3573498,3857305⟩,
  ⟨3573459,3857270⟩,
  ⟨3573421,3857235⟩,
  ⟨3573382,3857201⟩,
  ⟨3573343,3857166⟩,
  ⟨3573305,3857131⟩,
  ⟨3573266,3857097⟩,
  ⟨3573227,3857062⟩,
  ⟨3573189,3857027⟩,
  ⟨3573150,3856992⟩,
  ⟨3573111,3856958⟩,
  ⟨3573073,3856923⟩,
  ⟨3573034,3856888⟩,
  ⟨3572995,3856854⟩,
  ⟨3572957,3856819⟩,
  ⟨3572918,3856784⟩,
  ⟨3572879,3856750⟩,
  ⟨3572841,3856715⟩,
  ⟨3572802,3856680⟩,
  ⟨3572764,3856645⟩,
  ⟨3572725,3856611⟩,
  ⟨3572686,3856576⟩,
  ⟨3572648,3856541⟩,
  ⟨3572609,3856507⟩,
  ⟨3572570,3856472⟩,
  ⟨3572532,3856437⟩,
  ⟨3572493,3856403⟩,
  ⟨3572455,3856368⟩,
  ⟨3572416,3856333⟩
]

theorem screenB570600Block14080_14112 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14080 screenB570600Boundary14112 screenB570600Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14080 screenB570600Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14112_14144 : List CellEndpoint := [
  ⟨3572377,3856299⟩,
  ⟨3572339,3856264⟩,
  ⟨3572300,3856229⟩,
  ⟨3572261,3856195⟩,
  ⟨3572223,3856160⟩,
  ⟨3572184,3856125⟩,
  ⟨3572146,3856091⟩,
  ⟨3572107,3856056⟩,
  ⟨3572068,3856022⟩,
  ⟨3572030,3855987⟩,
  ⟨3571991,3855952⟩,
  ⟨3571953,3855918⟩,
  ⟨3571914,3855883⟩,
  ⟨3571876,3855848⟩,
  ⟨3571837,3855814⟩,
  ⟨3571798,3855779⟩,
  ⟨3571760,3855744⟩,
  ⟨3571721,3855710⟩,
  ⟨3571683,3855675⟩,
  ⟨3571644,3855641⟩,
  ⟨3571605,3855606⟩,
  ⟨3571567,3855571⟩,
  ⟨3571528,3855537⟩,
  ⟨3571490,3855502⟩,
  ⟨3571451,3855468⟩,
  ⟨3571413,3855433⟩,
  ⟨3571374,3855398⟩,
  ⟨3571335,3855364⟩,
  ⟨3571297,3855329⟩,
  ⟨3571258,3855295⟩,
  ⟨3571220,3855260⟩,
  ⟨3571181,3855225⟩
]

theorem screenB570600Block14112_14144 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14112 screenB570600Boundary14144 screenB570600Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14112 screenB570600Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14144_14176 : List CellEndpoint := [
  ⟨3571143,3855191⟩,
  ⟨3571104,3855156⟩,
  ⟨3571066,3855122⟩,
  ⟨3571027,3855087⟩,
  ⟨3570988,3855052⟩,
  ⟨3570950,3855018⟩,
  ⟨3570911,3854983⟩,
  ⟨3570873,3854949⟩,
  ⟨3570834,3854914⟩,
  ⟨3570796,3854879⟩,
  ⟨3570757,3854845⟩,
  ⟨3570719,3854810⟩,
  ⟨3570680,3854776⟩,
  ⟨3570642,3854741⟩,
  ⟨3570603,3854707⟩,
  ⟨3570565,3854672⟩,
  ⟨3570526,3854638⟩,
  ⟨3570488,3854603⟩,
  ⟨3570449,3854568⟩,
  ⟨3570411,3854534⟩,
  ⟨3570372,3854499⟩,
  ⟨3570334,3854465⟩,
  ⟨3570295,3854430⟩,
  ⟨3570257,3854396⟩,
  ⟨3570218,3854361⟩,
  ⟨3570180,3854327⟩,
  ⟨3570141,3854292⟩,
  ⟨3570103,3854258⟩,
  ⟨3570064,3854223⟩,
  ⟨3570026,3854188⟩,
  ⟨3569987,3854154⟩,
  ⟨3569949,3854119⟩
]

theorem screenB570600Block14144_14176 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14144 screenB570600Boundary14176 screenB570600Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14144 screenB570600Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14176_14208 : List CellEndpoint := [
  ⟨3569910,3854085⟩,
  ⟨3569872,3854050⟩,
  ⟨3569833,3854016⟩,
  ⟨3569795,3853981⟩,
  ⟨3569756,3853947⟩,
  ⟨3569718,3853912⟩,
  ⟨3569679,3853878⟩,
  ⟨3569641,3853843⟩,
  ⟨3569602,3853809⟩,
  ⟨3569564,3853774⟩,
  ⟨3569526,3853740⟩,
  ⟨3569487,3853705⟩,
  ⟨3569449,3853671⟩,
  ⟨3569410,3853636⟩,
  ⟨3569372,3853602⟩,
  ⟨3569333,3853567⟩,
  ⟨3569295,3853533⟩,
  ⟨3569256,3853498⟩,
  ⟨3569218,3853464⟩,
  ⟨3569179,3853429⟩,
  ⟨3569141,3853395⟩,
  ⟨3569103,3853360⟩,
  ⟨3569064,3853326⟩,
  ⟨3569026,3853291⟩,
  ⟨3568987,3853257⟩,
  ⟨3568949,3853222⟩,
  ⟨3568910,3853188⟩,
  ⟨3568872,3853154⟩,
  ⟨3568834,3853119⟩,
  ⟨3568795,3853085⟩,
  ⟨3568757,3853050⟩,
  ⟨3568718,3853016⟩
]

theorem screenB570600Block14176_14208 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14176 screenB570600Boundary14208 screenB570600Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14176 screenB570600Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14208_14240 : List CellEndpoint := [
  ⟨3568680,3852981⟩,
  ⟨3568642,3852947⟩,
  ⟨3568603,3852912⟩,
  ⟨3568565,3852878⟩,
  ⟨3568526,3852843⟩,
  ⟨3568488,3852809⟩,
  ⟨3568450,3852775⟩,
  ⟨3568411,3852740⟩,
  ⟨3568373,3852706⟩,
  ⟨3568334,3852671⟩,
  ⟨3568296,3852637⟩,
  ⟨3568258,3852602⟩,
  ⟨3568219,3852568⟩,
  ⟨3568181,3852534⟩,
  ⟨3568142,3852499⟩,
  ⟨3568104,3852465⟩,
  ⟨3568066,3852430⟩,
  ⟨3568027,3852396⟩,
  ⟨3567989,3852361⟩,
  ⟨3567951,3852327⟩,
  ⟨3567912,3852293⟩,
  ⟨3567874,3852258⟩,
  ⟨3567836,3852224⟩,
  ⟨3567797,3852189⟩,
  ⟨3567759,3852155⟩,
  ⟨3567720,3852121⟩,
  ⟨3567682,3852086⟩,
  ⟨3567644,3852052⟩,
  ⟨3567605,3852017⟩,
  ⟨3567567,3851983⟩,
  ⟨3567529,3851949⟩,
  ⟨3567490,3851914⟩
]

theorem screenB570600Block14208_14240 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14208 screenB570600Boundary14240 screenB570600Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14208 screenB570600Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14240_14272 : List CellEndpoint := [
  ⟨3567452,3851880⟩,
  ⟨3567414,3851845⟩,
  ⟨3567375,3851811⟩,
  ⟨3567337,3851777⟩,
  ⟨3567299,3851742⟩,
  ⟨3567260,3851708⟩,
  ⟨3567222,3851674⟩,
  ⟨3567184,3851639⟩,
  ⟨3567145,3851605⟩,
  ⟨3567107,3851570⟩,
  ⟨3567069,3851536⟩,
  ⟨3567030,3851502⟩,
  ⟨3566992,3851467⟩,
  ⟨3566954,3851433⟩,
  ⟨3566915,3851399⟩,
  ⟨3566877,3851364⟩,
  ⟨3566839,3851330⟩,
  ⟨3566801,3851296⟩,
  ⟨3566762,3851261⟩,
  ⟨3566724,3851227⟩,
  ⟨3566686,3851193⟩,
  ⟨3566647,3851158⟩,
  ⟨3566609,3851124⟩,
  ⟨3566571,3851090⟩,
  ⟨3566532,3851055⟩,
  ⟨3566494,3851021⟩,
  ⟨3566456,3850987⟩,
  ⟨3566418,3850952⟩,
  ⟨3566379,3850918⟩,
  ⟨3566341,3850884⟩,
  ⟨3566303,3850849⟩,
  ⟨3566264,3850815⟩
]

theorem screenB570600Block14240_14272 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14240 screenB570600Boundary14272 screenB570600Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14240 screenB570600Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14272_14304 : List CellEndpoint := [
  ⟨3566226,3850781⟩,
  ⟨3566188,3850746⟩,
  ⟨3566150,3850712⟩,
  ⟨3566111,3850678⟩,
  ⟨3566073,3850643⟩,
  ⟨3566035,3850609⟩,
  ⟨3565997,3850575⟩,
  ⟨3565958,3850540⟩,
  ⟨3565920,3850506⟩,
  ⟨3565882,3850472⟩,
  ⟨3565844,3850438⟩,
  ⟨3565805,3850403⟩,
  ⟨3565767,3850369⟩,
  ⟨3565729,3850335⟩,
  ⟨3565690,3850300⟩,
  ⟨3565652,3850266⟩,
  ⟨3565614,3850232⟩,
  ⟨3565576,3850198⟩,
  ⟨3565537,3850163⟩,
  ⟨3565499,3850129⟩,
  ⟨3565461,3850095⟩,
  ⟨3565423,3850060⟩,
  ⟨3565385,3850026⟩,
  ⟨3565346,3849992⟩,
  ⟨3565308,3849958⟩,
  ⟨3565270,3849923⟩,
  ⟨3565232,3849889⟩,
  ⟨3565193,3849855⟩,
  ⟨3565155,3849821⟩,
  ⟨3565117,3849786⟩,
  ⟨3565079,3849752⟩,
  ⟨3565041,3849718⟩
]

theorem screenB570600Block14272_14304 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14272 screenB570600Boundary14304 screenB570600Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14272 screenB570600Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14304_14336 : List CellEndpoint := [
  ⟨3565002,3849684⟩,
  ⟨3564964,3849649⟩,
  ⟨3564926,3849615⟩,
  ⟨3564888,3849581⟩,
  ⟨3564849,3849547⟩,
  ⟨3564811,3849512⟩,
  ⟨3564773,3849478⟩,
  ⟨3564735,3849444⟩,
  ⟨3564697,3849410⟩,
  ⟨3564658,3849375⟩,
  ⟨3564620,3849341⟩,
  ⟨3564582,3849307⟩,
  ⟨3564544,3849273⟩,
  ⟨3564506,3849239⟩,
  ⟨3564468,3849204⟩,
  ⟨3564429,3849170⟩,
  ⟨3564391,3849136⟩,
  ⟨3564353,3849102⟩,
  ⟨3564315,3849067⟩,
  ⟨3564277,3849033⟩,
  ⟨3564238,3848999⟩,
  ⟨3564200,3848965⟩,
  ⟨3564162,3848931⟩,
  ⟨3564124,3848896⟩,
  ⟨3564086,3848862⟩,
  ⟨3564048,3848828⟩,
  ⟨3564009,3848794⟩,
  ⟨3563971,3848760⟩,
  ⟨3563933,3848725⟩,
  ⟨3563895,3848691⟩,
  ⟨3563857,3848657⟩,
  ⟨3563819,3848623⟩
]

theorem screenB570600Block14304_14336 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14304 screenB570600Boundary14336 screenB570600Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14304 screenB570600Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13312_13376 : List CellEndpoint := screenB570600Rows13312_13344++screenB570600Rows13344_13376
theorem screenB570600Block13312_13376 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13312 screenB570600Boundary13376 screenB570600Rows13312_13376 :=
  screenB570600Block13312_13344.append screenB570600Block13344_13376

def screenB570600Rows13376_13440 : List CellEndpoint := screenB570600Rows13376_13408++screenB570600Rows13408_13440
theorem screenB570600Block13376_13440 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13376 screenB570600Boundary13440 screenB570600Rows13376_13440 :=
  screenB570600Block13376_13408.append screenB570600Block13408_13440

def screenB570600Rows13312_13440 : List CellEndpoint := screenB570600Rows13312_13376++screenB570600Rows13376_13440
theorem screenB570600Block13312_13440 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13312 screenB570600Boundary13440 screenB570600Rows13312_13440 :=
  screenB570600Block13312_13376.append screenB570600Block13376_13440

def screenB570600Rows13440_13504 : List CellEndpoint := screenB570600Rows13440_13472++screenB570600Rows13472_13504
theorem screenB570600Block13440_13504 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13440 screenB570600Boundary13504 screenB570600Rows13440_13504 :=
  screenB570600Block13440_13472.append screenB570600Block13472_13504

def screenB570600Rows13504_13568 : List CellEndpoint := screenB570600Rows13504_13536++screenB570600Rows13536_13568
theorem screenB570600Block13504_13568 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13504 screenB570600Boundary13568 screenB570600Rows13504_13568 :=
  screenB570600Block13504_13536.append screenB570600Block13536_13568

def screenB570600Rows13440_13568 : List CellEndpoint := screenB570600Rows13440_13504++screenB570600Rows13504_13568
theorem screenB570600Block13440_13568 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13440 screenB570600Boundary13568 screenB570600Rows13440_13568 :=
  screenB570600Block13440_13504.append screenB570600Block13504_13568

def screenB570600Rows13312_13568 : List CellEndpoint := screenB570600Rows13312_13440++screenB570600Rows13440_13568
theorem screenB570600Block13312_13568 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13312 screenB570600Boundary13568 screenB570600Rows13312_13568 :=
  screenB570600Block13312_13440.append screenB570600Block13440_13568

def screenB570600Rows13568_13632 : List CellEndpoint := screenB570600Rows13568_13600++screenB570600Rows13600_13632
theorem screenB570600Block13568_13632 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13568 screenB570600Boundary13632 screenB570600Rows13568_13632 :=
  screenB570600Block13568_13600.append screenB570600Block13600_13632

def screenB570600Rows13632_13696 : List CellEndpoint := screenB570600Rows13632_13664++screenB570600Rows13664_13696
theorem screenB570600Block13632_13696 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13632 screenB570600Boundary13696 screenB570600Rows13632_13696 :=
  screenB570600Block13632_13664.append screenB570600Block13664_13696

def screenB570600Rows13568_13696 : List CellEndpoint := screenB570600Rows13568_13632++screenB570600Rows13632_13696
theorem screenB570600Block13568_13696 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13568 screenB570600Boundary13696 screenB570600Rows13568_13696 :=
  screenB570600Block13568_13632.append screenB570600Block13632_13696

def screenB570600Rows13696_13760 : List CellEndpoint := screenB570600Rows13696_13728++screenB570600Rows13728_13760
theorem screenB570600Block13696_13760 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13696 screenB570600Boundary13760 screenB570600Rows13696_13760 :=
  screenB570600Block13696_13728.append screenB570600Block13728_13760

def screenB570600Rows13760_13824 : List CellEndpoint := screenB570600Rows13760_13792++screenB570600Rows13792_13824
theorem screenB570600Block13760_13824 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13760 screenB570600Boundary13824 screenB570600Rows13760_13824 :=
  screenB570600Block13760_13792.append screenB570600Block13792_13824

def screenB570600Rows13696_13824 : List CellEndpoint := screenB570600Rows13696_13760++screenB570600Rows13760_13824
theorem screenB570600Block13696_13824 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13696 screenB570600Boundary13824 screenB570600Rows13696_13824 :=
  screenB570600Block13696_13760.append screenB570600Block13760_13824

def screenB570600Rows13568_13824 : List CellEndpoint := screenB570600Rows13568_13696++screenB570600Rows13696_13824
theorem screenB570600Block13568_13824 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13568 screenB570600Boundary13824 screenB570600Rows13568_13824 :=
  screenB570600Block13568_13696.append screenB570600Block13696_13824

def screenB570600Rows13312_13824 : List CellEndpoint := screenB570600Rows13312_13568++screenB570600Rows13568_13824
theorem screenB570600Block13312_13824 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13312 screenB570600Boundary13824 screenB570600Rows13312_13824 :=
  screenB570600Block13312_13568.append screenB570600Block13568_13824

def screenB570600Rows13824_13888 : List CellEndpoint := screenB570600Rows13824_13856++screenB570600Rows13856_13888
theorem screenB570600Block13824_13888 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13824 screenB570600Boundary13888 screenB570600Rows13824_13888 :=
  screenB570600Block13824_13856.append screenB570600Block13856_13888

def screenB570600Rows13888_13952 : List CellEndpoint := screenB570600Rows13888_13920++screenB570600Rows13920_13952
theorem screenB570600Block13888_13952 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13888 screenB570600Boundary13952 screenB570600Rows13888_13952 :=
  screenB570600Block13888_13920.append screenB570600Block13920_13952

def screenB570600Rows13824_13952 : List CellEndpoint := screenB570600Rows13824_13888++screenB570600Rows13888_13952
theorem screenB570600Block13824_13952 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13824 screenB570600Boundary13952 screenB570600Rows13824_13952 :=
  screenB570600Block13824_13888.append screenB570600Block13888_13952

def screenB570600Rows13952_14016 : List CellEndpoint := screenB570600Rows13952_13984++screenB570600Rows13984_14016
theorem screenB570600Block13952_14016 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13952 screenB570600Boundary14016 screenB570600Rows13952_14016 :=
  screenB570600Block13952_13984.append screenB570600Block13984_14016

def screenB570600Rows14016_14080 : List CellEndpoint := screenB570600Rows14016_14048++screenB570600Rows14048_14080
theorem screenB570600Block14016_14080 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14016 screenB570600Boundary14080 screenB570600Rows14016_14080 :=
  screenB570600Block14016_14048.append screenB570600Block14048_14080

def screenB570600Rows13952_14080 : List CellEndpoint := screenB570600Rows13952_14016++screenB570600Rows14016_14080
theorem screenB570600Block13952_14080 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13952 screenB570600Boundary14080 screenB570600Rows13952_14080 :=
  screenB570600Block13952_14016.append screenB570600Block14016_14080

def screenB570600Rows13824_14080 : List CellEndpoint := screenB570600Rows13824_13952++screenB570600Rows13952_14080
theorem screenB570600Block13824_14080 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13824 screenB570600Boundary14080 screenB570600Rows13824_14080 :=
  screenB570600Block13824_13952.append screenB570600Block13952_14080

def screenB570600Rows14080_14144 : List CellEndpoint := screenB570600Rows14080_14112++screenB570600Rows14112_14144
theorem screenB570600Block14080_14144 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14080 screenB570600Boundary14144 screenB570600Rows14080_14144 :=
  screenB570600Block14080_14112.append screenB570600Block14112_14144

def screenB570600Rows14144_14208 : List CellEndpoint := screenB570600Rows14144_14176++screenB570600Rows14176_14208
theorem screenB570600Block14144_14208 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14144 screenB570600Boundary14208 screenB570600Rows14144_14208 :=
  screenB570600Block14144_14176.append screenB570600Block14176_14208

def screenB570600Rows14080_14208 : List CellEndpoint := screenB570600Rows14080_14144++screenB570600Rows14144_14208
theorem screenB570600Block14080_14208 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14080 screenB570600Boundary14208 screenB570600Rows14080_14208 :=
  screenB570600Block14080_14144.append screenB570600Block14144_14208

def screenB570600Rows14208_14272 : List CellEndpoint := screenB570600Rows14208_14240++screenB570600Rows14240_14272
theorem screenB570600Block14208_14272 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14208 screenB570600Boundary14272 screenB570600Rows14208_14272 :=
  screenB570600Block14208_14240.append screenB570600Block14240_14272

def screenB570600Rows14272_14336 : List CellEndpoint := screenB570600Rows14272_14304++screenB570600Rows14304_14336
theorem screenB570600Block14272_14336 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14272 screenB570600Boundary14336 screenB570600Rows14272_14336 :=
  screenB570600Block14272_14304.append screenB570600Block14304_14336

def screenB570600Rows14208_14336 : List CellEndpoint := screenB570600Rows14208_14272++screenB570600Rows14272_14336
theorem screenB570600Block14208_14336 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14208 screenB570600Boundary14336 screenB570600Rows14208_14336 :=
  screenB570600Block14208_14272.append screenB570600Block14272_14336

def screenB570600Rows14080_14336 : List CellEndpoint := screenB570600Rows14080_14208++screenB570600Rows14208_14336
theorem screenB570600Block14080_14336 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14080 screenB570600Boundary14336 screenB570600Rows14080_14336 :=
  screenB570600Block14080_14208.append screenB570600Block14208_14336

def screenB570600Rows13824_14336 : List CellEndpoint := screenB570600Rows13824_14080++screenB570600Rows14080_14336
theorem screenB570600Block13824_14336 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13824 screenB570600Boundary14336 screenB570600Rows13824_14336 :=
  screenB570600Block13824_14080.append screenB570600Block14080_14336

def screenB570600Rows13312_14336 : List CellEndpoint := screenB570600Rows13312_13824++screenB570600Rows13824_14336
theorem screenB570600Block13312_14336 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13312 screenB570600Boundary14336 screenB570600Rows13312_14336 :=
  screenB570600Block13312_13824.append screenB570600Block13824_14336

end V8.RealModel.ScreenGrid
