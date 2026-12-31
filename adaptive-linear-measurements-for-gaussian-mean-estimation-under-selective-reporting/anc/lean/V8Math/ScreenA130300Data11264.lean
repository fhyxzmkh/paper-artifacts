import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows11264_11296 : List CellEndpoint := [
  ⟨3271936,3575550⟩,
  ⟨3271884,3575504⟩,
  ⟨3271832,3575457⟩,
  ⟨3271780,3575411⟩,
  ⟨3271728,3575364⟩,
  ⟨3271677,3575318⟩,
  ⟨3271625,3575271⟩,
  ⟨3271573,3575225⟩,
  ⟨3271521,3575178⟩,
  ⟨3271469,3575132⟩,
  ⟨3271417,3575086⟩,
  ⟨3271366,3575039⟩,
  ⟨3271314,3574993⟩,
  ⟨3271262,3574946⟩,
  ⟨3271210,3574900⟩,
  ⟨3271158,3574854⟩,
  ⟨3271106,3574807⟩,
  ⟨3271055,3574761⟩,
  ⟨3271003,3574714⟩,
  ⟨3270951,3574668⟩,
  ⟨3270899,3574622⟩,
  ⟨3270847,3574575⟩,
  ⟨3270796,3574529⟩,
  ⟨3270744,3574483⟩,
  ⟨3270692,3574436⟩,
  ⟨3270640,3574390⟩,
  ⟨3270588,3574344⟩,
  ⟨3270537,3574297⟩,
  ⟨3270485,3574251⟩,
  ⟨3270433,3574204⟩,
  ⟨3270381,3574158⟩,
  ⟨3270329,3574112⟩
]

theorem screenA130300Block11264_11296 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11264 screenA130300Boundary11296 screenA130300Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11264 screenA130300Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11296_11328 : List CellEndpoint := [
  ⟨3270278,3574065⟩,
  ⟨3270226,3574019⟩,
  ⟨3270174,3573973⟩,
  ⟨3270122,3573926⟩,
  ⟨3270071,3573880⟩,
  ⟨3270019,3573834⟩,
  ⟨3269967,3573788⟩,
  ⟨3269915,3573741⟩,
  ⟨3269864,3573695⟩,
  ⟨3269812,3573649⟩,
  ⟨3269760,3573602⟩,
  ⟨3269709,3573556⟩,
  ⟨3269657,3573510⟩,
  ⟨3269605,3573463⟩,
  ⟨3269553,3573417⟩,
  ⟨3269502,3573371⟩,
  ⟨3269450,3573325⟩,
  ⟨3269398,3573278⟩,
  ⟨3269347,3573232⟩,
  ⟨3269295,3573186⟩,
  ⟨3269243,3573140⟩,
  ⟨3269192,3573093⟩,
  ⟨3269140,3573047⟩,
  ⟨3269088,3573001⟩,
  ⟨3269036,3572954⟩,
  ⟨3268985,3572908⟩,
  ⟨3268933,3572862⟩,
  ⟨3268881,3572816⟩,
  ⟨3268830,3572770⟩,
  ⟨3268778,3572723⟩,
  ⟨3268727,3572677⟩,
  ⟨3268675,3572631⟩
]

theorem screenA130300Block11296_11328 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11296 screenA130300Boundary11328 screenA130300Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11296 screenA130300Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11328_11360 : List CellEndpoint := [
  ⟨3268623,3572585⟩,
  ⟨3268572,3572538⟩,
  ⟨3268520,3572492⟩,
  ⟨3268468,3572446⟩,
  ⟨3268417,3572400⟩,
  ⟨3268365,3572354⟩,
  ⟨3268313,3572307⟩,
  ⟨3268262,3572261⟩,
  ⟨3268210,3572215⟩,
  ⟨3268159,3572169⟩,
  ⟨3268107,3572123⟩,
  ⟨3268055,3572076⟩,
  ⟨3268004,3572030⟩,
  ⟨3267952,3571984⟩,
  ⟨3267900,3571938⟩,
  ⟨3267849,3571892⟩,
  ⟨3267797,3571846⟩,
  ⟨3267746,3571799⟩,
  ⟨3267694,3571753⟩,
  ⟨3267643,3571707⟩,
  ⟨3267591,3571661⟩,
  ⟨3267539,3571615⟩,
  ⟨3267488,3571569⟩,
  ⟨3267436,3571523⟩,
  ⟨3267385,3571476⟩,
  ⟨3267333,3571430⟩,
  ⟨3267281,3571384⟩,
  ⟨3267230,3571338⟩,
  ⟨3267178,3571292⟩,
  ⟨3267127,3571246⟩,
  ⟨3267075,3571200⟩,
  ⟨3267024,3571154⟩
]

theorem screenA130300Block11328_11360 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11328 screenA130300Boundary11360 screenA130300Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11328 screenA130300Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11360_11392 : List CellEndpoint := [
  ⟨3266972,3571107⟩,
  ⟨3266921,3571061⟩,
  ⟨3266869,3571015⟩,
  ⟨3266818,3570969⟩,
  ⟨3266766,3570923⟩,
  ⟨3266715,3570877⟩,
  ⟨3266663,3570831⟩,
  ⟨3266611,3570785⟩,
  ⟨3266560,3570739⟩,
  ⟨3266508,3570693⟩,
  ⟨3266457,3570647⟩,
  ⟨3266405,3570600⟩,
  ⟨3266354,3570554⟩,
  ⟨3266302,3570508⟩,
  ⟨3266251,3570462⟩,
  ⟨3266199,3570416⟩,
  ⟨3266148,3570370⟩,
  ⟨3266096,3570324⟩,
  ⟨3266045,3570278⟩,
  ⟨3265993,3570232⟩,
  ⟨3265942,3570186⟩,
  ⟨3265891,3570140⟩,
  ⟨3265839,3570094⟩,
  ⟨3265788,3570048⟩,
  ⟨3265736,3570002⟩,
  ⟨3265685,3569956⟩,
  ⟨3265633,3569910⟩,
  ⟨3265582,3569864⟩,
  ⟨3265530,3569818⟩,
  ⟨3265479,3569772⟩,
  ⟨3265427,3569726⟩,
  ⟨3265376,3569680⟩
]

theorem screenA130300Block11360_11392 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11360 screenA130300Boundary11392 screenA130300Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11360 screenA130300Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11392_11424 : List CellEndpoint := [
  ⟨3265325,3569634⟩,
  ⟨3265273,3569588⟩,
  ⟨3265222,3569542⟩,
  ⟨3265170,3569496⟩,
  ⟨3265119,3569450⟩,
  ⟨3265067,3569404⟩,
  ⟨3265016,3569358⟩,
  ⟨3264965,3569312⟩,
  ⟨3264913,3569266⟩,
  ⟨3264862,3569220⟩,
  ⟨3264810,3569174⟩,
  ⟨3264759,3569128⟩,
  ⟨3264708,3569082⟩,
  ⟨3264656,3569036⟩,
  ⟨3264605,3568990⟩,
  ⟨3264553,3568944⟩,
  ⟨3264502,3568898⟩,
  ⟨3264451,3568852⟩,
  ⟨3264399,3568807⟩,
  ⟨3264348,3568761⟩,
  ⟨3264297,3568715⟩,
  ⟨3264245,3568669⟩,
  ⟨3264194,3568623⟩,
  ⟨3264143,3568577⟩,
  ⟨3264091,3568531⟩,
  ⟨3264040,3568485⟩,
  ⟨3263988,3568439⟩,
  ⟨3263937,3568393⟩,
  ⟨3263886,3568347⟩,
  ⟨3263834,3568301⟩,
  ⟨3263783,3568256⟩,
  ⟨3263732,3568210⟩
]

theorem screenA130300Block11392_11424 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11392 screenA130300Boundary11424 screenA130300Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11392 screenA130300Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11424_11456 : List CellEndpoint := [
  ⟨3263681,3568164⟩,
  ⟨3263629,3568118⟩,
  ⟨3263578,3568072⟩,
  ⟨3263527,3568026⟩,
  ⟨3263475,3567980⟩,
  ⟨3263424,3567934⟩,
  ⟨3263373,3567889⟩,
  ⟨3263321,3567843⟩,
  ⟨3263270,3567797⟩,
  ⟨3263219,3567751⟩,
  ⟨3263168,3567705⟩,
  ⟨3263116,3567659⟩,
  ⟨3263065,3567614⟩,
  ⟨3263014,3567568⟩,
  ⟨3262962,3567522⟩,
  ⟨3262911,3567476⟩,
  ⟨3262860,3567430⟩,
  ⟨3262809,3567384⟩,
  ⟨3262757,3567339⟩,
  ⟨3262706,3567293⟩,
  ⟨3262655,3567247⟩,
  ⟨3262604,3567201⟩,
  ⟨3262552,3567155⟩,
  ⟨3262501,3567109⟩,
  ⟨3262450,3567064⟩,
  ⟨3262399,3567018⟩,
  ⟨3262347,3566972⟩,
  ⟨3262296,3566926⟩,
  ⟨3262245,3566881⟩,
  ⟨3262194,3566835⟩,
  ⟨3262143,3566789⟩,
  ⟨3262091,3566743⟩
]

theorem screenA130300Block11424_11456 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11424 screenA130300Boundary11456 screenA130300Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11424 screenA130300Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11456_11488 : List CellEndpoint := [
  ⟨3262040,3566697⟩,
  ⟨3261989,3566652⟩,
  ⟨3261938,3566606⟩,
  ⟨3261887,3566560⟩,
  ⟨3261835,3566514⟩,
  ⟨3261784,3566469⟩,
  ⟨3261733,3566423⟩,
  ⟨3261682,3566377⟩,
  ⟨3261631,3566331⟩,
  ⟨3261579,3566286⟩,
  ⟨3261528,3566240⟩,
  ⟨3261477,3566194⟩,
  ⟨3261426,3566148⟩,
  ⟨3261375,3566103⟩,
  ⟨3261324,3566057⟩,
  ⟨3261272,3566011⟩,
  ⟨3261221,3565966⟩,
  ⟨3261170,3565920⟩,
  ⟨3261119,3565874⟩,
  ⟨3261068,3565828⟩,
  ⟨3261017,3565783⟩,
  ⟨3260965,3565737⟩,
  ⟨3260914,3565691⟩,
  ⟨3260863,3565646⟩,
  ⟨3260812,3565600⟩,
  ⟨3260761,3565554⟩,
  ⟨3260710,3565509⟩,
  ⟨3260659,3565463⟩,
  ⟨3260607,3565417⟩,
  ⟨3260556,3565372⟩,
  ⟨3260505,3565326⟩,
  ⟨3260454,3565280⟩
]

theorem screenA130300Block11456_11488 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11456 screenA130300Boundary11488 screenA130300Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11456 screenA130300Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11488_11520 : List CellEndpoint := [
  ⟨3260403,3565235⟩,
  ⟨3260352,3565189⟩,
  ⟨3260301,3565143⟩,
  ⟨3260250,3565098⟩,
  ⟨3260199,3565052⟩,
  ⟨3260147,3565006⟩,
  ⟨3260096,3564961⟩,
  ⟨3260045,3564915⟩,
  ⟨3259994,3564869⟩,
  ⟨3259943,3564824⟩,
  ⟨3259892,3564778⟩,
  ⟨3259841,3564733⟩,
  ⟨3259790,3564687⟩,
  ⟨3259739,3564641⟩,
  ⟨3259688,3564596⟩,
  ⟨3259637,3564550⟩,
  ⟨3259586,3564504⟩,
  ⟨3259535,3564459⟩,
  ⟨3259484,3564413⟩,
  ⟨3259432,3564368⟩,
  ⟨3259381,3564322⟩,
  ⟨3259330,3564277⟩,
  ⟨3259279,3564231⟩,
  ⟨3259228,3564185⟩,
  ⟨3259177,3564140⟩,
  ⟨3259126,3564094⟩,
  ⟨3259075,3564049⟩,
  ⟨3259024,3564003⟩,
  ⟨3258973,3563957⟩,
  ⟨3258922,3563912⟩,
  ⟨3258871,3563866⟩,
  ⟨3258820,3563821⟩
]

theorem screenA130300Block11488_11520 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11488 screenA130300Boundary11520 screenA130300Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11488 screenA130300Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11520_11552 : List CellEndpoint := [
  ⟨3258769,3563775⟩,
  ⟨3258718,3563730⟩,
  ⟨3258667,3563684⟩,
  ⟨3258616,3563639⟩,
  ⟨3258565,3563593⟩,
  ⟨3258514,3563548⟩,
  ⟨3258463,3563502⟩,
  ⟨3258412,3563457⟩,
  ⟨3258361,3563411⟩,
  ⟨3258310,3563365⟩,
  ⟨3258259,3563320⟩,
  ⟨3258208,3563274⟩,
  ⟨3258157,3563229⟩,
  ⟨3258106,3563183⟩,
  ⟨3258056,3563138⟩,
  ⟨3258005,3563092⟩,
  ⟨3257954,3563047⟩,
  ⟨3257903,3563001⟩,
  ⟨3257852,3562956⟩,
  ⟨3257801,3562910⟩,
  ⟨3257750,3562865⟩,
  ⟨3257699,3562820⟩,
  ⟨3257648,3562774⟩,
  ⟨3257597,3562729⟩,
  ⟨3257546,3562683⟩,
  ⟨3257495,3562638⟩,
  ⟨3257444,3562592⟩,
  ⟨3257393,3562547⟩,
  ⟨3257343,3562501⟩,
  ⟨3257292,3562456⟩,
  ⟨3257241,3562410⟩,
  ⟨3257190,3562365⟩
]

theorem screenA130300Block11520_11552 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11520 screenA130300Boundary11552 screenA130300Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11520 screenA130300Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11552_11584 : List CellEndpoint := [
  ⟨3257139,3562319⟩,
  ⟨3257088,3562274⟩,
  ⟨3257037,3562229⟩,
  ⟨3256986,3562183⟩,
  ⟨3256936,3562138⟩,
  ⟨3256885,3562092⟩,
  ⟨3256834,3562047⟩,
  ⟨3256783,3562001⟩,
  ⟨3256732,3561956⟩,
  ⟨3256681,3561911⟩,
  ⟨3256630,3561865⟩,
  ⟨3256579,3561820⟩,
  ⟨3256529,3561774⟩,
  ⟨3256478,3561729⟩,
  ⟨3256427,3561684⟩,
  ⟨3256376,3561638⟩,
  ⟨3256325,3561593⟩,
  ⟨3256274,3561548⟩,
  ⟨3256224,3561502⟩,
  ⟨3256173,3561457⟩,
  ⟨3256122,3561411⟩,
  ⟨3256071,3561366⟩,
  ⟨3256020,3561321⟩,
  ⟨3255970,3561275⟩,
  ⟨3255919,3561230⟩,
  ⟨3255868,3561185⟩,
  ⟨3255817,3561139⟩,
  ⟨3255766,3561094⟩,
  ⟨3255715,3561049⟩,
  ⟨3255665,3561003⟩,
  ⟨3255614,3560958⟩,
  ⟨3255563,3560913⟩
]

theorem screenA130300Block11552_11584 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11552 screenA130300Boundary11584 screenA130300Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11552 screenA130300Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11584_11616 : List CellEndpoint := [
  ⟨3255512,3560867⟩,
  ⟨3255462,3560822⟩,
  ⟨3255411,3560777⟩,
  ⟨3255360,3560731⟩,
  ⟨3255309,3560686⟩,
  ⟨3255258,3560641⟩,
  ⟨3255208,3560595⟩,
  ⟨3255157,3560550⟩,
  ⟨3255106,3560505⟩,
  ⟨3255055,3560459⟩,
  ⟨3255005,3560414⟩,
  ⟨3254954,3560369⟩,
  ⟨3254903,3560323⟩,
  ⟨3254852,3560278⟩,
  ⟨3254802,3560233⟩,
  ⟨3254751,3560188⟩,
  ⟨3254700,3560142⟩,
  ⟨3254649,3560097⟩,
  ⟨3254599,3560052⟩,
  ⟨3254548,3560007⟩,
  ⟨3254497,3559961⟩,
  ⟨3254447,3559916⟩,
  ⟨3254396,3559871⟩,
  ⟨3254345,3559826⟩,
  ⟨3254294,3559780⟩,
  ⟨3254244,3559735⟩,
  ⟨3254193,3559690⟩,
  ⟨3254142,3559645⟩,
  ⟨3254092,3559599⟩,
  ⟨3254041,3559554⟩,
  ⟨3253990,3559509⟩,
  ⟨3253940,3559464⟩
]

theorem screenA130300Block11584_11616 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11584 screenA130300Boundary11616 screenA130300Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11584 screenA130300Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11616_11648 : List CellEndpoint := [
  ⟨3253889,3559418⟩,
  ⟨3253838,3559373⟩,
  ⟨3253787,3559328⟩,
  ⟨3253737,3559283⟩,
  ⟨3253686,3559238⟩,
  ⟨3253635,3559192⟩,
  ⟨3253585,3559147⟩,
  ⟨3253534,3559102⟩,
  ⟨3253483,3559057⟩,
  ⟨3253433,3559012⟩,
  ⟨3253382,3558966⟩,
  ⟨3253332,3558921⟩,
  ⟨3253281,3558876⟩,
  ⟨3253230,3558831⟩,
  ⟨3253180,3558786⟩,
  ⟨3253129,3558740⟩,
  ⟨3253078,3558695⟩,
  ⟨3253028,3558650⟩,
  ⟨3252977,3558605⟩,
  ⟨3252926,3558560⟩,
  ⟨3252876,3558515⟩,
  ⟨3252825,3558470⟩,
  ⟨3252775,3558424⟩,
  ⟨3252724,3558379⟩,
  ⟨3252673,3558334⟩,
  ⟨3252623,3558289⟩,
  ⟨3252572,3558244⟩,
  ⟨3252522,3558199⟩,
  ⟨3252471,3558154⟩,
  ⟨3252420,3558108⟩,
  ⟨3252370,3558063⟩,
  ⟨3252319,3558018⟩
]

theorem screenA130300Block11616_11648 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11616 screenA130300Boundary11648 screenA130300Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11616 screenA130300Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11648_11680 : List CellEndpoint := [
  ⟨3252269,3557973⟩,
  ⟨3252218,3557928⟩,
  ⟨3252168,3557883⟩,
  ⟨3252117,3557838⟩,
  ⟨3252066,3557793⟩,
  ⟨3252016,3557748⟩,
  ⟨3251965,3557702⟩,
  ⟨3251915,3557657⟩,
  ⟨3251864,3557612⟩,
  ⟨3251814,3557567⟩,
  ⟨3251763,3557522⟩,
  ⟨3251713,3557477⟩,
  ⟨3251662,3557432⟩,
  ⟨3251612,3557387⟩,
  ⟨3251561,3557342⟩,
  ⟨3251511,3557297⟩,
  ⟨3251460,3557252⟩,
  ⟨3251409,3557207⟩,
  ⟨3251359,3557162⟩,
  ⟨3251308,3557117⟩,
  ⟨3251258,3557071⟩,
  ⟨3251207,3557026⟩,
  ⟨3251157,3556981⟩,
  ⟨3251106,3556936⟩,
  ⟨3251056,3556891⟩,
  ⟨3251005,3556846⟩,
  ⟨3250955,3556801⟩,
  ⟨3250904,3556756⟩,
  ⟨3250854,3556711⟩,
  ⟨3250804,3556666⟩,
  ⟨3250753,3556621⟩,
  ⟨3250703,3556576⟩
]

theorem screenA130300Block11648_11680 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11648 screenA130300Boundary11680 screenA130300Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11648 screenA130300Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11680_11712 : List CellEndpoint := [
  ⟨3250652,3556531⟩,
  ⟨3250602,3556486⟩,
  ⟨3250551,3556441⟩,
  ⟨3250501,3556396⟩,
  ⟨3250450,3556351⟩,
  ⟨3250400,3556306⟩,
  ⟨3250349,3556261⟩,
  ⟨3250299,3556216⟩,
  ⟨3250248,3556171⟩,
  ⟨3250198,3556126⟩,
  ⟨3250148,3556081⟩,
  ⟨3250097,3556036⟩,
  ⟨3250047,3555991⟩,
  ⟨3249996,3555946⟩,
  ⟨3249946,3555901⟩,
  ⟨3249895,3555856⟩,
  ⟨3249845,3555812⟩,
  ⟨3249795,3555767⟩,
  ⟨3249744,3555722⟩,
  ⟨3249694,3555677⟩,
  ⟨3249643,3555632⟩,
  ⟨3249593,3555587⟩,
  ⟨3249542,3555542⟩,
  ⟨3249492,3555497⟩,
  ⟨3249442,3555452⟩,
  ⟨3249391,3555407⟩,
  ⟨3249341,3555362⟩,
  ⟨3249290,3555317⟩,
  ⟨3249240,3555272⟩,
  ⟨3249190,3555227⟩,
  ⟨3249139,3555183⟩,
  ⟨3249089,3555138⟩
]

theorem screenA130300Block11680_11712 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11680 screenA130300Boundary11712 screenA130300Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11680 screenA130300Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11712_11744 : List CellEndpoint := [
  ⟨3249039,3555093⟩,
  ⟨3248988,3555048⟩,
  ⟨3248938,3555003⟩,
  ⟨3248888,3554958⟩,
  ⟨3248837,3554913⟩,
  ⟨3248787,3554868⟩,
  ⟨3248736,3554823⟩,
  ⟨3248686,3554779⟩,
  ⟨3248636,3554734⟩,
  ⟨3248585,3554689⟩,
  ⟨3248535,3554644⟩,
  ⟨3248485,3554599⟩,
  ⟨3248434,3554554⟩,
  ⟨3248384,3554509⟩,
  ⟨3248334,3554464⟩,
  ⟨3248284,3554420⟩,
  ⟨3248233,3554375⟩,
  ⟨3248183,3554330⟩,
  ⟨3248133,3554285⟩,
  ⟨3248082,3554240⟩,
  ⟨3248032,3554195⟩,
  ⟨3247982,3554151⟩,
  ⟨3247931,3554106⟩,
  ⟨3247881,3554061⟩,
  ⟨3247831,3554016⟩,
  ⟨3247781,3553971⟩,
  ⟨3247730,3553926⟩,
  ⟨3247680,3553882⟩,
  ⟨3247630,3553837⟩,
  ⟨3247579,3553792⟩,
  ⟨3247529,3553747⟩,
  ⟨3247479,3553702⟩
]

theorem screenA130300Block11712_11744 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11712 screenA130300Boundary11744 screenA130300Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11712 screenA130300Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11744_11776 : List CellEndpoint := [
  ⟨3247429,3553658⟩,
  ⟨3247378,3553613⟩,
  ⟨3247328,3553568⟩,
  ⟨3247278,3553523⟩,
  ⟨3247228,3553479⟩,
  ⟨3247177,3553434⟩,
  ⟨3247127,3553389⟩,
  ⟨3247077,3553344⟩,
  ⟨3247027,3553299⟩,
  ⟨3246976,3553255⟩,
  ⟨3246926,3553210⟩,
  ⟨3246876,3553165⟩,
  ⟨3246826,3553120⟩,
  ⟨3246775,3553076⟩,
  ⟨3246725,3553031⟩,
  ⟨3246675,3552986⟩,
  ⟨3246625,3552941⟩,
  ⟨3246575,3552897⟩,
  ⟨3246524,3552852⟩,
  ⟨3246474,3552807⟩,
  ⟨3246424,3552763⟩,
  ⟨3246374,3552718⟩,
  ⟨3246324,3552673⟩,
  ⟨3246273,3552628⟩,
  ⟨3246223,3552584⟩,
  ⟨3246173,3552539⟩,
  ⟨3246123,3552494⟩,
  ⟨3246073,3552450⟩,
  ⟨3246022,3552405⟩,
  ⟨3245972,3552360⟩,
  ⟨3245922,3552315⟩,
  ⟨3245872,3552271⟩
]

theorem screenA130300Block11744_11776 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11744 screenA130300Boundary11776 screenA130300Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11744 screenA130300Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11264_11328 : List CellEndpoint := screenA130300Rows11264_11296++screenA130300Rows11296_11328
theorem screenA130300Block11264_11328 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11264 screenA130300Boundary11328 screenA130300Rows11264_11328 :=
  screenA130300Block11264_11296.append screenA130300Block11296_11328

def screenA130300Rows11328_11392 : List CellEndpoint := screenA130300Rows11328_11360++screenA130300Rows11360_11392
theorem screenA130300Block11328_11392 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11328 screenA130300Boundary11392 screenA130300Rows11328_11392 :=
  screenA130300Block11328_11360.append screenA130300Block11360_11392

def screenA130300Rows11264_11392 : List CellEndpoint := screenA130300Rows11264_11328++screenA130300Rows11328_11392
theorem screenA130300Block11264_11392 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11264 screenA130300Boundary11392 screenA130300Rows11264_11392 :=
  screenA130300Block11264_11328.append screenA130300Block11328_11392

def screenA130300Rows11392_11456 : List CellEndpoint := screenA130300Rows11392_11424++screenA130300Rows11424_11456
theorem screenA130300Block11392_11456 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11392 screenA130300Boundary11456 screenA130300Rows11392_11456 :=
  screenA130300Block11392_11424.append screenA130300Block11424_11456

def screenA130300Rows11456_11520 : List CellEndpoint := screenA130300Rows11456_11488++screenA130300Rows11488_11520
theorem screenA130300Block11456_11520 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11456 screenA130300Boundary11520 screenA130300Rows11456_11520 :=
  screenA130300Block11456_11488.append screenA130300Block11488_11520

def screenA130300Rows11392_11520 : List CellEndpoint := screenA130300Rows11392_11456++screenA130300Rows11456_11520
theorem screenA130300Block11392_11520 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11392 screenA130300Boundary11520 screenA130300Rows11392_11520 :=
  screenA130300Block11392_11456.append screenA130300Block11456_11520

def screenA130300Rows11264_11520 : List CellEndpoint := screenA130300Rows11264_11392++screenA130300Rows11392_11520
theorem screenA130300Block11264_11520 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11264 screenA130300Boundary11520 screenA130300Rows11264_11520 :=
  screenA130300Block11264_11392.append screenA130300Block11392_11520

def screenA130300Rows11520_11584 : List CellEndpoint := screenA130300Rows11520_11552++screenA130300Rows11552_11584
theorem screenA130300Block11520_11584 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11520 screenA130300Boundary11584 screenA130300Rows11520_11584 :=
  screenA130300Block11520_11552.append screenA130300Block11552_11584

def screenA130300Rows11584_11648 : List CellEndpoint := screenA130300Rows11584_11616++screenA130300Rows11616_11648
theorem screenA130300Block11584_11648 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11584 screenA130300Boundary11648 screenA130300Rows11584_11648 :=
  screenA130300Block11584_11616.append screenA130300Block11616_11648

def screenA130300Rows11520_11648 : List CellEndpoint := screenA130300Rows11520_11584++screenA130300Rows11584_11648
theorem screenA130300Block11520_11648 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11520 screenA130300Boundary11648 screenA130300Rows11520_11648 :=
  screenA130300Block11520_11584.append screenA130300Block11584_11648

def screenA130300Rows11648_11712 : List CellEndpoint := screenA130300Rows11648_11680++screenA130300Rows11680_11712
theorem screenA130300Block11648_11712 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11648 screenA130300Boundary11712 screenA130300Rows11648_11712 :=
  screenA130300Block11648_11680.append screenA130300Block11680_11712

def screenA130300Rows11712_11776 : List CellEndpoint := screenA130300Rows11712_11744++screenA130300Rows11744_11776
theorem screenA130300Block11712_11776 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11712 screenA130300Boundary11776 screenA130300Rows11712_11776 :=
  screenA130300Block11712_11744.append screenA130300Block11744_11776

def screenA130300Rows11648_11776 : List CellEndpoint := screenA130300Rows11648_11712++screenA130300Rows11712_11776
theorem screenA130300Block11648_11776 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11648 screenA130300Boundary11776 screenA130300Rows11648_11776 :=
  screenA130300Block11648_11712.append screenA130300Block11712_11776

def screenA130300Rows11520_11776 : List CellEndpoint := screenA130300Rows11520_11648++screenA130300Rows11648_11776
theorem screenA130300Block11520_11776 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11520 screenA130300Boundary11776 screenA130300Rows11520_11776 :=
  screenA130300Block11520_11648.append screenA130300Block11648_11776

def screenA130300Rows11264_11776 : List CellEndpoint := screenA130300Rows11264_11520++screenA130300Rows11520_11776
theorem screenA130300Block11264_11776 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11264 screenA130300Boundary11776 screenA130300Rows11264_11776 :=
  screenA130300Block11264_11520.append screenA130300Block11520_11776

end V8.RealModel.ScreenGrid
