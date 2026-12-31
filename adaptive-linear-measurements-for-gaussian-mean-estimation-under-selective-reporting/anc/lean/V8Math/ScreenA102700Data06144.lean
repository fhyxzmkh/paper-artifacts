import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows06144_06176 : List CellEndpoint := [
  ⟨3538205,3818839⟩,
  ⟨3538119,3818759⟩,
  ⟨3538032,3818679⟩,
  ⟨3537946,3818599⟩,
  ⟨3537860,3818518⟩,
  ⟨3537774,3818438⟩,
  ⟨3537688,3818358⟩,
  ⟨3537601,3818278⟩,
  ⟨3537515,3818197⟩,
  ⟨3537429,3818117⟩,
  ⟨3537343,3818037⟩,
  ⟨3537257,3817957⟩,
  ⟨3537171,3817877⟩,
  ⟨3537085,3817796⟩,
  ⟨3536999,3817716⟩,
  ⟨3536913,3817636⟩,
  ⟨3536826,3817556⟩,
  ⟨3536740,3817476⟩,
  ⟨3536654,3817396⟩,
  ⟨3536568,3817316⟩,
  ⟨3536482,3817236⟩,
  ⟨3536396,3817155⟩,
  ⟨3536310,3817075⟩,
  ⟨3536224,3816995⟩,
  ⟨3536139,3816915⟩,
  ⟨3536053,3816835⟩,
  ⟨3535967,3816755⟩,
  ⟨3535881,3816675⟩,
  ⟨3535795,3816595⟩,
  ⟨3535709,3816515⟩,
  ⟨3535623,3816435⟩,
  ⟨3535537,3816355⟩
]

theorem screenA102700Block06144_06176 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06144 screenA102700Boundary06176 screenA102700Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6144 screenA102700Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06176_06208 : List CellEndpoint := [
  ⟨3535451,3816275⟩,
  ⟨3535365,3816195⟩,
  ⟨3535280,3816115⟩,
  ⟨3535194,3816036⟩,
  ⟨3535108,3815956⟩,
  ⟨3535022,3815876⟩,
  ⟨3534936,3815796⟩,
  ⟨3534851,3815716⟩,
  ⟨3534765,3815636⟩,
  ⟨3534679,3815556⟩,
  ⟨3534593,3815476⟩,
  ⟨3534508,3815397⟩,
  ⟨3534422,3815317⟩,
  ⟨3534336,3815237⟩,
  ⟨3534250,3815157⟩,
  ⟨3534165,3815077⟩,
  ⟨3534079,3814998⟩,
  ⟨3533993,3814918⟩,
  ⟨3533908,3814838⟩,
  ⟨3533822,3814758⟩,
  ⟨3533736,3814679⟩,
  ⟨3533651,3814599⟩,
  ⟨3533565,3814519⟩,
  ⟨3533480,3814440⟩,
  ⟨3533394,3814360⟩,
  ⟨3533308,3814280⟩,
  ⟨3533223,3814201⟩,
  ⟨3533137,3814121⟩,
  ⟨3533052,3814041⟩,
  ⟨3532966,3813962⟩,
  ⟨3532881,3813882⟩,
  ⟨3532795,3813803⟩
]

theorem screenA102700Block06176_06208 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06176 screenA102700Boundary06208 screenA102700Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6176 screenA102700Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06208_06240 : List CellEndpoint := [
  ⟨3532710,3813723⟩,
  ⟨3532624,3813643⟩,
  ⟨3532539,3813564⟩,
  ⟨3532453,3813484⟩,
  ⟨3532368,3813405⟩,
  ⟨3532282,3813325⟩,
  ⟨3532197,3813246⟩,
  ⟨3532112,3813166⟩,
  ⟨3532026,3813087⟩,
  ⟨3531941,3813007⟩,
  ⟨3531855,3812928⟩,
  ⟨3531770,3812848⟩,
  ⟨3531685,3812769⟩,
  ⟨3531599,3812689⟩,
  ⟨3531514,3812610⟩,
  ⟨3531429,3812531⟩,
  ⟨3531343,3812451⟩,
  ⟨3531258,3812372⟩,
  ⟨3531173,3812292⟩,
  ⟨3531088,3812213⟩,
  ⟨3531002,3812134⟩,
  ⟨3530917,3812054⟩,
  ⟨3530832,3811975⟩,
  ⟨3530747,3811896⟩,
  ⟨3530661,3811816⟩,
  ⟨3530576,3811737⟩,
  ⟨3530491,3811658⟩,
  ⟨3530406,3811578⟩,
  ⟨3530321,3811499⟩,
  ⟨3530235,3811420⟩,
  ⟨3530150,3811341⟩,
  ⟨3530065,3811261⟩
]

theorem screenA102700Block06208_06240 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06208 screenA102700Boundary06240 screenA102700Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6208 screenA102700Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06240_06272 : List CellEndpoint := [
  ⟨3529980,3811182⟩,
  ⟨3529895,3811103⟩,
  ⟨3529810,3811024⟩,
  ⟨3529725,3810945⟩,
  ⟨3529640,3810865⟩,
  ⟨3529555,3810786⟩,
  ⟨3529470,3810707⟩,
  ⟨3529385,3810628⟩,
  ⟨3529300,3810549⟩,
  ⟨3529215,3810470⟩,
  ⟨3529130,3810391⟩,
  ⟨3529045,3810312⟩,
  ⟨3528960,3810232⟩,
  ⟨3528875,3810153⟩,
  ⟨3528790,3810074⟩,
  ⟨3528705,3809995⟩,
  ⟨3528620,3809916⟩,
  ⟨3528535,3809837⟩,
  ⟨3528450,3809758⟩,
  ⟨3528365,3809679⟩,
  ⟨3528280,3809600⟩,
  ⟨3528195,3809521⟩,
  ⟨3528110,3809442⟩,
  ⟨3528026,3809363⟩,
  ⟨3527941,3809284⟩,
  ⟨3527856,3809205⟩,
  ⟨3527771,3809126⟩,
  ⟨3527686,3809047⟩,
  ⟨3527602,3808969⟩,
  ⟨3527517,3808890⟩,
  ⟨3527432,3808811⟩,
  ⟨3527347,3808732⟩
]

theorem screenA102700Block06240_06272 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06240 screenA102700Boundary06272 screenA102700Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6240 screenA102700Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06272_06304 : List CellEndpoint := [
  ⟨3527262,3808653⟩,
  ⟨3527178,3808574⟩,
  ⟨3527093,3808495⟩,
  ⟨3527008,3808416⟩,
  ⟨3526924,3808338⟩,
  ⟨3526839,3808259⟩,
  ⟨3526754,3808180⟩,
  ⟨3526670,3808101⟩,
  ⟨3526585,3808022⟩,
  ⟨3526500,3807944⟩,
  ⟨3526416,3807865⟩,
  ⟨3526331,3807786⟩,
  ⟨3526246,3807707⟩,
  ⟨3526162,3807629⟩,
  ⟨3526077,3807550⟩,
  ⟨3525993,3807471⟩,
  ⟨3525908,3807393⟩,
  ⟨3525823,3807314⟩,
  ⟨3525739,3807235⟩,
  ⟨3525654,3807157⟩,
  ⟨3525570,3807078⟩,
  ⟨3525485,3806999⟩,
  ⟨3525401,3806921⟩,
  ⟨3525316,3806842⟩,
  ⟨3525232,3806763⟩,
  ⟨3525147,3806685⟩,
  ⟨3525063,3806606⟩,
  ⟨3524978,3806528⟩,
  ⟨3524894,3806449⟩,
  ⟨3524810,3806371⟩,
  ⟨3524725,3806292⟩,
  ⟨3524641,3806214⟩
]

theorem screenA102700Block06272_06304 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06272 screenA102700Boundary06304 screenA102700Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6272 screenA102700Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06304_06336 : List CellEndpoint := [
  ⟨3524556,3806135⟩,
  ⟨3524472,3806057⟩,
  ⟨3524388,3805978⟩,
  ⟨3524303,3805900⟩,
  ⟨3524219,3805821⟩,
  ⟨3524135,3805743⟩,
  ⟨3524050,3805664⟩,
  ⟨3523966,3805586⟩,
  ⟨3523882,3805507⟩,
  ⟨3523797,3805429⟩,
  ⟨3523713,3805351⟩,
  ⟨3523629,3805272⟩,
  ⟨3523545,3805194⟩,
  ⟨3523460,3805115⟩,
  ⟨3523376,3805037⟩,
  ⟨3523292,3804959⟩,
  ⟨3523208,3804880⟩,
  ⟨3523123,3804802⟩,
  ⟨3523039,3804724⟩,
  ⟨3522955,3804645⟩,
  ⟨3522871,3804567⟩,
  ⟨3522787,3804489⟩,
  ⟨3522703,3804411⟩,
  ⟨3522619,3804332⟩,
  ⟨3522534,3804254⟩,
  ⟨3522450,3804176⟩,
  ⟨3522366,3804098⟩,
  ⟨3522282,3804019⟩,
  ⟨3522198,3803941⟩,
  ⟨3522114,3803863⟩,
  ⟨3522030,3803785⟩,
  ⟨3521946,3803707⟩
]

theorem screenA102700Block06304_06336 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06304 screenA102700Boundary06336 screenA102700Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6304 screenA102700Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06336_06368 : List CellEndpoint := [
  ⟨3521862,3803628⟩,
  ⟨3521778,3803550⟩,
  ⟨3521694,3803472⟩,
  ⟨3521610,3803394⟩,
  ⟨3521526,3803316⟩,
  ⟨3521442,3803238⟩,
  ⟨3521358,3803160⟩,
  ⟨3521274,3803082⟩,
  ⟨3521190,3803004⟩,
  ⟨3521106,3802925⟩,
  ⟨3521022,3802847⟩,
  ⟨3520938,3802769⟩,
  ⟨3520855,3802691⟩,
  ⟨3520771,3802613⟩,
  ⟨3520687,3802535⟩,
  ⟨3520603,3802457⟩,
  ⟨3520519,3802379⟩,
  ⟨3520435,3802301⟩,
  ⟨3520351,3802223⟩,
  ⟨3520268,3802145⟩,
  ⟨3520184,3802067⟩,
  ⟨3520100,3801990⟩,
  ⟨3520016,3801912⟩,
  ⟨3519932,3801834⟩,
  ⟨3519849,3801756⟩,
  ⟨3519765,3801678⟩,
  ⟨3519681,3801600⟩,
  ⟨3519597,3801522⟩,
  ⟨3519514,3801444⟩,
  ⟨3519430,3801366⟩,
  ⟨3519346,3801289⟩,
  ⟨3519263,3801211⟩
]

theorem screenA102700Block06336_06368 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06336 screenA102700Boundary06368 screenA102700Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6336 screenA102700Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06368_06400 : List CellEndpoint := [
  ⟨3519179,3801133⟩,
  ⟨3519095,3801055⟩,
  ⟨3519012,3800977⟩,
  ⟨3518928,3800900⟩,
  ⟨3518844,3800822⟩,
  ⟨3518761,3800744⟩,
  ⟨3518677,3800666⟩,
  ⟨3518594,3800589⟩,
  ⟨3518510,3800511⟩,
  ⟨3518427,3800433⟩,
  ⟨3518343,3800355⟩,
  ⟨3518259,3800278⟩,
  ⟨3518176,3800200⟩,
  ⟨3518092,3800122⟩,
  ⟨3518009,3800045⟩,
  ⟨3517925,3799967⟩,
  ⟨3517842,3799889⟩,
  ⟨3517758,3799812⟩,
  ⟨3517675,3799734⟩,
  ⟨3517591,3799657⟩,
  ⟨3517508,3799579⟩,
  ⟨3517425,3799501⟩,
  ⟨3517341,3799424⟩,
  ⟨3517258,3799346⟩,
  ⟨3517174,3799269⟩,
  ⟨3517091,3799191⟩,
  ⟨3517007,3799114⟩,
  ⟨3516924,3799036⟩,
  ⟨3516841,3798959⟩,
  ⟨3516757,3798881⟩,
  ⟨3516674,3798804⟩,
  ⟨3516591,3798726⟩
]

theorem screenA102700Block06368_06400 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06368 screenA102700Boundary06400 screenA102700Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6368 screenA102700Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06400_06432 : List CellEndpoint := [
  ⟨3516507,3798649⟩,
  ⟨3516424,3798571⟩,
  ⟨3516341,3798494⟩,
  ⟨3516257,3798416⟩,
  ⟨3516174,3798339⟩,
  ⟨3516091,3798261⟩,
  ⟨3516008,3798184⟩,
  ⟨3515924,3798107⟩,
  ⟨3515841,3798029⟩,
  ⟨3515758,3797952⟩,
  ⟨3515675,3797874⟩,
  ⟨3515592,3797797⟩,
  ⟨3515508,3797720⟩,
  ⟨3515425,3797642⟩,
  ⟨3515342,3797565⟩,
  ⟨3515259,3797488⟩,
  ⟨3515176,3797411⟩,
  ⟨3515093,3797333⟩,
  ⟨3515009,3797256⟩,
  ⟨3514926,3797179⟩,
  ⟨3514843,3797101⟩,
  ⟨3514760,3797024⟩,
  ⟨3514677,3796947⟩,
  ⟨3514594,3796870⟩,
  ⟨3514511,3796792⟩,
  ⟨3514428,3796715⟩,
  ⟨3514345,3796638⟩,
  ⟨3514262,3796561⟩,
  ⟨3514179,3796484⟩,
  ⟨3514096,3796407⟩,
  ⟨3514013,3796329⟩,
  ⟨3513930,3796252⟩
]

theorem screenA102700Block06400_06432 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06400 screenA102700Boundary06432 screenA102700Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6400 screenA102700Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06432_06464 : List CellEndpoint := [
  ⟨3513847,3796175⟩,
  ⟨3513764,3796098⟩,
  ⟨3513681,3796021⟩,
  ⟨3513598,3795944⟩,
  ⟨3513515,3795867⟩,
  ⟨3513432,3795790⟩,
  ⟨3513349,3795713⟩,
  ⟨3513267,3795636⟩,
  ⟨3513184,3795558⟩,
  ⟨3513101,3795481⟩,
  ⟨3513018,3795404⟩,
  ⟨3512935,3795327⟩,
  ⟨3512852,3795250⟩,
  ⟨3512769,3795173⟩,
  ⟨3512687,3795096⟩,
  ⟨3512604,3795019⟩,
  ⟨3512521,3794942⟩,
  ⟨3512438,3794866⟩,
  ⟨3512355,3794789⟩,
  ⟨3512273,3794712⟩,
  ⟨3512190,3794635⟩,
  ⟨3512107,3794558⟩,
  ⟨3512025,3794481⟩,
  ⟨3511942,3794404⟩,
  ⟨3511859,3794327⟩,
  ⟨3511776,3794250⟩,
  ⟨3511694,3794173⟩,
  ⟨3511611,3794097⟩,
  ⟨3511528,3794020⟩,
  ⟨3511446,3793943⟩,
  ⟨3511363,3793866⟩,
  ⟨3511280,3793789⟩
]

theorem screenA102700Block06432_06464 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06432 screenA102700Boundary06464 screenA102700Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6432 screenA102700Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06464_06496 : List CellEndpoint := [
  ⟨3511198,3793713⟩,
  ⟨3511115,3793636⟩,
  ⟨3511033,3793559⟩,
  ⟨3510950,3793482⟩,
  ⟨3510867,3793405⟩,
  ⟨3510785,3793329⟩,
  ⟨3510702,3793252⟩,
  ⟨3510620,3793175⟩,
  ⟨3510537,3793099⟩,
  ⟨3510455,3793022⟩,
  ⟨3510372,3792945⟩,
  ⟨3510290,3792868⟩,
  ⟨3510207,3792792⟩,
  ⟨3510125,3792715⟩,
  ⟨3510042,3792639⟩,
  ⟨3509960,3792562⟩,
  ⟨3509877,3792485⟩,
  ⟨3509795,3792409⟩,
  ⟨3509713,3792332⟩,
  ⟨3509630,3792255⟩,
  ⟨3509548,3792179⟩,
  ⟨3509465,3792102⟩,
  ⟨3509383,3792026⟩,
  ⟨3509301,3791949⟩,
  ⟨3509218,3791873⟩,
  ⟨3509136,3791796⟩,
  ⟨3509053,3791720⟩,
  ⟨3508971,3791643⟩,
  ⟨3508889,3791567⟩,
  ⟨3508807,3791490⟩,
  ⟨3508724,3791414⟩,
  ⟨3508642,3791337⟩
]

theorem screenA102700Block06464_06496 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06464 screenA102700Boundary06496 screenA102700Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6464 screenA102700Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06496_06528 : List CellEndpoint := [
  ⟨3508560,3791261⟩,
  ⟨3508477,3791184⟩,
  ⟨3508395,3791108⟩,
  ⟨3508313,3791031⟩,
  ⟨3508231,3790955⟩,
  ⟨3508148,3790879⟩,
  ⟨3508066,3790802⟩,
  ⟨3507984,3790726⟩,
  ⟨3507902,3790649⟩,
  ⟨3507820,3790573⟩,
  ⟨3507737,3790497⟩,
  ⟨3507655,3790420⟩,
  ⟨3507573,3790344⟩,
  ⟨3507491,3790268⟩,
  ⟨3507409,3790191⟩,
  ⟨3507327,3790115⟩,
  ⟨3507245,3790039⟩,
  ⟨3507163,3789962⟩,
  ⟨3507080,3789886⟩,
  ⟨3506998,3789810⟩,
  ⟨3506916,3789734⟩,
  ⟨3506834,3789657⟩,
  ⟨3506752,3789581⟩,
  ⟨3506670,3789505⟩,
  ⟨3506588,3789429⟩,
  ⟨3506506,3789353⟩,
  ⟨3506424,3789276⟩,
  ⟨3506342,3789200⟩,
  ⟨3506260,3789124⟩,
  ⟨3506178,3789048⟩,
  ⟨3506096,3788972⟩,
  ⟨3506014,3788896⟩
]

theorem screenA102700Block06496_06528 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06496 screenA102700Boundary06528 screenA102700Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6496 screenA102700Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06528_06560 : List CellEndpoint := [
  ⟨3505932,3788819⟩,
  ⟨3505850,3788743⟩,
  ⟨3505769,3788667⟩,
  ⟨3505687,3788591⟩,
  ⟨3505605,3788515⟩,
  ⟨3505523,3788439⟩,
  ⟨3505441,3788363⟩,
  ⟨3505359,3788287⟩,
  ⟨3505277,3788211⟩,
  ⟨3505195,3788135⟩,
  ⟨3505114,3788059⟩,
  ⟨3505032,3787983⟩,
  ⟨3504950,3787907⟩,
  ⟨3504868,3787831⟩,
  ⟨3504786,3787755⟩,
  ⟨3504705,3787679⟩,
  ⟨3504623,3787603⟩,
  ⟨3504541,3787527⟩,
  ⟨3504459,3787451⟩,
  ⟨3504378,3787375⟩,
  ⟨3504296,3787299⟩,
  ⟨3504214,3787223⟩,
  ⟨3504132,3787147⟩,
  ⟨3504051,3787071⟩,
  ⟨3503969,3786995⟩,
  ⟨3503887,3786920⟩,
  ⟨3503806,3786844⟩,
  ⟨3503724,3786768⟩,
  ⟨3503642,3786692⟩,
  ⟨3503561,3786616⟩,
  ⟨3503479,3786540⟩,
  ⟨3503398,3786465⟩
]

theorem screenA102700Block06528_06560 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06528 screenA102700Boundary06560 screenA102700Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6528 screenA102700Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06560_06592 : List CellEndpoint := [
  ⟨3503316,3786389⟩,
  ⟨3503234,3786313⟩,
  ⟨3503153,3786237⟩,
  ⟨3503071,3786161⟩,
  ⟨3502990,3786086⟩,
  ⟨3502908,3786010⟩,
  ⟨3502827,3785934⟩,
  ⟨3502745,3785858⟩,
  ⟨3502663,3785783⟩,
  ⟨3502582,3785707⟩,
  ⟨3502500,3785631⟩,
  ⟨3502419,3785556⟩,
  ⟨3502338,3785480⟩,
  ⟨3502256,3785404⟩,
  ⟨3502175,3785329⟩,
  ⟨3502093,3785253⟩,
  ⟨3502012,3785177⟩,
  ⟨3501930,3785102⟩,
  ⟨3501849,3785026⟩,
  ⟨3501767,3784950⟩,
  ⟨3501686,3784875⟩,
  ⟨3501605,3784799⟩,
  ⟨3501523,3784724⟩,
  ⟨3501442,3784648⟩,
  ⟨3501361,3784573⟩,
  ⟨3501279,3784497⟩,
  ⟨3501198,3784422⟩,
  ⟨3501117,3784346⟩,
  ⟨3501035,3784270⟩,
  ⟨3500954,3784195⟩,
  ⟨3500873,3784119⟩,
  ⟨3500791,3784044⟩
]

theorem screenA102700Block06560_06592 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06560 screenA102700Boundary06592 screenA102700Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6560 screenA102700Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06592_06624 : List CellEndpoint := [
  ⟨3500710,3783969⟩,
  ⟨3500629,3783893⟩,
  ⟨3500548,3783818⟩,
  ⟨3500466,3783742⟩,
  ⟨3500385,3783667⟩,
  ⟨3500304,3783591⟩,
  ⟨3500223,3783516⟩,
  ⟨3500142,3783440⟩,
  ⟨3500060,3783365⟩,
  ⟨3499979,3783290⟩,
  ⟨3499898,3783214⟩,
  ⟨3499817,3783139⟩,
  ⟨3499736,3783064⟩,
  ⟨3499655,3782988⟩,
  ⟨3499573,3782913⟩,
  ⟨3499492,3782838⟩,
  ⟨3499411,3782762⟩,
  ⟨3499330,3782687⟩,
  ⟨3499249,3782612⟩,
  ⟨3499168,3782536⟩,
  ⟨3499087,3782461⟩,
  ⟨3499006,3782386⟩,
  ⟨3498925,3782311⟩,
  ⟨3498844,3782235⟩,
  ⟨3498763,3782160⟩,
  ⟨3498682,3782085⟩,
  ⟨3498601,3782010⟩,
  ⟨3498520,3781934⟩,
  ⟨3498439,3781859⟩,
  ⟨3498358,3781784⟩,
  ⟨3498277,3781709⟩,
  ⟨3498196,3781634⟩
]

theorem screenA102700Block06592_06624 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06592 screenA102700Boundary06624 screenA102700Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6592 screenA102700Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06624_06656 : List CellEndpoint := [
  ⟨3498115,3781559⟩,
  ⟨3498034,3781483⟩,
  ⟨3497953,3781408⟩,
  ⟨3497872,3781333⟩,
  ⟨3497791,3781258⟩,
  ⟨3497710,3781183⟩,
  ⟨3497630,3781108⟩,
  ⟨3497549,3781033⟩,
  ⟨3497468,3780958⟩,
  ⟨3497387,3780883⟩,
  ⟨3497306,3780808⟩,
  ⟨3497225,3780733⟩,
  ⟨3497144,3780658⟩,
  ⟨3497064,3780583⟩,
  ⟨3496983,3780508⟩,
  ⟨3496902,3780432⟩,
  ⟨3496821,3780358⟩,
  ⟨3496741,3780283⟩,
  ⟨3496660,3780208⟩,
  ⟨3496579,3780133⟩,
  ⟨3496498,3780058⟩,
  ⟨3496418,3779983⟩,
  ⟨3496337,3779908⟩,
  ⟨3496256,3779833⟩,
  ⟨3496176,3779758⟩,
  ⟨3496095,3779683⟩,
  ⟨3496014,3779608⟩,
  ⟨3495934,3779533⟩,
  ⟨3495853,3779458⟩,
  ⟨3495772,3779383⟩,
  ⟨3495692,3779309⟩,
  ⟨3495611,3779234⟩
]

theorem screenA102700Block06624_06656 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06624 screenA102700Boundary06656 screenA102700Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 6624 screenA102700Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows06144_06208 : List CellEndpoint := screenA102700Rows06144_06176++screenA102700Rows06176_06208
theorem screenA102700Block06144_06208 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06144 screenA102700Boundary06208 screenA102700Rows06144_06208 :=
  screenA102700Block06144_06176.append screenA102700Block06176_06208

def screenA102700Rows06208_06272 : List CellEndpoint := screenA102700Rows06208_06240++screenA102700Rows06240_06272
theorem screenA102700Block06208_06272 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06208 screenA102700Boundary06272 screenA102700Rows06208_06272 :=
  screenA102700Block06208_06240.append screenA102700Block06240_06272

def screenA102700Rows06144_06272 : List CellEndpoint := screenA102700Rows06144_06208++screenA102700Rows06208_06272
theorem screenA102700Block06144_06272 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06144 screenA102700Boundary06272 screenA102700Rows06144_06272 :=
  screenA102700Block06144_06208.append screenA102700Block06208_06272

def screenA102700Rows06272_06336 : List CellEndpoint := screenA102700Rows06272_06304++screenA102700Rows06304_06336
theorem screenA102700Block06272_06336 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06272 screenA102700Boundary06336 screenA102700Rows06272_06336 :=
  screenA102700Block06272_06304.append screenA102700Block06304_06336

def screenA102700Rows06336_06400 : List CellEndpoint := screenA102700Rows06336_06368++screenA102700Rows06368_06400
theorem screenA102700Block06336_06400 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06336 screenA102700Boundary06400 screenA102700Rows06336_06400 :=
  screenA102700Block06336_06368.append screenA102700Block06368_06400

def screenA102700Rows06272_06400 : List CellEndpoint := screenA102700Rows06272_06336++screenA102700Rows06336_06400
theorem screenA102700Block06272_06400 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06272 screenA102700Boundary06400 screenA102700Rows06272_06400 :=
  screenA102700Block06272_06336.append screenA102700Block06336_06400

def screenA102700Rows06144_06400 : List CellEndpoint := screenA102700Rows06144_06272++screenA102700Rows06272_06400
theorem screenA102700Block06144_06400 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06144 screenA102700Boundary06400 screenA102700Rows06144_06400 :=
  screenA102700Block06144_06272.append screenA102700Block06272_06400

def screenA102700Rows06400_06464 : List CellEndpoint := screenA102700Rows06400_06432++screenA102700Rows06432_06464
theorem screenA102700Block06400_06464 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06400 screenA102700Boundary06464 screenA102700Rows06400_06464 :=
  screenA102700Block06400_06432.append screenA102700Block06432_06464

def screenA102700Rows06464_06528 : List CellEndpoint := screenA102700Rows06464_06496++screenA102700Rows06496_06528
theorem screenA102700Block06464_06528 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06464 screenA102700Boundary06528 screenA102700Rows06464_06528 :=
  screenA102700Block06464_06496.append screenA102700Block06496_06528

def screenA102700Rows06400_06528 : List CellEndpoint := screenA102700Rows06400_06464++screenA102700Rows06464_06528
theorem screenA102700Block06400_06528 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06400 screenA102700Boundary06528 screenA102700Rows06400_06528 :=
  screenA102700Block06400_06464.append screenA102700Block06464_06528

def screenA102700Rows06528_06592 : List CellEndpoint := screenA102700Rows06528_06560++screenA102700Rows06560_06592
theorem screenA102700Block06528_06592 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06528 screenA102700Boundary06592 screenA102700Rows06528_06592 :=
  screenA102700Block06528_06560.append screenA102700Block06560_06592

def screenA102700Rows06592_06656 : List CellEndpoint := screenA102700Rows06592_06624++screenA102700Rows06624_06656
theorem screenA102700Block06592_06656 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06592 screenA102700Boundary06656 screenA102700Rows06592_06656 :=
  screenA102700Block06592_06624.append screenA102700Block06624_06656

def screenA102700Rows06528_06656 : List CellEndpoint := screenA102700Rows06528_06592++screenA102700Rows06592_06656
theorem screenA102700Block06528_06656 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06528 screenA102700Boundary06656 screenA102700Rows06528_06656 :=
  screenA102700Block06528_06592.append screenA102700Block06592_06656

def screenA102700Rows06400_06656 : List CellEndpoint := screenA102700Rows06400_06528++screenA102700Rows06528_06656
theorem screenA102700Block06400_06656 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06400 screenA102700Boundary06656 screenA102700Rows06400_06656 :=
  screenA102700Block06400_06528.append screenA102700Block06528_06656

def screenA102700Rows06144_06656 : List CellEndpoint := screenA102700Rows06144_06400++screenA102700Rows06400_06656
theorem screenA102700Block06144_06656 : GridCertificateBlock screenA102700Parameters screenA102700Boundary06144 screenA102700Boundary06656 screenA102700Rows06144_06656 :=
  screenA102700Block06144_06400.append screenA102700Block06400_06656

end V8.RealModel.ScreenGrid
