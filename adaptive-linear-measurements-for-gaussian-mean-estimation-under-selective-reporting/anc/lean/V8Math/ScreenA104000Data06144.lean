import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows06144_06176 : List CellEndpoint := [
  ⟨3541667,3822063⟩,
  ⟨3541581,3821983⟩,
  ⟨3541495,3821903⟩,
  ⟨3541408,3821823⟩,
  ⟨3541322,3821742⟩,
  ⟨3541236,3821662⟩,
  ⟨3541150,3821582⟩,
  ⟨3541064,3821502⟩,
  ⟨3540978,3821422⟩,
  ⟨3540892,3821342⟩,
  ⟨3540806,3821261⟩,
  ⟨3540720,3821181⟩,
  ⟨3540634,3821101⟩,
  ⟨3540548,3821021⟩,
  ⟨3540462,3820941⟩,
  ⟨3540376,3820861⟩,
  ⟨3540290,3820781⟩,
  ⟨3540204,3820701⟩,
  ⟨3540118,3820621⟩,
  ⟨3540032,3820541⟩,
  ⟨3539946,3820461⟩,
  ⟨3539860,3820381⟩,
  ⟨3539774,3820301⟩,
  ⟨3539688,3820221⟩,
  ⟨3539603,3820141⟩,
  ⟨3539517,3820061⟩,
  ⟨3539431,3819981⟩,
  ⟨3539345,3819901⟩,
  ⟨3539259,3819821⟩,
  ⟨3539173,3819741⟩,
  ⟨3539087,3819661⟩,
  ⟨3539002,3819581⟩
]

theorem screenA104000Block06144_06176 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06144 screenA104000Boundary06176 screenA104000Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6144 screenA104000Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06176_06208 : List CellEndpoint := [
  ⟨3538916,3819501⟩,
  ⟨3538830,3819421⟩,
  ⟨3538744,3819341⟩,
  ⟨3538659,3819262⟩,
  ⟨3538573,3819182⟩,
  ⟨3538487,3819102⟩,
  ⟨3538401,3819022⟩,
  ⟨3538316,3818942⟩,
  ⟨3538230,3818862⟩,
  ⟨3538144,3818783⟩,
  ⟨3538059,3818703⟩,
  ⟨3537973,3818623⟩,
  ⟨3537887,3818543⟩,
  ⟨3537802,3818464⟩,
  ⟨3537716,3818384⟩,
  ⟨3537631,3818304⟩,
  ⟨3537545,3818225⟩,
  ⟨3537459,3818145⟩,
  ⟨3537374,3818065⟩,
  ⟨3537288,3817985⟩,
  ⟨3537203,3817906⟩,
  ⟨3537117,3817826⟩,
  ⟨3537032,3817747⟩,
  ⟨3536946,3817667⟩,
  ⟨3536861,3817587⟩,
  ⟨3536775,3817508⟩,
  ⟨3536690,3817428⟩,
  ⟨3536604,3817349⟩,
  ⟨3536519,3817269⟩,
  ⟨3536433,3817189⟩,
  ⟨3536348,3817110⟩,
  ⟨3536263,3817030⟩
]

theorem screenA104000Block06176_06208 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06176 screenA104000Boundary06208 screenA104000Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6176 screenA104000Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06208_06240 : List CellEndpoint := [
  ⟨3536177,3816951⟩,
  ⟨3536092,3816871⟩,
  ⟨3536006,3816792⟩,
  ⟨3535921,3816712⟩,
  ⟨3535836,3816633⟩,
  ⟨3535750,3816553⟩,
  ⟨3535665,3816474⟩,
  ⟨3535580,3816394⟩,
  ⟨3535494,3816315⟩,
  ⟨3535409,3816236⟩,
  ⟨3535324,3816156⟩,
  ⟨3535239,3816077⟩,
  ⟨3535153,3815997⟩,
  ⟨3535068,3815918⟩,
  ⟨3534983,3815839⟩,
  ⟨3534898,3815759⟩,
  ⟨3534812,3815680⟩,
  ⟨3534727,3815601⟩,
  ⟨3534642,3815521⟩,
  ⟨3534557,3815442⟩,
  ⟨3534472,3815363⟩,
  ⟨3534386,3815283⟩,
  ⟨3534301,3815204⟩,
  ⟨3534216,3815125⟩,
  ⟨3534131,3815046⟩,
  ⟨3534046,3814966⟩,
  ⟨3533961,3814887⟩,
  ⟨3533876,3814808⟩,
  ⟨3533791,3814729⟩,
  ⟨3533705,3814649⟩,
  ⟨3533620,3814570⟩,
  ⟨3533535,3814491⟩
]

theorem screenA104000Block06208_06240 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06208 screenA104000Boundary06240 screenA104000Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6208 screenA104000Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06240_06272 : List CellEndpoint := [
  ⟨3533450,3814412⟩,
  ⟨3533365,3814333⟩,
  ⟨3533280,3814254⟩,
  ⟨3533195,3814175⟩,
  ⟨3533110,3814095⟩,
  ⟨3533025,3814016⟩,
  ⟨3532940,3813937⟩,
  ⟨3532855,3813858⟩,
  ⟨3532770,3813779⟩,
  ⟨3532685,3813700⟩,
  ⟨3532601,3813621⟩,
  ⟨3532516,3813542⟩,
  ⟨3532431,3813463⟩,
  ⟨3532346,3813384⟩,
  ⟨3532261,3813305⟩,
  ⟨3532176,3813226⟩,
  ⟨3532091,3813147⟩,
  ⟨3532006,3813068⟩,
  ⟨3531922,3812989⟩,
  ⟨3531837,3812910⟩,
  ⟨3531752,3812831⟩,
  ⟨3531667,3812752⟩,
  ⟨3531582,3812673⟩,
  ⟨3531498,3812594⟩,
  ⟨3531413,3812515⟩,
  ⟨3531328,3812436⟩,
  ⟨3531243,3812358⟩,
  ⟨3531159,3812279⟩,
  ⟨3531074,3812200⟩,
  ⟨3530989,3812121⟩,
  ⟨3530905,3812042⟩,
  ⟨3530820,3811963⟩
]

theorem screenA104000Block06240_06272 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06240 screenA104000Boundary06272 screenA104000Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6240 screenA104000Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06272_06304 : List CellEndpoint := [
  ⟨3530735,3811885⟩,
  ⟨3530651,3811806⟩,
  ⟨3530566,3811727⟩,
  ⟨3530481,3811648⟩,
  ⟨3530397,3811569⟩,
  ⟨3530312,3811491⟩,
  ⟨3530227,3811412⟩,
  ⟨3530143,3811333⟩,
  ⟨3530058,3811255⟩,
  ⟨3529974,3811176⟩,
  ⟨3529889,3811097⟩,
  ⟨3529805,3811018⟩,
  ⟨3529720,3810940⟩,
  ⟨3529636,3810861⟩,
  ⟨3529551,3810782⟩,
  ⟨3529467,3810704⟩,
  ⟨3529382,3810625⟩,
  ⟨3529298,3810547⟩,
  ⟨3529213,3810468⟩,
  ⟨3529129,3810389⟩,
  ⟨3529044,3810311⟩,
  ⟨3528960,3810232⟩,
  ⟨3528876,3810154⟩,
  ⟨3528791,3810075⟩,
  ⟨3528707,3809997⟩,
  ⟨3528622,3809918⟩,
  ⟨3528538,3809839⟩,
  ⟨3528454,3809761⟩,
  ⟨3528369,3809682⟩,
  ⟨3528285,3809604⟩,
  ⟨3528201,3809526⟩,
  ⟨3528116,3809447⟩
]

theorem screenA104000Block06272_06304 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06272 screenA104000Boundary06304 screenA104000Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6272 screenA104000Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06304_06336 : List CellEndpoint := [
  ⟨3528032,3809369⟩,
  ⟨3527948,3809290⟩,
  ⟨3527863,3809212⟩,
  ⟨3527779,3809133⟩,
  ⟨3527695,3809055⟩,
  ⟨3527611,3808977⟩,
  ⟨3527526,3808898⟩,
  ⟨3527442,3808820⟩,
  ⟨3527358,3808741⟩,
  ⟨3527274,3808663⟩,
  ⟨3527190,3808585⟩,
  ⟨3527105,3808506⟩,
  ⟨3527021,3808428⟩,
  ⟨3526937,3808350⟩,
  ⟨3526853,3808271⟩,
  ⟨3526769,3808193⟩,
  ⟨3526685,3808115⟩,
  ⟨3526601,3808037⟩,
  ⟨3526517,3807958⟩,
  ⟨3526432,3807880⟩,
  ⟨3526348,3807802⟩,
  ⟨3526264,3807724⟩,
  ⟨3526180,3807645⟩,
  ⟨3526096,3807567⟩,
  ⟨3526012,3807489⟩,
  ⟨3525928,3807411⟩,
  ⟨3525844,3807333⟩,
  ⟨3525760,3807255⟩,
  ⟨3525676,3807176⟩,
  ⟨3525592,3807098⟩,
  ⟨3525508,3807020⟩,
  ⟨3525424,3806942⟩
]

theorem screenA104000Block06304_06336 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06304 screenA104000Boundary06336 screenA104000Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6304 screenA104000Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06336_06368 : List CellEndpoint := [
  ⟨3525340,3806864⟩,
  ⟨3525256,3806786⟩,
  ⟨3525172,3806708⟩,
  ⟨3525088,3806630⟩,
  ⟨3525005,3806552⟩,
  ⟨3524921,3806474⟩,
  ⟨3524837,3806396⟩,
  ⟨3524753,3806317⟩,
  ⟨3524669,3806239⟩,
  ⟨3524585,3806161⟩,
  ⟨3524501,3806083⟩,
  ⟨3524418,3806005⟩,
  ⟨3524334,3805928⟩,
  ⟨3524250,3805850⟩,
  ⟨3524166,3805772⟩,
  ⟨3524082,3805694⟩,
  ⟨3523999,3805616⟩,
  ⟨3523915,3805538⟩,
  ⟨3523831,3805460⟩,
  ⟨3523747,3805382⟩,
  ⟨3523664,3805304⟩,
  ⟨3523580,3805226⟩,
  ⟨3523496,3805148⟩,
  ⟨3523413,3805071⟩,
  ⟨3523329,3804993⟩,
  ⟨3523245,3804915⟩,
  ⟨3523162,3804837⟩,
  ⟨3523078,3804759⟩,
  ⟨3522994,3804681⟩,
  ⟨3522911,3804604⟩,
  ⟨3522827,3804526⟩,
  ⟨3522744,3804448⟩
]

theorem screenA104000Block06336_06368 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06336 screenA104000Boundary06368 screenA104000Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6336 screenA104000Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06368_06400 : List CellEndpoint := [
  ⟨3522660,3804370⟩,
  ⟨3522576,3804293⟩,
  ⟨3522493,3804215⟩,
  ⟨3522409,3804137⟩,
  ⟨3522326,3804059⟩,
  ⟨3522242,3803982⟩,
  ⟨3522159,3803904⟩,
  ⟨3522075,3803826⟩,
  ⟨3521992,3803749⟩,
  ⟨3521908,3803671⟩,
  ⟨3521825,3803593⟩,
  ⟨3521741,3803516⟩,
  ⟨3521658,3803438⟩,
  ⟨3521574,3803360⟩,
  ⟨3521491,3803283⟩,
  ⟨3521408,3803205⟩,
  ⟨3521324,3803128⟩,
  ⟨3521241,3803050⟩,
  ⟨3521157,3802973⟩,
  ⟨3521074,3802895⟩,
  ⟨3520991,3802817⟩,
  ⟨3520907,3802740⟩,
  ⟨3520824,3802662⟩,
  ⟨3520741,3802585⟩,
  ⟨3520657,3802507⟩,
  ⟨3520574,3802430⟩,
  ⟨3520491,3802352⟩,
  ⟨3520407,3802275⟩,
  ⟨3520324,3802198⟩,
  ⟨3520241,3802120⟩,
  ⟨3520158,3802043⟩,
  ⟨3520074,3801965⟩
]

theorem screenA104000Block06368_06400 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06368 screenA104000Boundary06400 screenA104000Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6368 screenA104000Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06400_06432 : List CellEndpoint := [
  ⟨3519991,3801888⟩,
  ⟨3519908,3801810⟩,
  ⟨3519825,3801733⟩,
  ⟨3519742,3801656⟩,
  ⟨3519658,3801578⟩,
  ⟨3519575,3801501⟩,
  ⟨3519492,3801424⟩,
  ⟨3519409,3801346⟩,
  ⟨3519326,3801269⟩,
  ⟨3519243,3801192⟩,
  ⟨3519159,3801114⟩,
  ⟨3519076,3801037⟩,
  ⟨3518993,3800960⟩,
  ⟨3518910,3800882⟩,
  ⟨3518827,3800805⟩,
  ⟨3518744,3800728⟩,
  ⟨3518661,3800651⟩,
  ⟨3518578,3800573⟩,
  ⟨3518495,3800496⟩,
  ⟨3518412,3800419⟩,
  ⟨3518329,3800342⟩,
  ⟨3518246,3800265⟩,
  ⟨3518163,3800187⟩,
  ⟨3518080,3800110⟩,
  ⟨3517997,3800033⟩,
  ⟨3517914,3799956⟩,
  ⟨3517831,3799879⟩,
  ⟨3517748,3799802⟩,
  ⟨3517665,3799725⟩,
  ⟨3517582,3799647⟩,
  ⟨3517499,3799570⟩,
  ⟨3517416,3799493⟩
]

theorem screenA104000Block06400_06432 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06400 screenA104000Boundary06432 screenA104000Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6400 screenA104000Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06432_06464 : List CellEndpoint := [
  ⟨3517333,3799416⟩,
  ⟨3517251,3799339⟩,
  ⟨3517168,3799262⟩,
  ⟨3517085,3799185⟩,
  ⟨3517002,3799108⟩,
  ⟨3516919,3799031⟩,
  ⟨3516836,3798954⟩,
  ⟨3516754,3798877⟩,
  ⟨3516671,3798800⟩,
  ⟨3516588,3798723⟩,
  ⟨3516505,3798646⟩,
  ⟨3516422,3798569⟩,
  ⟨3516340,3798492⟩,
  ⟨3516257,3798415⟩,
  ⟨3516174,3798338⟩,
  ⟨3516092,3798261⟩,
  ⟨3516009,3798185⟩,
  ⟨3515926,3798108⟩,
  ⟨3515843,3798031⟩,
  ⟨3515761,3797954⟩,
  ⟨3515678,3797877⟩,
  ⟨3515595,3797800⟩,
  ⟨3515513,3797723⟩,
  ⟨3515430,3797647⟩,
  ⟨3515347,3797570⟩,
  ⟨3515265,3797493⟩,
  ⟨3515182,3797416⟩,
  ⟨3515100,3797339⟩,
  ⟨3515017,3797263⟩,
  ⟨3514935,3797186⟩,
  ⟨3514852,3797109⟩,
  ⟨3514769,3797032⟩
]

theorem screenA104000Block06432_06464 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06432 screenA104000Boundary06464 screenA104000Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6432 screenA104000Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06464_06496 : List CellEndpoint := [
  ⟨3514687,3796956⟩,
  ⟨3514604,3796879⟩,
  ⟨3514522,3796802⟩,
  ⟨3514439,3796725⟩,
  ⟨3514357,3796649⟩,
  ⟨3514274,3796572⟩,
  ⟨3514192,3796495⟩,
  ⟨3514109,3796419⟩,
  ⟨3514027,3796342⟩,
  ⟨3513945,3796265⟩,
  ⟨3513862,3796189⟩,
  ⟨3513780,3796112⟩,
  ⟨3513697,3796036⟩,
  ⟨3513615,3795959⟩,
  ⟨3513533,3795882⟩,
  ⟨3513450,3795806⟩,
  ⟨3513368,3795729⟩,
  ⟨3513286,3795653⟩,
  ⟨3513203,3795576⟩,
  ⟨3513121,3795500⟩,
  ⟨3513039,3795423⟩,
  ⟨3512956,3795347⟩,
  ⟨3512874,3795270⟩,
  ⟨3512792,3795194⟩,
  ⟨3512709,3795117⟩,
  ⟨3512627,3795041⟩,
  ⟨3512545,3794964⟩,
  ⟨3512463,3794888⟩,
  ⟨3512380,3794811⟩,
  ⟨3512298,3794735⟩,
  ⟨3512216,3794658⟩,
  ⟨3512134,3794582⟩
]

theorem screenA104000Block06464_06496 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06464 screenA104000Boundary06496 screenA104000Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6464 screenA104000Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06496_06528 : List CellEndpoint := [
  ⟨3512051,3794506⟩,
  ⟨3511969,3794429⟩,
  ⟨3511887,3794353⟩,
  ⟨3511805,3794276⟩,
  ⟨3511723,3794200⟩,
  ⟨3511641,3794124⟩,
  ⟨3511559,3794047⟩,
  ⟨3511476,3793971⟩,
  ⟨3511394,3793895⟩,
  ⟨3511312,3793818⟩,
  ⟨3511230,3793742⟩,
  ⟨3511148,3793666⟩,
  ⟨3511066,3793590⟩,
  ⟨3510984,3793513⟩,
  ⟨3510902,3793437⟩,
  ⟨3510820,3793361⟩,
  ⟨3510738,3793285⟩,
  ⟨3510656,3793208⟩,
  ⟨3510574,3793132⟩,
  ⟨3510492,3793056⟩,
  ⟨3510410,3792980⟩,
  ⟨3510328,3792903⟩,
  ⟨3510246,3792827⟩,
  ⟨3510164,3792751⟩,
  ⟨3510082,3792675⟩,
  ⟨3510000,3792599⟩,
  ⟨3509918,3792523⟩,
  ⟨3509836,3792447⟩,
  ⟨3509754,3792371⟩,
  ⟨3509673,3792294⟩,
  ⟨3509591,3792218⟩,
  ⟨3509509,3792142⟩
]

theorem screenA104000Block06496_06528 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06496 screenA104000Boundary06528 screenA104000Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6496 screenA104000Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06528_06560 : List CellEndpoint := [
  ⟨3509427,3792066⟩,
  ⟨3509345,3791990⟩,
  ⟨3509263,3791914⟩,
  ⟨3509181,3791838⟩,
  ⟨3509100,3791762⟩,
  ⟨3509018,3791686⟩,
  ⟨3508936,3791610⟩,
  ⟨3508854,3791534⟩,
  ⟨3508772,3791458⟩,
  ⟨3508691,3791382⟩,
  ⟨3508609,3791306⟩,
  ⟨3508527,3791230⟩,
  ⟨3508446,3791154⟩,
  ⟨3508364,3791078⟩,
  ⟨3508282,3791002⟩,
  ⟨3508200,3790926⟩,
  ⟨3508119,3790850⟩,
  ⟨3508037,3790775⟩,
  ⟨3507955,3790699⟩,
  ⟨3507874,3790623⟩,
  ⟨3507792,3790547⟩,
  ⟨3507710,3790471⟩,
  ⟨3507629,3790395⟩,
  ⟨3507547,3790319⟩,
  ⟨3507466,3790244⟩,
  ⟨3507384,3790168⟩,
  ⟨3507302,3790092⟩,
  ⟨3507221,3790016⟩,
  ⟨3507139,3789940⟩,
  ⟨3507058,3789865⟩,
  ⟨3506976,3789789⟩,
  ⟨3506895,3789713⟩
]

theorem screenA104000Block06528_06560 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06528 screenA104000Boundary06560 screenA104000Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6528 screenA104000Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06560_06592 : List CellEndpoint := [
  ⟨3506813,3789637⟩,
  ⟨3506732,3789562⟩,
  ⟨3506650,3789486⟩,
  ⟨3506569,3789410⟩,
  ⟨3506487,3789334⟩,
  ⟨3506406,3789259⟩,
  ⟨3506324,3789183⟩,
  ⟨3506243,3789107⟩,
  ⟨3506161,3789032⟩,
  ⟨3506080,3788956⟩,
  ⟨3505999,3788880⟩,
  ⟨3505917,3788805⟩,
  ⟨3505836,3788729⟩,
  ⟨3505754,3788654⟩,
  ⟨3505673,3788578⟩,
  ⟨3505592,3788502⟩,
  ⟨3505510,3788427⟩,
  ⟨3505429,3788351⟩,
  ⟨3505348,3788276⟩,
  ⟨3505266,3788200⟩,
  ⟨3505185,3788125⟩,
  ⟨3505104,3788049⟩,
  ⟨3505022,3787974⟩,
  ⟨3504941,3787898⟩,
  ⟨3504860,3787823⟩,
  ⟨3504779,3787747⟩,
  ⟨3504697,3787672⟩,
  ⟨3504616,3787596⟩,
  ⟨3504535,3787521⟩,
  ⟨3504454,3787445⟩,
  ⟨3504373,3787370⟩,
  ⟨3504291,3787294⟩
]

theorem screenA104000Block06560_06592 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06560 screenA104000Boundary06592 screenA104000Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6560 screenA104000Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06592_06624 : List CellEndpoint := [
  ⟨3504210,3787219⟩,
  ⟨3504129,3787144⟩,
  ⟨3504048,3787068⟩,
  ⟨3503967,3786993⟩,
  ⟨3503886,3786917⟩,
  ⟨3503804,3786842⟩,
  ⟨3503723,3786767⟩,
  ⟨3503642,3786691⟩,
  ⟨3503561,3786616⟩,
  ⟨3503480,3786541⟩,
  ⟨3503399,3786465⟩,
  ⟨3503318,3786390⟩,
  ⟨3503237,3786315⟩,
  ⟨3503156,3786239⟩,
  ⟨3503075,3786164⟩,
  ⟨3502994,3786089⟩,
  ⟨3502913,3786014⟩,
  ⟨3502832,3785938⟩,
  ⟨3502751,3785863⟩,
  ⟨3502670,3785788⟩,
  ⟨3502589,3785713⟩,
  ⟨3502508,3785638⟩,
  ⟨3502427,3785562⟩,
  ⟨3502346,3785487⟩,
  ⟨3502265,3785412⟩,
  ⟨3502184,3785337⟩,
  ⟨3502103,3785262⟩,
  ⟨3502022,3785186⟩,
  ⟨3501941,3785111⟩,
  ⟨3501860,3785036⟩,
  ⟨3501779,3784961⟩,
  ⟨3501699,3784886⟩
]

theorem screenA104000Block06592_06624 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06592 screenA104000Boundary06624 screenA104000Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6592 screenA104000Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06624_06656 : List CellEndpoint := [
  ⟨3501618,3784811⟩,
  ⟨3501537,3784736⟩,
  ⟨3501456,3784661⟩,
  ⟨3501375,3784586⟩,
  ⟨3501294,3784511⟩,
  ⟨3501214,3784436⟩,
  ⟨3501133,3784361⟩,
  ⟨3501052,3784286⟩,
  ⟨3500971,3784210⟩,
  ⟨3500891,3784135⟩,
  ⟨3500810,3784060⟩,
  ⟨3500729,3783985⟩,
  ⟨3500648,3783911⟩,
  ⟨3500568,3783836⟩,
  ⟨3500487,3783761⟩,
  ⟨3500406,3783686⟩,
  ⟨3500325,3783611⟩,
  ⟨3500245,3783536⟩,
  ⟨3500164,3783461⟩,
  ⟨3500083,3783386⟩,
  ⟨3500003,3783311⟩,
  ⟨3499922,3783236⟩,
  ⟨3499842,3783161⟩,
  ⟨3499761,3783086⟩,
  ⟨3499680,3783012⟩,
  ⟨3499600,3782937⟩,
  ⟨3499519,3782862⟩,
  ⟨3499439,3782787⟩,
  ⟨3499358,3782712⟩,
  ⟨3499277,3782637⟩,
  ⟨3499197,3782563⟩,
  ⟨3499116,3782488⟩
]

theorem screenA104000Block06624_06656 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06624 screenA104000Boundary06656 screenA104000Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 6624 screenA104000Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows06144_06208 : List CellEndpoint := screenA104000Rows06144_06176++screenA104000Rows06176_06208
theorem screenA104000Block06144_06208 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06144 screenA104000Boundary06208 screenA104000Rows06144_06208 :=
  screenA104000Block06144_06176.append screenA104000Block06176_06208

def screenA104000Rows06208_06272 : List CellEndpoint := screenA104000Rows06208_06240++screenA104000Rows06240_06272
theorem screenA104000Block06208_06272 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06208 screenA104000Boundary06272 screenA104000Rows06208_06272 :=
  screenA104000Block06208_06240.append screenA104000Block06240_06272

def screenA104000Rows06144_06272 : List CellEndpoint := screenA104000Rows06144_06208++screenA104000Rows06208_06272
theorem screenA104000Block06144_06272 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06144 screenA104000Boundary06272 screenA104000Rows06144_06272 :=
  screenA104000Block06144_06208.append screenA104000Block06208_06272

def screenA104000Rows06272_06336 : List CellEndpoint := screenA104000Rows06272_06304++screenA104000Rows06304_06336
theorem screenA104000Block06272_06336 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06272 screenA104000Boundary06336 screenA104000Rows06272_06336 :=
  screenA104000Block06272_06304.append screenA104000Block06304_06336

def screenA104000Rows06336_06400 : List CellEndpoint := screenA104000Rows06336_06368++screenA104000Rows06368_06400
theorem screenA104000Block06336_06400 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06336 screenA104000Boundary06400 screenA104000Rows06336_06400 :=
  screenA104000Block06336_06368.append screenA104000Block06368_06400

def screenA104000Rows06272_06400 : List CellEndpoint := screenA104000Rows06272_06336++screenA104000Rows06336_06400
theorem screenA104000Block06272_06400 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06272 screenA104000Boundary06400 screenA104000Rows06272_06400 :=
  screenA104000Block06272_06336.append screenA104000Block06336_06400

def screenA104000Rows06144_06400 : List CellEndpoint := screenA104000Rows06144_06272++screenA104000Rows06272_06400
theorem screenA104000Block06144_06400 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06144 screenA104000Boundary06400 screenA104000Rows06144_06400 :=
  screenA104000Block06144_06272.append screenA104000Block06272_06400

def screenA104000Rows06400_06464 : List CellEndpoint := screenA104000Rows06400_06432++screenA104000Rows06432_06464
theorem screenA104000Block06400_06464 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06400 screenA104000Boundary06464 screenA104000Rows06400_06464 :=
  screenA104000Block06400_06432.append screenA104000Block06432_06464

def screenA104000Rows06464_06528 : List CellEndpoint := screenA104000Rows06464_06496++screenA104000Rows06496_06528
theorem screenA104000Block06464_06528 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06464 screenA104000Boundary06528 screenA104000Rows06464_06528 :=
  screenA104000Block06464_06496.append screenA104000Block06496_06528

def screenA104000Rows06400_06528 : List CellEndpoint := screenA104000Rows06400_06464++screenA104000Rows06464_06528
theorem screenA104000Block06400_06528 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06400 screenA104000Boundary06528 screenA104000Rows06400_06528 :=
  screenA104000Block06400_06464.append screenA104000Block06464_06528

def screenA104000Rows06528_06592 : List CellEndpoint := screenA104000Rows06528_06560++screenA104000Rows06560_06592
theorem screenA104000Block06528_06592 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06528 screenA104000Boundary06592 screenA104000Rows06528_06592 :=
  screenA104000Block06528_06560.append screenA104000Block06560_06592

def screenA104000Rows06592_06656 : List CellEndpoint := screenA104000Rows06592_06624++screenA104000Rows06624_06656
theorem screenA104000Block06592_06656 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06592 screenA104000Boundary06656 screenA104000Rows06592_06656 :=
  screenA104000Block06592_06624.append screenA104000Block06624_06656

def screenA104000Rows06528_06656 : List CellEndpoint := screenA104000Rows06528_06592++screenA104000Rows06592_06656
theorem screenA104000Block06528_06656 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06528 screenA104000Boundary06656 screenA104000Rows06528_06656 :=
  screenA104000Block06528_06592.append screenA104000Block06592_06656

def screenA104000Rows06400_06656 : List CellEndpoint := screenA104000Rows06400_06528++screenA104000Rows06528_06656
theorem screenA104000Block06400_06656 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06400 screenA104000Boundary06656 screenA104000Rows06400_06656 :=
  screenA104000Block06400_06528.append screenA104000Block06528_06656

def screenA104000Rows06144_06656 : List CellEndpoint := screenA104000Rows06144_06400++screenA104000Rows06400_06656
theorem screenA104000Block06144_06656 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06144 screenA104000Boundary06656 screenA104000Rows06144_06656 :=
  screenA104000Block06144_06400.append screenA104000Block06400_06656

end V8.RealModel.ScreenGrid
