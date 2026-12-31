import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows05120_05152 : List CellEndpoint := [
  ⟨3662339,3934838⟩,
  ⟨3662239,3934744⟩,
  ⟨3662139,3934650⟩,
  ⟨3662039,3934556⟩,
  ⟨3661939,3934463⟩,
  ⟨3661838,3934369⟩,
  ⟨3661738,3934275⟩,
  ⟨3661638,3934181⟩,
  ⟨3661539,3934088⟩,
  ⟨3661439,3933994⟩,
  ⟨3661339,3933900⟩,
  ⟨3661239,3933807⟩,
  ⟨3661139,3933713⟩,
  ⟨3661039,3933620⟩,
  ⟨3660939,3933526⟩,
  ⟨3660839,3933432⟩,
  ⟨3660739,3933339⟩,
  ⟨3660639,3933245⟩,
  ⟨3660540,3933152⟩,
  ⟨3660440,3933058⟩,
  ⟨3660340,3932965⟩,
  ⟨3660240,3932871⟩,
  ⟨3660141,3932778⟩,
  ⟨3660041,3932684⟩,
  ⟨3659941,3932591⟩,
  ⟨3659841,3932497⟩,
  ⟨3659742,3932404⟩,
  ⟨3659642,3932311⟩,
  ⟨3659542,3932217⟩,
  ⟨3659443,3932124⟩,
  ⟨3659343,3932031⟩,
  ⟨3659244,3931937⟩
]

theorem screenA114500Block05120_05152 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05120 screenA114500Boundary05152 screenA114500Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5120 screenA114500Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05152_05184 : List CellEndpoint := [
  ⟨3659144,3931844⟩,
  ⟨3659044,3931751⟩,
  ⟨3658945,3931657⟩,
  ⟨3658845,3931564⟩,
  ⟨3658746,3931471⟩,
  ⟨3658646,3931378⟩,
  ⟨3658547,3931284⟩,
  ⟨3658447,3931191⟩,
  ⟨3658348,3931098⟩,
  ⟨3658249,3931005⟩,
  ⟨3658149,3930912⟩,
  ⟨3658050,3930819⟩,
  ⟨3657950,3930725⟩,
  ⟨3657851,3930632⟩,
  ⟨3657752,3930539⟩,
  ⟨3657652,3930446⟩,
  ⟨3657553,3930353⟩,
  ⟨3657454,3930260⟩,
  ⟨3657355,3930167⟩,
  ⟨3657255,3930074⟩,
  ⟨3657156,3929981⟩,
  ⟨3657057,3929888⟩,
  ⟨3656958,3929795⟩,
  ⟨3656858,3929702⟩,
  ⟨3656759,3929609⟩,
  ⟨3656660,3929516⟩,
  ⟨3656561,3929423⟩,
  ⟨3656462,3929331⟩,
  ⟨3656363,3929238⟩,
  ⟨3656264,3929145⟩,
  ⟨3656165,3929052⟩,
  ⟨3656066,3928959⟩
]

theorem screenA114500Block05152_05184 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05152 screenA114500Boundary05184 screenA114500Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5152 screenA114500Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05184_05216 : List CellEndpoint := [
  ⟨3655967,3928866⟩,
  ⟨3655868,3928774⟩,
  ⟨3655769,3928681⟩,
  ⟨3655670,3928588⟩,
  ⟨3655571,3928495⟩,
  ⟨3655472,3928403⟩,
  ⟨3655373,3928310⟩,
  ⟨3655274,3928217⟩,
  ⟨3655175,3928125⟩,
  ⟨3655076,3928032⟩,
  ⟨3654977,3927939⟩,
  ⟨3654878,3927847⟩,
  ⟨3654779,3927754⟩,
  ⟨3654681,3927662⟩,
  ⟨3654582,3927569⟩,
  ⟨3654483,3927476⟩,
  ⟨3654384,3927384⟩,
  ⟨3654285,3927291⟩,
  ⟨3654187,3927199⟩,
  ⟨3654088,3927106⟩,
  ⟨3653989,3927014⟩,
  ⟨3653891,3926921⟩,
  ⟨3653792,3926829⟩,
  ⟨3653693,3926736⟩,
  ⟨3653595,3926644⟩,
  ⟨3653496,3926552⟩,
  ⟨3653397,3926459⟩,
  ⟨3653299,3926367⟩,
  ⟨3653200,3926275⟩,
  ⟨3653102,3926182⟩,
  ⟨3653003,3926090⟩,
  ⟨3652905,3925998⟩
]

theorem screenA114500Block05184_05216 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05184 screenA114500Boundary05216 screenA114500Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5184 screenA114500Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05216_05248 : List CellEndpoint := [
  ⟨3652806,3925905⟩,
  ⟨3652708,3925813⟩,
  ⟨3652609,3925721⟩,
  ⟨3652511,3925629⟩,
  ⟨3652412,3925536⟩,
  ⟨3652314,3925444⟩,
  ⟨3652215,3925352⟩,
  ⟨3652117,3925260⟩,
  ⟨3652019,3925168⟩,
  ⟨3651920,3925075⟩,
  ⟨3651822,3924983⟩,
  ⟨3651724,3924891⟩,
  ⟨3651625,3924799⟩,
  ⟨3651527,3924707⟩,
  ⟨3651429,3924615⟩,
  ⟨3651330,3924523⟩,
  ⟨3651232,3924431⟩,
  ⟨3651134,3924339⟩,
  ⟨3651036,3924247⟩,
  ⟨3650938,3924155⟩,
  ⟨3650839,3924063⟩,
  ⟨3650741,3923971⟩,
  ⟨3650643,3923879⟩,
  ⟨3650545,3923787⟩,
  ⟨3650447,3923695⟩,
  ⟨3650349,3923603⟩,
  ⟨3650251,3923511⟩,
  ⟨3650152,3923419⟩,
  ⟨3650054,3923328⟩,
  ⟨3649956,3923236⟩,
  ⟨3649858,3923144⟩,
  ⟨3649760,3923052⟩
]

theorem screenA114500Block05216_05248 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05216 screenA114500Boundary05248 screenA114500Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5216 screenA114500Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05248_05280 : List CellEndpoint := [
  ⟨3649662,3922960⟩,
  ⟨3649564,3922869⟩,
  ⟨3649466,3922777⟩,
  ⟨3649368,3922685⟩,
  ⟨3649271,3922593⟩,
  ⟨3649173,3922502⟩,
  ⟨3649075,3922410⟩,
  ⟨3648977,3922318⟩,
  ⟨3648879,3922227⟩,
  ⟨3648781,3922135⟩,
  ⟨3648683,3922043⟩,
  ⟨3648586,3921952⟩,
  ⟨3648488,3921860⟩,
  ⟨3648390,3921768⟩,
  ⟨3648292,3921677⟩,
  ⟨3648194,3921585⟩,
  ⟨3648097,3921494⟩,
  ⟨3647999,3921402⟩,
  ⟨3647901,3921311⟩,
  ⟨3647804,3921219⟩,
  ⟨3647706,3921128⟩,
  ⟨3647608,3921036⟩,
  ⟨3647511,3920945⟩,
  ⟨3647413,3920853⟩,
  ⟨3647315,3920762⟩,
  ⟨3647218,3920671⟩,
  ⟨3647120,3920579⟩,
  ⟨3647023,3920488⟩,
  ⟨3646925,3920396⟩,
  ⟨3646828,3920305⟩,
  ⟨3646730,3920214⟩,
  ⟨3646633,3920123⟩
]

theorem screenA114500Block05248_05280 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05248 screenA114500Boundary05280 screenA114500Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5248 screenA114500Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05280_05312 : List CellEndpoint := [
  ⟨3646535,3920031⟩,
  ⟨3646438,3919940⟩,
  ⟨3646340,3919849⟩,
  ⟨3646243,3919757⟩,
  ⟨3646145,3919666⟩,
  ⟨3646048,3919575⟩,
  ⟨3645951,3919484⟩,
  ⟨3645853,3919393⟩,
  ⟨3645756,3919301⟩,
  ⟨3645659,3919210⟩,
  ⟨3645561,3919119⟩,
  ⟨3645464,3919028⟩,
  ⟨3645367,3918937⟩,
  ⟨3645270,3918846⟩,
  ⟨3645172,3918755⟩,
  ⟨3645075,3918664⟩,
  ⟨3644978,3918573⟩,
  ⟨3644881,3918482⟩,
  ⟨3644783,3918391⟩,
  ⟨3644686,3918300⟩,
  ⟨3644589,3918209⟩,
  ⟨3644492,3918118⟩,
  ⟨3644395,3918027⟩,
  ⟨3644298,3917936⟩,
  ⟨3644201,3917845⟩,
  ⟨3644104,3917754⟩,
  ⟨3644007,3917663⟩,
  ⟨3643910,3917572⟩,
  ⟨3643813,3917481⟩,
  ⟨3643716,3917390⟩,
  ⟨3643619,3917300⟩,
  ⟨3643522,3917209⟩
]

theorem screenA114500Block05280_05312 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05280 screenA114500Boundary05312 screenA114500Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5280 screenA114500Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05312_05344 : List CellEndpoint := [
  ⟨3643425,3917118⟩,
  ⟨3643328,3917027⟩,
  ⟨3643231,3916936⟩,
  ⟨3643134,3916846⟩,
  ⟨3643037,3916755⟩,
  ⟨3642940,3916664⟩,
  ⟨3642843,3916573⟩,
  ⟨3642746,3916483⟩,
  ⟨3642649,3916392⟩,
  ⟨3642553,3916301⟩,
  ⟨3642456,3916211⟩,
  ⟨3642359,3916120⟩,
  ⟨3642262,3916029⟩,
  ⟨3642166,3915939⟩,
  ⟨3642069,3915848⟩,
  ⟨3641972,3915758⟩,
  ⟨3641875,3915667⟩,
  ⟨3641779,3915577⟩,
  ⟨3641682,3915486⟩,
  ⟨3641585,3915395⟩,
  ⟨3641489,3915305⟩,
  ⟨3641392,3915214⟩,
  ⟨3641295,3915124⟩,
  ⟨3641199,3915034⟩,
  ⟨3641102,3914943⟩,
  ⟨3641006,3914853⟩,
  ⟨3640909,3914762⟩,
  ⟨3640813,3914672⟩,
  ⟨3640716,3914581⟩,
  ⟨3640620,3914491⟩,
  ⟨3640523,3914401⟩,
  ⟨3640427,3914310⟩
]

theorem screenA114500Block05312_05344 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05312 screenA114500Boundary05344 screenA114500Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5312 screenA114500Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05344_05376 : List CellEndpoint := [
  ⟨3640330,3914220⟩,
  ⟨3640234,3914130⟩,
  ⟨3640137,3914040⟩,
  ⟨3640041,3913949⟩,
  ⟨3639944,3913859⟩,
  ⟨3639848,3913769⟩,
  ⟨3639752,3913679⟩,
  ⟨3639655,3913588⟩,
  ⟨3639559,3913498⟩,
  ⟨3639463,3913408⟩,
  ⟨3639366,3913318⟩,
  ⟨3639270,3913228⟩,
  ⟨3639174,3913137⟩,
  ⟨3639078,3913047⟩,
  ⟨3638981,3912957⟩,
  ⟨3638885,3912867⟩,
  ⟨3638789,3912777⟩,
  ⟨3638693,3912687⟩,
  ⟨3638596,3912597⟩,
  ⟨3638500,3912507⟩,
  ⟨3638404,3912417⟩,
  ⟨3638308,3912327⟩,
  ⟨3638212,3912237⟩,
  ⟨3638116,3912147⟩,
  ⟨3638020,3912057⟩,
  ⟨3637924,3911967⟩,
  ⟨3637828,3911877⟩,
  ⟨3637732,3911787⟩,
  ⟨3637636,3911697⟩,
  ⟨3637540,3911607⟩,
  ⟨3637444,3911517⟩,
  ⟨3637348,3911428⟩
]

theorem screenA114500Block05344_05376 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05344 screenA114500Boundary05376 screenA114500Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5344 screenA114500Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05376_05408 : List CellEndpoint := [
  ⟨3637252,3911338⟩,
  ⟨3637156,3911248⟩,
  ⟨3637060,3911158⟩,
  ⟨3636964,3911068⟩,
  ⟨3636868,3910979⟩,
  ⟨3636772,3910889⟩,
  ⟨3636676,3910799⟩,
  ⟨3636580,3910709⟩,
  ⟨3636484,3910620⟩,
  ⟨3636389,3910530⟩,
  ⟨3636293,3910440⟩,
  ⟨3636197,3910350⟩,
  ⟨3636101,3910261⟩,
  ⟨3636006,3910171⟩,
  ⟨3635910,3910081⟩,
  ⟨3635814,3909992⟩,
  ⟨3635718,3909902⟩,
  ⟨3635623,3909813⟩,
  ⟨3635527,3909723⟩,
  ⟨3635431,3909634⟩,
  ⟨3635336,3909544⟩,
  ⟨3635240,3909454⟩,
  ⟨3635144,3909365⟩,
  ⟨3635049,3909275⟩,
  ⟨3634953,3909186⟩,
  ⟨3634858,3909096⟩,
  ⟨3634762,3909007⟩,
  ⟨3634666,3908918⟩,
  ⟨3634571,3908828⟩,
  ⟨3634475,3908739⟩,
  ⟨3634380,3908649⟩,
  ⟨3634284,3908560⟩
]

theorem screenA114500Block05376_05408 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05376 screenA114500Boundary05408 screenA114500Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5376 screenA114500Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05408_05440 : List CellEndpoint := [
  ⟨3634189,3908471⟩,
  ⟨3634094,3908381⟩,
  ⟨3633998,3908292⟩,
  ⟨3633903,3908203⟩,
  ⟨3633807,3908113⟩,
  ⟨3633712,3908024⟩,
  ⟨3633617,3907935⟩,
  ⟨3633521,3907845⟩,
  ⟨3633426,3907756⟩,
  ⟨3633330,3907667⟩,
  ⟨3633235,3907578⟩,
  ⟨3633140,3907488⟩,
  ⟨3633045,3907399⟩,
  ⟨3632949,3907310⟩,
  ⟨3632854,3907221⟩,
  ⟨3632759,3907132⟩,
  ⟨3632664,3907043⟩,
  ⟨3632568,3906954⟩,
  ⟨3632473,3906864⟩,
  ⟨3632378,3906775⟩,
  ⟨3632283,3906686⟩,
  ⟨3632188,3906597⟩,
  ⟨3632093,3906508⟩,
  ⟨3631997,3906419⟩,
  ⟨3631902,3906330⟩,
  ⟨3631807,3906241⟩,
  ⟨3631712,3906152⟩,
  ⟨3631617,3906063⟩,
  ⟨3631522,3905974⟩,
  ⟨3631427,3905885⟩,
  ⟨3631332,3905796⟩,
  ⟨3631237,3905707⟩
]

theorem screenA114500Block05408_05440 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05408 screenA114500Boundary05440 screenA114500Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5408 screenA114500Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05440_05472 : List CellEndpoint := [
  ⟨3631142,3905618⟩,
  ⟨3631047,3905530⟩,
  ⟨3630952,3905441⟩,
  ⟨3630857,3905352⟩,
  ⟨3630762,3905263⟩,
  ⟨3630667,3905174⟩,
  ⟨3630572,3905085⟩,
  ⟨3630478,3904997⟩,
  ⟨3630383,3904908⟩,
  ⟨3630288,3904819⟩,
  ⟨3630193,3904730⟩,
  ⟨3630098,3904641⟩,
  ⟨3630003,3904553⟩,
  ⟨3629909,3904464⟩,
  ⟨3629814,3904375⟩,
  ⟨3629719,3904287⟩,
  ⟨3629624,3904198⟩,
  ⟨3629530,3904109⟩,
  ⟨3629435,3904021⟩,
  ⟨3629340,3903932⟩,
  ⟨3629246,3903843⟩,
  ⟨3629151,3903755⟩,
  ⟨3629056,3903666⟩,
  ⟨3628962,3903578⟩,
  ⟨3628867,3903489⟩,
  ⟨3628772,3903401⟩,
  ⟨3628678,3903312⟩,
  ⟨3628583,3903224⟩,
  ⟨3628489,3903135⟩,
  ⟨3628394,3903047⟩,
  ⟨3628300,3902958⟩,
  ⟨3628205,3902870⟩
]

theorem screenA114500Block05440_05472 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05440 screenA114500Boundary05472 screenA114500Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5440 screenA114500Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05472_05504 : List CellEndpoint := [
  ⟨3628111,3902781⟩,
  ⟨3628016,3902693⟩,
  ⟨3627922,3902604⟩,
  ⟨3627827,3902516⟩,
  ⟨3627733,3902428⟩,
  ⟨3627638,3902339⟩,
  ⟨3627544,3902251⟩,
  ⟨3627449,3902162⟩,
  ⟨3627355,3902074⟩,
  ⟨3627261,3901986⟩,
  ⟨3627166,3901898⟩,
  ⟨3627072,3901809⟩,
  ⟨3626978,3901721⟩,
  ⟨3626883,3901633⟩,
  ⟨3626789,3901545⟩,
  ⟨3626695,3901456⟩,
  ⟨3626601,3901368⟩,
  ⟨3626506,3901280⟩,
  ⟨3626412,3901192⟩,
  ⟨3626318,3901104⟩,
  ⟨3626224,3901015⟩,
  ⟨3626129,3900927⟩,
  ⟨3626035,3900839⟩,
  ⟨3625941,3900751⟩,
  ⟨3625847,3900663⟩,
  ⟨3625753,3900575⟩,
  ⟨3625659,3900487⟩,
  ⟨3625565,3900399⟩,
  ⟨3625471,3900311⟩,
  ⟨3625377,3900223⟩,
  ⟨3625282,3900135⟩,
  ⟨3625188,3900047⟩
]

theorem screenA114500Block05472_05504 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05472 screenA114500Boundary05504 screenA114500Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5472 screenA114500Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05504_05536 : List CellEndpoint := [
  ⟨3625094,3899959⟩,
  ⟨3625000,3899871⟩,
  ⟨3624906,3899783⟩,
  ⟨3624812,3899695⟩,
  ⟨3624718,3899607⟩,
  ⟨3624624,3899519⟩,
  ⟨3624531,3899431⟩,
  ⟨3624437,3899343⟩,
  ⟨3624343,3899255⟩,
  ⟨3624249,3899167⟩,
  ⟨3624155,3899080⟩,
  ⟨3624061,3898992⟩,
  ⟨3623967,3898904⟩,
  ⟨3623873,3898816⟩,
  ⟨3623780,3898728⟩,
  ⟨3623686,3898641⟩,
  ⟨3623592,3898553⟩,
  ⟨3623498,3898465⟩,
  ⟨3623404,3898377⟩,
  ⟨3623311,3898290⟩,
  ⟨3623217,3898202⟩,
  ⟨3623123,3898114⟩,
  ⟨3623030,3898027⟩,
  ⟨3622936,3897939⟩,
  ⟨3622842,3897851⟩,
  ⟨3622749,3897764⟩,
  ⟨3622655,3897676⟩,
  ⟨3622561,3897588⟩,
  ⟨3622468,3897501⟩,
  ⟨3622374,3897413⟩,
  ⟨3622280,3897326⟩,
  ⟨3622187,3897238⟩
]

theorem screenA114500Block05504_05536 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05504 screenA114500Boundary05536 screenA114500Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5504 screenA114500Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05536_05568 : List CellEndpoint := [
  ⟨3622093,3897151⟩,
  ⟨3622000,3897063⟩,
  ⟨3621906,3896976⟩,
  ⟨3621813,3896888⟩,
  ⟨3621719,3896801⟩,
  ⟨3621626,3896713⟩,
  ⟨3621532,3896626⟩,
  ⟨3621439,3896538⟩,
  ⟨3621345,3896451⟩,
  ⟨3621252,3896363⟩,
  ⟨3621159,3896276⟩,
  ⟨3621065,3896189⟩,
  ⟨3620972,3896101⟩,
  ⟨3620878,3896014⟩,
  ⟨3620785,3895927⟩,
  ⟨3620692,3895839⟩,
  ⟨3620598,3895752⟩,
  ⟨3620505,3895665⟩,
  ⟨3620412,3895577⟩,
  ⟨3620319,3895490⟩,
  ⟨3620225,3895403⟩,
  ⟨3620132,3895316⟩,
  ⟨3620039,3895228⟩,
  ⟨3619946,3895141⟩,
  ⟨3619852,3895054⟩,
  ⟨3619759,3894967⟩,
  ⟨3619666,3894880⟩,
  ⟨3619573,3894793⟩,
  ⟨3619480,3894705⟩,
  ⟨3619387,3894618⟩,
  ⟨3619293,3894531⟩,
  ⟨3619200,3894444⟩
]

theorem screenA114500Block05536_05568 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05536 screenA114500Boundary05568 screenA114500Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5536 screenA114500Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05568_05600 : List CellEndpoint := [
  ⟨3619107,3894357⟩,
  ⟨3619014,3894270⟩,
  ⟨3618921,3894183⟩,
  ⟨3618828,3894096⟩,
  ⟨3618735,3894009⟩,
  ⟨3618642,3893922⟩,
  ⟨3618549,3893835⟩,
  ⟨3618456,3893748⟩,
  ⟨3618363,3893661⟩,
  ⟨3618270,3893574⟩,
  ⟨3618177,3893487⟩,
  ⟨3618084,3893400⟩,
  ⟨3617991,3893313⟩,
  ⟨3617898,3893226⟩,
  ⟨3617805,3893139⟩,
  ⟨3617713,3893052⟩,
  ⟨3617620,3892966⟩,
  ⟨3617527,3892879⟩,
  ⟨3617434,3892792⟩,
  ⟨3617341,3892705⟩,
  ⟨3617248,3892618⟩,
  ⟨3617156,3892531⟩,
  ⟨3617063,3892445⟩,
  ⟨3616970,3892358⟩,
  ⟨3616877,3892271⟩,
  ⟨3616785,3892184⟩,
  ⟨3616692,3892098⟩,
  ⟨3616599,3892011⟩,
  ⟨3616507,3891924⟩,
  ⟨3616414,3891838⟩,
  ⟨3616321,3891751⟩,
  ⟨3616229,3891664⟩
]

theorem screenA114500Block05568_05600 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05568 screenA114500Boundary05600 screenA114500Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5568 screenA114500Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05600_05632 : List CellEndpoint := [
  ⟨3616136,3891578⟩,
  ⟨3616043,3891491⟩,
  ⟨3615951,3891404⟩,
  ⟨3615858,3891318⟩,
  ⟨3615766,3891231⟩,
  ⟨3615673,3891145⟩,
  ⟨3615580,3891058⟩,
  ⟨3615488,3890971⟩,
  ⟨3615395,3890885⟩,
  ⟨3615303,3890798⟩,
  ⟨3615210,3890712⟩,
  ⟨3615118,3890625⟩,
  ⟨3615025,3890539⟩,
  ⟨3614933,3890452⟩,
  ⟨3614841,3890366⟩,
  ⟨3614748,3890280⟩,
  ⟨3614656,3890193⟩,
  ⟨3614563,3890107⟩,
  ⟨3614471,3890020⟩,
  ⟨3614379,3889934⟩,
  ⟨3614286,3889848⟩,
  ⟨3614194,3889761⟩,
  ⟨3614102,3889675⟩,
  ⟨3614009,3889589⟩,
  ⟨3613917,3889502⟩,
  ⟨3613825,3889416⟩,
  ⟨3613733,3889330⟩,
  ⟨3613640,3889243⟩,
  ⟨3613548,3889157⟩,
  ⟨3613456,3889071⟩,
  ⟨3613364,3888985⟩,
  ⟨3613271,3888898⟩
]

theorem screenA114500Block05600_05632 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05600 screenA114500Boundary05632 screenA114500Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5600 screenA114500Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05120_05184 : List CellEndpoint := screenA114500Rows05120_05152++screenA114500Rows05152_05184
theorem screenA114500Block05120_05184 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05120 screenA114500Boundary05184 screenA114500Rows05120_05184 :=
  screenA114500Block05120_05152.append screenA114500Block05152_05184

def screenA114500Rows05184_05248 : List CellEndpoint := screenA114500Rows05184_05216++screenA114500Rows05216_05248
theorem screenA114500Block05184_05248 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05184 screenA114500Boundary05248 screenA114500Rows05184_05248 :=
  screenA114500Block05184_05216.append screenA114500Block05216_05248

def screenA114500Rows05120_05248 : List CellEndpoint := screenA114500Rows05120_05184++screenA114500Rows05184_05248
theorem screenA114500Block05120_05248 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05120 screenA114500Boundary05248 screenA114500Rows05120_05248 :=
  screenA114500Block05120_05184.append screenA114500Block05184_05248

def screenA114500Rows05248_05312 : List CellEndpoint := screenA114500Rows05248_05280++screenA114500Rows05280_05312
theorem screenA114500Block05248_05312 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05248 screenA114500Boundary05312 screenA114500Rows05248_05312 :=
  screenA114500Block05248_05280.append screenA114500Block05280_05312

def screenA114500Rows05312_05376 : List CellEndpoint := screenA114500Rows05312_05344++screenA114500Rows05344_05376
theorem screenA114500Block05312_05376 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05312 screenA114500Boundary05376 screenA114500Rows05312_05376 :=
  screenA114500Block05312_05344.append screenA114500Block05344_05376

def screenA114500Rows05248_05376 : List CellEndpoint := screenA114500Rows05248_05312++screenA114500Rows05312_05376
theorem screenA114500Block05248_05376 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05248 screenA114500Boundary05376 screenA114500Rows05248_05376 :=
  screenA114500Block05248_05312.append screenA114500Block05312_05376

def screenA114500Rows05120_05376 : List CellEndpoint := screenA114500Rows05120_05248++screenA114500Rows05248_05376
theorem screenA114500Block05120_05376 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05120 screenA114500Boundary05376 screenA114500Rows05120_05376 :=
  screenA114500Block05120_05248.append screenA114500Block05248_05376

def screenA114500Rows05376_05440 : List CellEndpoint := screenA114500Rows05376_05408++screenA114500Rows05408_05440
theorem screenA114500Block05376_05440 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05376 screenA114500Boundary05440 screenA114500Rows05376_05440 :=
  screenA114500Block05376_05408.append screenA114500Block05408_05440

def screenA114500Rows05440_05504 : List CellEndpoint := screenA114500Rows05440_05472++screenA114500Rows05472_05504
theorem screenA114500Block05440_05504 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05440 screenA114500Boundary05504 screenA114500Rows05440_05504 :=
  screenA114500Block05440_05472.append screenA114500Block05472_05504

def screenA114500Rows05376_05504 : List CellEndpoint := screenA114500Rows05376_05440++screenA114500Rows05440_05504
theorem screenA114500Block05376_05504 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05376 screenA114500Boundary05504 screenA114500Rows05376_05504 :=
  screenA114500Block05376_05440.append screenA114500Block05440_05504

def screenA114500Rows05504_05568 : List CellEndpoint := screenA114500Rows05504_05536++screenA114500Rows05536_05568
theorem screenA114500Block05504_05568 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05504 screenA114500Boundary05568 screenA114500Rows05504_05568 :=
  screenA114500Block05504_05536.append screenA114500Block05536_05568

def screenA114500Rows05568_05632 : List CellEndpoint := screenA114500Rows05568_05600++screenA114500Rows05600_05632
theorem screenA114500Block05568_05632 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05568 screenA114500Boundary05632 screenA114500Rows05568_05632 :=
  screenA114500Block05568_05600.append screenA114500Block05600_05632

def screenA114500Rows05504_05632 : List CellEndpoint := screenA114500Rows05504_05568++screenA114500Rows05568_05632
theorem screenA114500Block05504_05632 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05504 screenA114500Boundary05632 screenA114500Rows05504_05632 :=
  screenA114500Block05504_05568.append screenA114500Block05568_05632

def screenA114500Rows05376_05632 : List CellEndpoint := screenA114500Rows05376_05504++screenA114500Rows05504_05632
theorem screenA114500Block05376_05632 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05376 screenA114500Boundary05632 screenA114500Rows05376_05632 :=
  screenA114500Block05376_05504.append screenA114500Block05504_05632

def screenA114500Rows05120_05632 : List CellEndpoint := screenA114500Rows05120_05376++screenA114500Rows05376_05632
theorem screenA114500Block05120_05632 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05120 screenA114500Boundary05632 screenA114500Rows05120_05632 :=
  screenA114500Block05120_05376.append screenA114500Block05376_05632

end V8.RealModel.ScreenGrid
