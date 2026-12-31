import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows09216_09248 : List CellEndpoint := [
  ⟨3326772,3623871⟩,
  ⟨3326710,3623815⟩,
  ⟨3326648,3623759⟩,
  ⟨3326587,3623703⟩,
  ⟨3326525,3623647⟩,
  ⟨3326463,3623591⟩,
  ⟨3326402,3623535⟩,
  ⟨3326340,3623479⟩,
  ⟨3326279,3623423⟩,
  ⟨3326217,3623367⟩,
  ⟨3326156,3623311⟩,
  ⟨3326094,3623255⟩,
  ⟨3326032,3623199⟩,
  ⟨3325971,3623142⟩,
  ⟨3325909,3623086⟩,
  ⟨3325848,3623030⟩,
  ⟨3325786,3622974⟩,
  ⟨3325725,3622918⟩,
  ⟨3325663,3622862⟩,
  ⟨3325601,3622806⟩,
  ⟨3325540,3622750⟩,
  ⟨3325478,3622694⟩,
  ⟨3325417,3622638⟩,
  ⟨3325355,3622582⟩,
  ⟨3325294,3622526⟩,
  ⟨3325232,3622471⟩,
  ⟨3325171,3622415⟩,
  ⟨3325109,3622359⟩,
  ⟨3325048,3622303⟩,
  ⟨3324986,3622247⟩,
  ⟨3324925,3622191⟩,
  ⟨3324863,3622135⟩
]

theorem screenA106600Block09216_09248 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09216 screenA106600Boundary09248 screenA106600Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9216 screenA106600Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09248_09280 : List CellEndpoint := [
  ⟨3324802,3622079⟩,
  ⟨3324740,3622023⟩,
  ⟨3324679,3621967⟩,
  ⟨3324618,3621911⟩,
  ⟨3324556,3621855⟩,
  ⟨3324495,3621799⟩,
  ⟨3324433,3621743⟩,
  ⟨3324372,3621687⟩,
  ⟨3324310,3621632⟩,
  ⟨3324249,3621576⟩,
  ⟨3324188,3621520⟩,
  ⟨3324126,3621464⟩,
  ⟨3324065,3621408⟩,
  ⟨3324003,3621352⟩,
  ⟨3323942,3621296⟩,
  ⟨3323881,3621241⟩,
  ⟨3323819,3621185⟩,
  ⟨3323758,3621129⟩,
  ⟨3323696,3621073⟩,
  ⟨3323635,3621017⟩,
  ⟨3323574,3620961⟩,
  ⟨3323512,3620906⟩,
  ⟨3323451,3620850⟩,
  ⟨3323390,3620794⟩,
  ⟨3323328,3620738⟩,
  ⟨3323267,3620682⟩,
  ⟨3323206,3620626⟩,
  ⟨3323144,3620571⟩,
  ⟨3323083,3620515⟩,
  ⟨3323022,3620459⟩,
  ⟨3322960,3620403⟩,
  ⟨3322899,3620348⟩
]

theorem screenA106600Block09248_09280 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09248 screenA106600Boundary09280 screenA106600Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9248 screenA106600Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09280_09312 : List CellEndpoint := [
  ⟨3322838,3620292⟩,
  ⟨3322776,3620236⟩,
  ⟨3322715,3620180⟩,
  ⟨3322654,3620125⟩,
  ⟨3322592,3620069⟩,
  ⟨3322531,3620013⟩,
  ⟨3322470,3619957⟩,
  ⟨3322409,3619902⟩,
  ⟨3322347,3619846⟩,
  ⟨3322286,3619790⟩,
  ⟨3322225,3619734⟩,
  ⟨3322164,3619679⟩,
  ⟨3322102,3619623⟩,
  ⟨3322041,3619567⟩,
  ⟨3321980,3619512⟩,
  ⟨3321919,3619456⟩,
  ⟨3321857,3619400⟩,
  ⟨3321796,3619345⟩,
  ⟨3321735,3619289⟩,
  ⟨3321674,3619233⟩,
  ⟨3321613,3619178⟩,
  ⟨3321551,3619122⟩,
  ⟨3321490,3619066⟩,
  ⟨3321429,3619011⟩,
  ⟨3321368,3618955⟩,
  ⟨3321307,3618899⟩,
  ⟨3321245,3618844⟩,
  ⟨3321184,3618788⟩,
  ⟨3321123,3618733⟩,
  ⟨3321062,3618677⟩,
  ⟨3321001,3618621⟩,
  ⟨3320940,3618566⟩
]

theorem screenA106600Block09280_09312 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09280 screenA106600Boundary09312 screenA106600Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9280 screenA106600Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09312_09344 : List CellEndpoint := [
  ⟨3320878,3618510⟩,
  ⟨3320817,3618455⟩,
  ⟨3320756,3618399⟩,
  ⟨3320695,3618343⟩,
  ⟨3320634,3618288⟩,
  ⟨3320573,3618232⟩,
  ⟨3320512,3618177⟩,
  ⟨3320451,3618121⟩,
  ⟨3320390,3618066⟩,
  ⟨3320328,3618010⟩,
  ⟨3320267,3617954⟩,
  ⟨3320206,3617899⟩,
  ⟨3320145,3617843⟩,
  ⟨3320084,3617788⟩,
  ⟨3320023,3617732⟩,
  ⟨3319962,3617677⟩,
  ⟨3319901,3617621⟩,
  ⟨3319840,3617566⟩,
  ⟨3319779,3617510⟩,
  ⟨3319718,3617455⟩,
  ⟨3319657,3617399⟩,
  ⟨3319596,3617344⟩,
  ⟨3319535,3617288⟩,
  ⟨3319474,3617233⟩,
  ⟨3319413,3617177⟩,
  ⟨3319352,3617122⟩,
  ⟨3319291,3617066⟩,
  ⟨3319230,3617011⟩,
  ⟨3319169,3616956⟩,
  ⟨3319108,3616900⟩,
  ⟨3319047,3616845⟩,
  ⟨3318986,3616789⟩
]

theorem screenA106600Block09312_09344 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09312 screenA106600Boundary09344 screenA106600Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9312 screenA106600Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09344_09376 : List CellEndpoint := [
  ⟨3318925,3616734⟩,
  ⟨3318864,3616678⟩,
  ⟨3318803,3616623⟩,
  ⟨3318742,3616568⟩,
  ⟨3318681,3616512⟩,
  ⟨3318620,3616457⟩,
  ⟨3318559,3616401⟩,
  ⟨3318498,3616346⟩,
  ⟨3318437,3616291⟩,
  ⟨3318376,3616235⟩,
  ⟨3318315,3616180⟩,
  ⟨3318254,3616124⟩,
  ⟨3318193,3616069⟩,
  ⟨3318133,3616014⟩,
  ⟨3318072,3615958⟩,
  ⟨3318011,3615903⟩,
  ⟨3317950,3615848⟩,
  ⟨3317889,3615792⟩,
  ⟨3317828,3615737⟩,
  ⟨3317767,3615682⟩,
  ⟨3317706,3615626⟩,
  ⟨3317645,3615571⟩,
  ⟨3317585,3615516⟩,
  ⟨3317524,3615460⟩,
  ⟨3317463,3615405⟩,
  ⟨3317402,3615350⟩,
  ⟨3317341,3615294⟩,
  ⟨3317280,3615239⟩,
  ⟨3317220,3615184⟩,
  ⟨3317159,3615129⟩,
  ⟨3317098,3615073⟩,
  ⟨3317037,3615018⟩
]

theorem screenA106600Block09344_09376 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09344 screenA106600Boundary09376 screenA106600Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9344 screenA106600Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09376_09408 : List CellEndpoint := [
  ⟨3316976,3614963⟩,
  ⟨3316915,3614907⟩,
  ⟨3316855,3614852⟩,
  ⟨3316794,3614797⟩,
  ⟨3316733,3614742⟩,
  ⟨3316672,3614687⟩,
  ⟨3316611,3614631⟩,
  ⟨3316551,3614576⟩,
  ⟨3316490,3614521⟩,
  ⟨3316429,3614466⟩,
  ⟨3316368,3614410⟩,
  ⟨3316308,3614355⟩,
  ⟨3316247,3614300⟩,
  ⟨3316186,3614245⟩,
  ⟨3316125,3614190⟩,
  ⟨3316065,3614134⟩,
  ⟨3316004,3614079⟩,
  ⟨3315943,3614024⟩,
  ⟨3315882,3613969⟩,
  ⟨3315822,3613914⟩,
  ⟨3315761,3613859⟩,
  ⟨3315700,3613803⟩,
  ⟨3315640,3613748⟩,
  ⟨3315579,3613693⟩,
  ⟨3315518,3613638⟩,
  ⟨3315458,3613583⟩,
  ⟨3315397,3613528⟩,
  ⟨3315336,3613473⟩,
  ⟨3315276,3613417⟩,
  ⟨3315215,3613362⟩,
  ⟨3315154,3613307⟩,
  ⟨3315094,3613252⟩
]

theorem screenA106600Block09376_09408 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09376 screenA106600Boundary09408 screenA106600Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9376 screenA106600Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09408_09440 : List CellEndpoint := [
  ⟨3315033,3613197⟩,
  ⟨3314972,3613142⟩,
  ⟨3314912,3613087⟩,
  ⟨3314851,3613032⟩,
  ⟨3314790,3612977⟩,
  ⟨3314730,3612922⟩,
  ⟨3314669,3612866⟩,
  ⟨3314608,3612811⟩,
  ⟨3314548,3612756⟩,
  ⟨3314487,3612701⟩,
  ⟨3314427,3612646⟩,
  ⟨3314366,3612591⟩,
  ⟨3314305,3612536⟩,
  ⟨3314245,3612481⟩,
  ⟨3314184,3612426⟩,
  ⟨3314124,3612371⟩,
  ⟨3314063,3612316⟩,
  ⟨3314003,3612261⟩,
  ⟨3313942,3612206⟩,
  ⟨3313881,3612151⟩,
  ⟨3313821,3612096⟩,
  ⟨3313760,3612041⟩,
  ⟨3313700,3611986⟩,
  ⟨3313639,3611931⟩,
  ⟨3313579,3611876⟩,
  ⟨3313518,3611821⟩,
  ⟨3313458,3611766⟩,
  ⟨3313397,3611711⟩,
  ⟨3313337,3611656⟩,
  ⟨3313276,3611601⟩,
  ⟨3313216,3611546⟩,
  ⟨3313155,3611491⟩
]

theorem screenA106600Block09408_09440 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09408 screenA106600Boundary09440 screenA106600Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9408 screenA106600Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09440_09472 : List CellEndpoint := [
  ⟨3313095,3611436⟩,
  ⟨3313034,3611382⟩,
  ⟨3312974,3611327⟩,
  ⟨3312913,3611272⟩,
  ⟨3312853,3611217⟩,
  ⟨3312792,3611162⟩,
  ⟨3312732,3611107⟩,
  ⟨3312671,3611052⟩,
  ⟨3312611,3610997⟩,
  ⟨3312550,3610942⟩,
  ⟨3312490,3610887⟩,
  ⟨3312430,3610832⟩,
  ⟨3312369,3610778⟩,
  ⟨3312309,3610723⟩,
  ⟨3312248,3610668⟩,
  ⟨3312188,3610613⟩,
  ⟨3312128,3610558⟩,
  ⟨3312067,3610503⟩,
  ⟨3312007,3610448⟩,
  ⟨3311946,3610394⟩,
  ⟨3311886,3610339⟩,
  ⟨3311826,3610284⟩,
  ⟨3311765,3610229⟩,
  ⟨3311705,3610174⟩,
  ⟨3311644,3610119⟩,
  ⟨3311584,3610065⟩,
  ⟨3311524,3610010⟩,
  ⟨3311463,3609955⟩,
  ⟨3311403,3609900⟩,
  ⟨3311343,3609845⟩,
  ⟨3311282,3609791⟩,
  ⟨3311222,3609736⟩
]

theorem screenA106600Block09440_09472 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09440 screenA106600Boundary09472 screenA106600Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9440 screenA106600Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09472_09504 : List CellEndpoint := [
  ⟨3311162,3609681⟩,
  ⟨3311101,3609626⟩,
  ⟨3311041,3609572⟩,
  ⟨3310981,3609517⟩,
  ⟨3310920,3609462⟩,
  ⟨3310860,3609407⟩,
  ⟨3310800,3609353⟩,
  ⟨3310739,3609298⟩,
  ⟨3310679,3609243⟩,
  ⟨3310619,3609188⟩,
  ⟨3310559,3609134⟩,
  ⟨3310498,3609079⟩,
  ⟨3310438,3609024⟩,
  ⟨3310378,3608970⟩,
  ⟨3310318,3608915⟩,
  ⟨3310257,3608860⟩,
  ⟨3310197,3608805⟩,
  ⟨3310137,3608751⟩,
  ⟨3310077,3608696⟩,
  ⟨3310016,3608641⟩,
  ⟨3309956,3608587⟩,
  ⟨3309896,3608532⟩,
  ⟨3309836,3608477⟩,
  ⟨3309775,3608423⟩,
  ⟨3309715,3608368⟩,
  ⟨3309655,3608313⟩,
  ⟨3309595,3608259⟩,
  ⟨3309535,3608204⟩,
  ⟨3309474,3608149⟩,
  ⟨3309414,3608095⟩,
  ⟨3309354,3608040⟩,
  ⟨3309294,3607986⟩
]

theorem screenA106600Block09472_09504 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09472 screenA106600Boundary09504 screenA106600Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9472 screenA106600Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09504_09536 : List CellEndpoint := [
  ⟨3309234,3607931⟩,
  ⟨3309173,3607876⟩,
  ⟨3309113,3607822⟩,
  ⟨3309053,3607767⟩,
  ⟨3308993,3607713⟩,
  ⟨3308933,3607658⟩,
  ⟨3308873,3607603⟩,
  ⟨3308813,3607549⟩,
  ⟨3308752,3607494⟩,
  ⟨3308692,3607440⟩,
  ⟨3308632,3607385⟩,
  ⟨3308572,3607331⟩,
  ⟨3308512,3607276⟩,
  ⟨3308452,3607221⟩,
  ⟨3308392,3607167⟩,
  ⟨3308332,3607112⟩,
  ⟨3308271,3607058⟩,
  ⟨3308211,3607003⟩,
  ⟨3308151,3606949⟩,
  ⟨3308091,3606894⟩,
  ⟨3308031,3606840⟩,
  ⟨3307971,3606785⟩,
  ⟨3307911,3606731⟩,
  ⟨3307851,3606676⟩,
  ⟨3307791,3606622⟩,
  ⟨3307731,3606567⟩,
  ⟨3307671,3606513⟩,
  ⟨3307611,3606458⟩,
  ⟨3307551,3606404⟩,
  ⟨3307491,3606349⟩,
  ⟨3307431,3606295⟩,
  ⟨3307371,3606240⟩
]

theorem screenA106600Block09504_09536 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09504 screenA106600Boundary09536 screenA106600Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9504 screenA106600Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09536_09568 : List CellEndpoint := [
  ⟨3307311,3606186⟩,
  ⟨3307251,3606131⟩,
  ⟨3307191,3606077⟩,
  ⟨3307131,3606023⟩,
  ⟨3307071,3605968⟩,
  ⟨3307011,3605914⟩,
  ⟨3306951,3605859⟩,
  ⟨3306891,3605805⟩,
  ⟨3306831,3605750⟩,
  ⟨3306771,3605696⟩,
  ⟨3306711,3605642⟩,
  ⟨3306651,3605587⟩,
  ⟨3306591,3605533⟩,
  ⟨3306531,3605478⟩,
  ⟨3306471,3605424⟩,
  ⟨3306411,3605370⟩,
  ⟨3306351,3605315⟩,
  ⟨3306291,3605261⟩,
  ⟨3306231,3605207⟩,
  ⟨3306171,3605152⟩,
  ⟨3306112,3605098⟩,
  ⟨3306052,3605044⟩,
  ⟨3305992,3604989⟩,
  ⟨3305932,3604935⟩,
  ⟨3305872,3604881⟩,
  ⟨3305812,3604826⟩,
  ⟨3305752,3604772⟩,
  ⟨3305692,3604718⟩,
  ⟨3305632,3604663⟩,
  ⟨3305573,3604609⟩,
  ⟨3305513,3604555⟩,
  ⟨3305453,3604500⟩
]

theorem screenA106600Block09536_09568 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09536 screenA106600Boundary09568 screenA106600Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9536 screenA106600Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09568_09600 : List CellEndpoint := [
  ⟨3305393,3604446⟩,
  ⟨3305333,3604392⟩,
  ⟨3305273,3604337⟩,
  ⟨3305213,3604283⟩,
  ⟨3305154,3604229⟩,
  ⟨3305094,3604175⟩,
  ⟨3305034,3604120⟩,
  ⟨3304974,3604066⟩,
  ⟨3304914,3604012⟩,
  ⟨3304854,3603958⟩,
  ⟨3304795,3603903⟩,
  ⟨3304735,3603849⟩,
  ⟨3304675,3603795⟩,
  ⟨3304615,3603741⟩,
  ⟨3304555,3603686⟩,
  ⟨3304496,3603632⟩,
  ⟨3304436,3603578⟩,
  ⟨3304376,3603524⟩,
  ⟨3304316,3603470⟩,
  ⟨3304257,3603415⟩,
  ⟨3304197,3603361⟩,
  ⟨3304137,3603307⟩,
  ⟨3304077,3603253⟩,
  ⟨3304018,3603199⟩,
  ⟨3303958,3603144⟩,
  ⟨3303898,3603090⟩,
  ⟨3303838,3603036⟩,
  ⟨3303779,3602982⟩,
  ⟨3303719,3602928⟩,
  ⟨3303659,3602874⟩,
  ⟨3303599,3602819⟩,
  ⟨3303540,3602765⟩
]

theorem screenA106600Block09568_09600 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09568 screenA106600Boundary09600 screenA106600Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9568 screenA106600Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09600_09632 : List CellEndpoint := [
  ⟨3303480,3602711⟩,
  ⟨3303420,3602657⟩,
  ⟨3303361,3602603⟩,
  ⟨3303301,3602549⟩,
  ⟨3303241,3602495⟩,
  ⟨3303182,3602441⟩,
  ⟨3303122,3602386⟩,
  ⟨3303062,3602332⟩,
  ⟨3303003,3602278⟩,
  ⟨3302943,3602224⟩,
  ⟨3302883,3602170⟩,
  ⟨3302824,3602116⟩,
  ⟨3302764,3602062⟩,
  ⟨3302704,3602008⟩,
  ⟨3302645,3601954⟩,
  ⟨3302585,3601900⟩,
  ⟨3302525,3601846⟩,
  ⟨3302466,3601792⟩,
  ⟨3302406,3601738⟩,
  ⟨3302346,3601683⟩,
  ⟨3302287,3601629⟩,
  ⟨3302227,3601575⟩,
  ⟨3302168,3601521⟩,
  ⟨3302108,3601467⟩,
  ⟨3302048,3601413⟩,
  ⟨3301989,3601359⟩,
  ⟨3301929,3601305⟩,
  ⟨3301870,3601251⟩,
  ⟨3301810,3601197⟩,
  ⟨3301751,3601143⟩,
  ⟨3301691,3601089⟩,
  ⟨3301632,3601035⟩
]

theorem screenA106600Block09600_09632 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09600 screenA106600Boundary09632 screenA106600Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9600 screenA106600Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09632_09664 : List CellEndpoint := [
  ⟨3301572,3600981⟩,
  ⟨3301512,3600927⟩,
  ⟨3301453,3600873⟩,
  ⟨3301393,3600819⟩,
  ⟨3301334,3600765⟩,
  ⟨3301274,3600712⟩,
  ⟨3301215,3600658⟩,
  ⟨3301155,3600604⟩,
  ⟨3301096,3600550⟩,
  ⟨3301036,3600496⟩,
  ⟨3300977,3600442⟩,
  ⟨3300917,3600388⟩,
  ⟨3300858,3600334⟩,
  ⟨3300798,3600280⟩,
  ⟨3300739,3600226⟩,
  ⟨3300679,3600172⟩,
  ⟨3300620,3600118⟩,
  ⟨3300560,3600064⟩,
  ⟨3300501,3600011⟩,
  ⟨3300442,3599957⟩,
  ⟨3300382,3599903⟩,
  ⟨3300323,3599849⟩,
  ⟨3300263,3599795⟩,
  ⟨3300204,3599741⟩,
  ⟨3300144,3599687⟩,
  ⟨3300085,3599633⟩,
  ⟨3300025,3599580⟩,
  ⟨3299966,3599526⟩,
  ⟨3299907,3599472⟩,
  ⟨3299847,3599418⟩,
  ⟨3299788,3599364⟩,
  ⟨3299728,3599310⟩
]

theorem screenA106600Block09632_09664 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09632 screenA106600Boundary09664 screenA106600Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9632 screenA106600Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09664_09696 : List CellEndpoint := [
  ⟨3299669,3599257⟩,
  ⟨3299610,3599203⟩,
  ⟨3299550,3599149⟩,
  ⟨3299491,3599095⟩,
  ⟨3299432,3599041⟩,
  ⟨3299372,3598987⟩,
  ⟨3299313,3598934⟩,
  ⟨3299253,3598880⟩,
  ⟨3299194,3598826⟩,
  ⟨3299135,3598772⟩,
  ⟨3299075,3598719⟩,
  ⟨3299016,3598665⟩,
  ⟨3298957,3598611⟩,
  ⟨3298897,3598557⟩,
  ⟨3298838,3598503⟩,
  ⟨3298779,3598450⟩,
  ⟨3298719,3598396⟩,
  ⟨3298660,3598342⟩,
  ⟨3298601,3598288⟩,
  ⟨3298542,3598235⟩,
  ⟨3298482,3598181⟩,
  ⟨3298423,3598127⟩,
  ⟨3298364,3598074⟩,
  ⟨3298304,3598020⟩,
  ⟨3298245,3597966⟩,
  ⟨3298186,3597912⟩,
  ⟨3298127,3597859⟩,
  ⟨3298067,3597805⟩,
  ⟨3298008,3597751⟩,
  ⟨3297949,3597698⟩,
  ⟨3297890,3597644⟩,
  ⟨3297830,3597590⟩
]

theorem screenA106600Block09664_09696 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09664 screenA106600Boundary09696 screenA106600Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9664 screenA106600Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09696_09728 : List CellEndpoint := [
  ⟨3297771,3597537⟩,
  ⟨3297712,3597483⟩,
  ⟨3297653,3597429⟩,
  ⟨3297593,3597376⟩,
  ⟨3297534,3597322⟩,
  ⟨3297475,3597268⟩,
  ⟨3297416,3597215⟩,
  ⟨3297356,3597161⟩,
  ⟨3297297,3597107⟩,
  ⟨3297238,3597054⟩,
  ⟨3297179,3597000⟩,
  ⟨3297120,3596947⟩,
  ⟨3297060,3596893⟩,
  ⟨3297001,3596839⟩,
  ⟨3296942,3596786⟩,
  ⟨3296883,3596732⟩,
  ⟨3296824,3596679⟩,
  ⟨3296764,3596625⟩,
  ⟨3296705,3596571⟩,
  ⟨3296646,3596518⟩,
  ⟨3296587,3596464⟩,
  ⟨3296528,3596411⟩,
  ⟨3296469,3596357⟩,
  ⟨3296410,3596304⟩,
  ⟨3296350,3596250⟩,
  ⟨3296291,3596196⟩,
  ⟨3296232,3596143⟩,
  ⟨3296173,3596089⟩,
  ⟨3296114,3596036⟩,
  ⟨3296055,3595982⟩,
  ⟨3295996,3595929⟩,
  ⟨3295937,3595875⟩
]

theorem screenA106600Block09696_09728 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09696 screenA106600Boundary09728 screenA106600Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9696 screenA106600Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09216_09280 : List CellEndpoint := screenA106600Rows09216_09248++screenA106600Rows09248_09280
theorem screenA106600Block09216_09280 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09216 screenA106600Boundary09280 screenA106600Rows09216_09280 :=
  screenA106600Block09216_09248.append screenA106600Block09248_09280

def screenA106600Rows09280_09344 : List CellEndpoint := screenA106600Rows09280_09312++screenA106600Rows09312_09344
theorem screenA106600Block09280_09344 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09280 screenA106600Boundary09344 screenA106600Rows09280_09344 :=
  screenA106600Block09280_09312.append screenA106600Block09312_09344

def screenA106600Rows09216_09344 : List CellEndpoint := screenA106600Rows09216_09280++screenA106600Rows09280_09344
theorem screenA106600Block09216_09344 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09216 screenA106600Boundary09344 screenA106600Rows09216_09344 :=
  screenA106600Block09216_09280.append screenA106600Block09280_09344

def screenA106600Rows09344_09408 : List CellEndpoint := screenA106600Rows09344_09376++screenA106600Rows09376_09408
theorem screenA106600Block09344_09408 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09344 screenA106600Boundary09408 screenA106600Rows09344_09408 :=
  screenA106600Block09344_09376.append screenA106600Block09376_09408

def screenA106600Rows09408_09472 : List CellEndpoint := screenA106600Rows09408_09440++screenA106600Rows09440_09472
theorem screenA106600Block09408_09472 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09408 screenA106600Boundary09472 screenA106600Rows09408_09472 :=
  screenA106600Block09408_09440.append screenA106600Block09440_09472

def screenA106600Rows09344_09472 : List CellEndpoint := screenA106600Rows09344_09408++screenA106600Rows09408_09472
theorem screenA106600Block09344_09472 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09344 screenA106600Boundary09472 screenA106600Rows09344_09472 :=
  screenA106600Block09344_09408.append screenA106600Block09408_09472

def screenA106600Rows09216_09472 : List CellEndpoint := screenA106600Rows09216_09344++screenA106600Rows09344_09472
theorem screenA106600Block09216_09472 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09216 screenA106600Boundary09472 screenA106600Rows09216_09472 :=
  screenA106600Block09216_09344.append screenA106600Block09344_09472

def screenA106600Rows09472_09536 : List CellEndpoint := screenA106600Rows09472_09504++screenA106600Rows09504_09536
theorem screenA106600Block09472_09536 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09472 screenA106600Boundary09536 screenA106600Rows09472_09536 :=
  screenA106600Block09472_09504.append screenA106600Block09504_09536

def screenA106600Rows09536_09600 : List CellEndpoint := screenA106600Rows09536_09568++screenA106600Rows09568_09600
theorem screenA106600Block09536_09600 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09536 screenA106600Boundary09600 screenA106600Rows09536_09600 :=
  screenA106600Block09536_09568.append screenA106600Block09568_09600

def screenA106600Rows09472_09600 : List CellEndpoint := screenA106600Rows09472_09536++screenA106600Rows09536_09600
theorem screenA106600Block09472_09600 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09472 screenA106600Boundary09600 screenA106600Rows09472_09600 :=
  screenA106600Block09472_09536.append screenA106600Block09536_09600

def screenA106600Rows09600_09664 : List CellEndpoint := screenA106600Rows09600_09632++screenA106600Rows09632_09664
theorem screenA106600Block09600_09664 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09600 screenA106600Boundary09664 screenA106600Rows09600_09664 :=
  screenA106600Block09600_09632.append screenA106600Block09632_09664

def screenA106600Rows09664_09728 : List CellEndpoint := screenA106600Rows09664_09696++screenA106600Rows09696_09728
theorem screenA106600Block09664_09728 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09664 screenA106600Boundary09728 screenA106600Rows09664_09728 :=
  screenA106600Block09664_09696.append screenA106600Block09696_09728

def screenA106600Rows09600_09728 : List CellEndpoint := screenA106600Rows09600_09664++screenA106600Rows09664_09728
theorem screenA106600Block09600_09728 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09600 screenA106600Boundary09728 screenA106600Rows09600_09728 :=
  screenA106600Block09600_09664.append screenA106600Block09664_09728

def screenA106600Rows09472_09728 : List CellEndpoint := screenA106600Rows09472_09600++screenA106600Rows09600_09728
theorem screenA106600Block09472_09728 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09472 screenA106600Boundary09728 screenA106600Rows09472_09728 :=
  screenA106600Block09472_09600.append screenA106600Block09600_09728

def screenA106600Rows09216_09728 : List CellEndpoint := screenA106600Rows09216_09472++screenA106600Rows09472_09728
theorem screenA106600Block09216_09728 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09216 screenA106600Boundary09728 screenA106600Rows09216_09728 :=
  screenA106600Block09216_09472.append screenA106600Block09472_09728

end V8.RealModel.ScreenGrid
