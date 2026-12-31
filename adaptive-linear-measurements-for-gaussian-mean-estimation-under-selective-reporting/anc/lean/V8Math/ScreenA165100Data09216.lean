import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows09216_09248 : List CellEndpoint := [
  ⟨3455171,3742819⟩,
  ⟨3455111,3742765⟩,
  ⟨3455052,3742710⟩,
  ⟨3454992,3742656⟩,
  ⟨3454933,3742601⟩,
  ⟨3454873,3742547⟩,
  ⟨3454814,3742492⟩,
  ⟨3454755,3742438⟩,
  ⟨3454695,3742383⟩,
  ⟨3454636,3742329⟩,
  ⟨3454576,3742274⟩,
  ⟨3454517,3742220⟩,
  ⟨3454458,3742166⟩,
  ⟨3454398,3742111⟩,
  ⟨3454339,3742057⟩,
  ⟨3454280,3742002⟩,
  ⟨3454220,3741948⟩,
  ⟨3454161,3741893⟩,
  ⟨3454101,3741839⟩,
  ⟨3454042,3741785⟩,
  ⟨3453983,3741730⟩,
  ⟨3453923,3741676⟩,
  ⟨3453864,3741621⟩,
  ⟨3453805,3741567⟩,
  ⟨3453745,3741513⟩,
  ⟨3453686,3741458⟩,
  ⟨3453627,3741404⟩,
  ⟨3453568,3741349⟩,
  ⟨3453508,3741295⟩,
  ⟨3453449,3741241⟩,
  ⟨3453390,3741186⟩,
  ⟨3453330,3741132⟩
]

theorem screenA165100Block09216_09248 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09216 screenA165100Boundary09248 screenA165100Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9216 screenA165100Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09248_09280 : List CellEndpoint := [
  ⟨3453271,3741078⟩,
  ⟨3453212,3741023⟩,
  ⟨3453153,3740969⟩,
  ⟨3453093,3740915⟩,
  ⟨3453034,3740860⟩,
  ⟨3452975,3740806⟩,
  ⟨3452916,3740752⟩,
  ⟨3452856,3740697⟩,
  ⟨3452797,3740643⟩,
  ⟨3452738,3740589⟩,
  ⟨3452679,3740534⟩,
  ⟨3452619,3740480⟩,
  ⟨3452560,3740426⟩,
  ⟨3452501,3740372⟩,
  ⟨3452442,3740317⟩,
  ⟨3452383,3740263⟩,
  ⟨3452323,3740209⟩,
  ⟨3452264,3740154⟩,
  ⟨3452205,3740100⟩,
  ⟨3452146,3740046⟩,
  ⟨3452087,3739992⟩,
  ⟨3452027,3739937⟩,
  ⟨3451968,3739883⟩,
  ⟨3451909,3739829⟩,
  ⟨3451850,3739775⟩,
  ⟨3451791,3739721⟩,
  ⟨3451732,3739666⟩,
  ⟨3451673,3739612⟩,
  ⟨3451613,3739558⟩,
  ⟨3451554,3739504⟩,
  ⟨3451495,3739450⟩,
  ⟨3451436,3739395⟩
]

theorem screenA165100Block09248_09280 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09248 screenA165100Boundary09280 screenA165100Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9248 screenA165100Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09280_09312 : List CellEndpoint := [
  ⟨3451377,3739341⟩,
  ⟨3451318,3739287⟩,
  ⟨3451259,3739233⟩,
  ⟨3451200,3739179⟩,
  ⟨3451141,3739124⟩,
  ⟨3451082,3739070⟩,
  ⟨3451022,3739016⟩,
  ⟨3450963,3738962⟩,
  ⟨3450904,3738908⟩,
  ⟨3450845,3738854⟩,
  ⟨3450786,3738800⟩,
  ⟨3450727,3738745⟩,
  ⟨3450668,3738691⟩,
  ⟨3450609,3738637⟩,
  ⟨3450550,3738583⟩,
  ⟨3450491,3738529⟩,
  ⟨3450432,3738475⟩,
  ⟨3450373,3738421⟩,
  ⟨3450314,3738367⟩,
  ⟨3450255,3738313⟩,
  ⟨3450196,3738259⟩,
  ⟨3450137,3738205⟩,
  ⟨3450078,3738150⟩,
  ⟨3450019,3738096⟩,
  ⟨3449960,3738042⟩,
  ⟨3449901,3737988⟩,
  ⟨3449842,3737934⟩,
  ⟨3449783,3737880⟩,
  ⟨3449724,3737826⟩,
  ⟨3449665,3737772⟩,
  ⟨3449606,3737718⟩,
  ⟨3449547,3737664⟩
]

theorem screenA165100Block09280_09312 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09280 screenA165100Boundary09312 screenA165100Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9280 screenA165100Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09312_09344 : List CellEndpoint := [
  ⟨3449488,3737610⟩,
  ⟨3449429,3737556⟩,
  ⟨3449371,3737502⟩,
  ⟨3449312,3737448⟩,
  ⟨3449253,3737394⟩,
  ⟨3449194,3737340⟩,
  ⟨3449135,3737286⟩,
  ⟨3449076,3737232⟩,
  ⟨3449017,3737178⟩,
  ⟨3448958,3737124⟩,
  ⟨3448899,3737070⟩,
  ⟨3448840,3737016⟩,
  ⟨3448781,3736962⟩,
  ⟨3448723,3736908⟩,
  ⟨3448664,3736854⟩,
  ⟨3448605,3736800⟩,
  ⟨3448546,3736746⟩,
  ⟨3448487,3736692⟩,
  ⟨3448428,3736639⟩,
  ⟨3448369,3736585⟩,
  ⟨3448311,3736531⟩,
  ⟨3448252,3736477⟩,
  ⟨3448193,3736423⟩,
  ⟨3448134,3736369⟩,
  ⟨3448075,3736315⟩,
  ⟨3448016,3736261⟩,
  ⟨3447958,3736207⟩,
  ⟨3447899,3736153⟩,
  ⟨3447840,3736100⟩,
  ⟨3447781,3736046⟩,
  ⟨3447722,3735992⟩,
  ⟨3447664,3735938⟩
]

theorem screenA165100Block09312_09344 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09312 screenA165100Boundary09344 screenA165100Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9312 screenA165100Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09344_09376 : List CellEndpoint := [
  ⟨3447605,3735884⟩,
  ⟨3447546,3735830⟩,
  ⟨3447487,3735776⟩,
  ⟨3447428,3735723⟩,
  ⟨3447370,3735669⟩,
  ⟨3447311,3735615⟩,
  ⟨3447252,3735561⟩,
  ⟨3447193,3735507⟩,
  ⟨3447135,3735453⟩,
  ⟨3447076,3735400⟩,
  ⟨3447017,3735346⟩,
  ⟨3446958,3735292⟩,
  ⟨3446900,3735238⟩,
  ⟨3446841,3735184⟩,
  ⟨3446782,3735131⟩,
  ⟨3446724,3735077⟩,
  ⟨3446665,3735023⟩,
  ⟨3446606,3734969⟩,
  ⟨3446547,3734916⟩,
  ⟨3446489,3734862⟩,
  ⟨3446430,3734808⟩,
  ⟨3446371,3734754⟩,
  ⟨3446313,3734701⟩,
  ⟨3446254,3734647⟩,
  ⟨3446195,3734593⟩,
  ⟨3446137,3734539⟩,
  ⟨3446078,3734486⟩,
  ⟨3446019,3734432⟩,
  ⟨3445961,3734378⟩,
  ⟨3445902,3734324⟩,
  ⟨3445844,3734271⟩,
  ⟨3445785,3734217⟩
]

theorem screenA165100Block09344_09376 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09344 screenA165100Boundary09376 screenA165100Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9344 screenA165100Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09376_09408 : List CellEndpoint := [
  ⟨3445726,3734163⟩,
  ⟨3445668,3734110⟩,
  ⟨3445609,3734056⟩,
  ⟨3445550,3734002⟩,
  ⟨3445492,3733949⟩,
  ⟨3445433,3733895⟩,
  ⟨3445375,3733841⟩,
  ⟨3445316,3733788⟩,
  ⟨3445257,3733734⟩,
  ⟨3445199,3733680⟩,
  ⟨3445140,3733627⟩,
  ⟨3445082,3733573⟩,
  ⟨3445023,3733519⟩,
  ⟨3444965,3733466⟩,
  ⟨3444906,3733412⟩,
  ⟨3444848,3733359⟩,
  ⟨3444789,3733305⟩,
  ⟨3444730,3733251⟩,
  ⟨3444672,3733198⟩,
  ⟨3444613,3733144⟩,
  ⟨3444555,3733091⟩,
  ⟨3444496,3733037⟩,
  ⟨3444438,3732983⟩,
  ⟨3444379,3732930⟩,
  ⟨3444321,3732876⟩,
  ⟨3444262,3732823⟩,
  ⟨3444204,3732769⟩,
  ⟨3444145,3732715⟩,
  ⟨3444087,3732662⟩,
  ⟨3444028,3732608⟩,
  ⟨3443970,3732555⟩,
  ⟨3443911,3732501⟩
]

theorem screenA165100Block09376_09408 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09376 screenA165100Boundary09408 screenA165100Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9376 screenA165100Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09408_09440 : List CellEndpoint := [
  ⟨3443853,3732448⟩,
  ⟨3443795,3732394⟩,
  ⟨3443736,3732341⟩,
  ⟨3443678,3732287⟩,
  ⟨3443619,3732234⟩,
  ⟨3443561,3732180⟩,
  ⟨3443502,3732127⟩,
  ⟨3443444,3732073⟩,
  ⟨3443386,3732020⟩,
  ⟨3443327,3731966⟩,
  ⟨3443269,3731913⟩,
  ⟨3443210,3731859⟩,
  ⟨3443152,3731806⟩,
  ⟨3443093,3731752⟩,
  ⟨3443035,3731699⟩,
  ⟨3442977,3731645⟩,
  ⟨3442918,3731592⟩,
  ⟨3442860,3731538⟩,
  ⟨3442802,3731485⟩,
  ⟨3442743,3731432⟩,
  ⟨3442685,3731378⟩,
  ⟨3442626,3731325⟩,
  ⟨3442568,3731271⟩,
  ⟨3442510,3731218⟩,
  ⟨3442451,3731164⟩,
  ⟨3442393,3731111⟩,
  ⟨3442335,3731058⟩,
  ⟨3442276,3731004⟩,
  ⟨3442218,3730951⟩,
  ⟨3442160,3730897⟩,
  ⟨3442101,3730844⟩,
  ⟨3442043,3730791⟩
]

theorem screenA165100Block09408_09440 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09408 screenA165100Boundary09440 screenA165100Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9408 screenA165100Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09440_09472 : List CellEndpoint := [
  ⟨3441985,3730737⟩,
  ⟨3441927,3730684⟩,
  ⟨3441868,3730631⟩,
  ⟨3441810,3730577⟩,
  ⟨3441752,3730524⟩,
  ⟨3441693,3730471⟩,
  ⟨3441635,3730417⟩,
  ⟨3441577,3730364⟩,
  ⟨3441519,3730311⟩,
  ⟨3441460,3730257⟩,
  ⟨3441402,3730204⟩,
  ⟨3441344,3730151⟩,
  ⟨3441286,3730097⟩,
  ⟨3441227,3730044⟩,
  ⟨3441169,3729991⟩,
  ⟨3441111,3729937⟩,
  ⟨3441053,3729884⟩,
  ⟨3440994,3729831⟩,
  ⟨3440936,3729777⟩,
  ⟨3440878,3729724⟩,
  ⟨3440820,3729671⟩,
  ⟨3440762,3729618⟩,
  ⟨3440703,3729564⟩,
  ⟨3440645,3729511⟩,
  ⟨3440587,3729458⟩,
  ⟨3440529,3729405⟩,
  ⟨3440471,3729351⟩,
  ⟨3440412,3729298⟩,
  ⟨3440354,3729245⟩,
  ⟨3440296,3729192⟩,
  ⟨3440238,3729138⟩,
  ⟨3440180,3729085⟩
]

theorem screenA165100Block09440_09472 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09440 screenA165100Boundary09472 screenA165100Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9440 screenA165100Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09472_09504 : List CellEndpoint := [
  ⟨3440122,3729032⟩,
  ⟨3440064,3728979⟩,
  ⟨3440005,3728926⟩,
  ⟨3439947,3728872⟩,
  ⟨3439889,3728819⟩,
  ⟨3439831,3728766⟩,
  ⟨3439773,3728713⟩,
  ⟨3439715,3728660⟩,
  ⟨3439657,3728606⟩,
  ⟨3439599,3728553⟩,
  ⟨3439541,3728500⟩,
  ⟨3439482,3728447⟩,
  ⟨3439424,3728394⟩,
  ⟨3439366,3728341⟩,
  ⟨3439308,3728287⟩,
  ⟨3439250,3728234⟩,
  ⟨3439192,3728181⟩,
  ⟨3439134,3728128⟩,
  ⟨3439076,3728075⟩,
  ⟨3439018,3728022⟩,
  ⟨3438960,3727969⟩,
  ⟨3438902,3727916⟩,
  ⟨3438844,3727862⟩,
  ⟨3438786,3727809⟩,
  ⟨3438728,3727756⟩,
  ⟨3438670,3727703⟩,
  ⟨3438612,3727650⟩,
  ⟨3438554,3727597⟩,
  ⟨3438496,3727544⟩,
  ⟨3438438,3727491⟩,
  ⟨3438380,3727438⟩,
  ⟨3438322,3727385⟩
]

theorem screenA165100Block09472_09504 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09472 screenA165100Boundary09504 screenA165100Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9472 screenA165100Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09504_09536 : List CellEndpoint := [
  ⟨3438264,3727332⟩,
  ⟨3438206,3727279⟩,
  ⟨3438148,3727226⟩,
  ⟨3438090,3727173⟩,
  ⟨3438032,3727119⟩,
  ⟨3437974,3727066⟩,
  ⟨3437916,3727013⟩,
  ⟨3437858,3726960⟩,
  ⟨3437800,3726907⟩,
  ⟨3437742,3726854⟩,
  ⟨3437684,3726801⟩,
  ⟨3437626,3726748⟩,
  ⟨3437568,3726695⟩,
  ⟨3437510,3726642⟩,
  ⟨3437452,3726589⟩,
  ⟨3437394,3726536⟩,
  ⟨3437337,3726483⟩,
  ⟨3437279,3726430⟩,
  ⟨3437221,3726377⟩,
  ⟨3437163,3726324⟩,
  ⟨3437105,3726272⟩,
  ⟨3437047,3726219⟩,
  ⟨3436989,3726166⟩,
  ⟨3436931,3726113⟩,
  ⟨3436873,3726060⟩,
  ⟨3436815,3726007⟩,
  ⟨3436758,3725954⟩,
  ⟨3436700,3725901⟩,
  ⟨3436642,3725848⟩,
  ⟨3436584,3725795⟩,
  ⟨3436526,3725742⟩,
  ⟨3436468,3725689⟩
]

theorem screenA165100Block09504_09536 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09504 screenA165100Boundary09536 screenA165100Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9504 screenA165100Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09536_09568 : List CellEndpoint := [
  ⟨3436411,3725636⟩,
  ⟨3436353,3725583⟩,
  ⟨3436295,3725531⟩,
  ⟨3436237,3725478⟩,
  ⟨3436179,3725425⟩,
  ⟨3436121,3725372⟩,
  ⟨3436064,3725319⟩,
  ⟨3436006,3725266⟩,
  ⟨3435948,3725213⟩,
  ⟨3435890,3725160⟩,
  ⟨3435832,3725108⟩,
  ⟨3435775,3725055⟩,
  ⟨3435717,3725002⟩,
  ⟨3435659,3724949⟩,
  ⟨3435601,3724896⟩,
  ⟨3435544,3724843⟩,
  ⟨3435486,3724791⟩,
  ⟨3435428,3724738⟩,
  ⟨3435370,3724685⟩,
  ⟨3435313,3724632⟩,
  ⟨3435255,3724579⟩,
  ⟨3435197,3724527⟩,
  ⟨3435139,3724474⟩,
  ⟨3435082,3724421⟩,
  ⟨3435024,3724368⟩,
  ⟨3434966,3724315⟩,
  ⟨3434908,3724263⟩,
  ⟨3434851,3724210⟩,
  ⟨3434793,3724157⟩,
  ⟨3434735,3724104⟩,
  ⟨3434678,3724052⟩,
  ⟨3434620,3723999⟩
]

theorem screenA165100Block09536_09568 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09536 screenA165100Boundary09568 screenA165100Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9536 screenA165100Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09568_09600 : List CellEndpoint := [
  ⟨3434562,3723946⟩,
  ⟨3434505,3723893⟩,
  ⟨3434447,3723841⟩,
  ⟨3434389,3723788⟩,
  ⟨3434332,3723735⟩,
  ⟨3434274,3723682⟩,
  ⟨3434216,3723630⟩,
  ⟨3434159,3723577⟩,
  ⟨3434101,3723524⟩,
  ⟨3434043,3723472⟩,
  ⟨3433986,3723419⟩,
  ⟨3433928,3723366⟩,
  ⟨3433871,3723314⟩,
  ⟨3433813,3723261⟩,
  ⟨3433755,3723208⟩,
  ⟨3433698,3723156⟩,
  ⟨3433640,3723103⟩,
  ⟨3433583,3723050⟩,
  ⟨3433525,3722998⟩,
  ⟨3433467,3722945⟩,
  ⟨3433410,3722892⟩,
  ⟨3433352,3722840⟩,
  ⟨3433295,3722787⟩,
  ⟨3433237,3722734⟩,
  ⟨3433179,3722682⟩,
  ⟨3433122,3722629⟩,
  ⟨3433064,3722576⟩,
  ⟨3433007,3722524⟩,
  ⟨3432949,3722471⟩,
  ⟨3432892,3722419⟩,
  ⟨3432834,3722366⟩,
  ⟨3432777,3722313⟩
]

theorem screenA165100Block09568_09600 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09568 screenA165100Boundary09600 screenA165100Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9568 screenA165100Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09600_09632 : List CellEndpoint := [
  ⟨3432719,3722261⟩,
  ⟨3432662,3722208⟩,
  ⟨3432604,3722156⟩,
  ⟨3432547,3722103⟩,
  ⟨3432489,3722050⟩,
  ⟨3432432,3721998⟩,
  ⟨3432374,3721945⟩,
  ⟨3432317,3721893⟩,
  ⟨3432259,3721840⟩,
  ⟨3432202,3721788⟩,
  ⟨3432144,3721735⟩,
  ⟨3432087,3721683⟩,
  ⟨3432029,3721630⟩,
  ⟨3431972,3721578⟩,
  ⟨3431914,3721525⟩,
  ⟨3431857,3721473⟩,
  ⟨3431799,3721420⟩,
  ⟨3431742,3721367⟩,
  ⟨3431685,3721315⟩,
  ⟨3431627,3721262⟩,
  ⟨3431570,3721210⟩,
  ⟨3431512,3721157⟩,
  ⟨3431455,3721105⟩,
  ⟨3431397,3721053⟩,
  ⟨3431340,3721000⟩,
  ⟨3431283,3720948⟩,
  ⟨3431225,3720895⟩,
  ⟨3431168,3720843⟩,
  ⟨3431110,3720790⟩,
  ⟨3431053,3720738⟩,
  ⟨3430996,3720685⟩,
  ⟨3430938,3720633⟩
]

theorem screenA165100Block09600_09632 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09600 screenA165100Boundary09632 screenA165100Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9600 screenA165100Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09632_09664 : List CellEndpoint := [
  ⟨3430881,3720580⟩,
  ⟨3430824,3720528⟩,
  ⟨3430766,3720476⟩,
  ⟨3430709,3720423⟩,
  ⟨3430651,3720371⟩,
  ⟨3430594,3720318⟩,
  ⟨3430537,3720266⟩,
  ⟨3430479,3720213⟩,
  ⟨3430422,3720161⟩,
  ⟨3430365,3720109⟩,
  ⟨3430307,3720056⟩,
  ⟨3430250,3720004⟩,
  ⟨3430193,3719952⟩,
  ⟨3430135,3719899⟩,
  ⟨3430078,3719847⟩,
  ⟨3430021,3719794⟩,
  ⟨3429964,3719742⟩,
  ⟨3429906,3719690⟩,
  ⟨3429849,3719637⟩,
  ⟨3429792,3719585⟩,
  ⟨3429734,3719533⟩,
  ⟨3429677,3719480⟩,
  ⟨3429620,3719428⟩,
  ⟨3429563,3719376⟩,
  ⟨3429505,3719323⟩,
  ⟨3429448,3719271⟩,
  ⟨3429391,3719219⟩,
  ⟨3429334,3719166⟩,
  ⟨3429276,3719114⟩,
  ⟨3429219,3719062⟩,
  ⟨3429162,3719010⟩,
  ⟨3429105,3718957⟩
]

theorem screenA165100Block09632_09664 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09632 screenA165100Boundary09664 screenA165100Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9632 screenA165100Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09664_09696 : List CellEndpoint := [
  ⟨3429047,3718905⟩,
  ⟨3428990,3718853⟩,
  ⟨3428933,3718800⟩,
  ⟨3428876,3718748⟩,
  ⟨3428818,3718696⟩,
  ⟨3428761,3718644⟩,
  ⟨3428704,3718591⟩,
  ⟨3428647,3718539⟩,
  ⟨3428590,3718487⟩,
  ⟨3428533,3718435⟩,
  ⟨3428475,3718382⟩,
  ⟨3428418,3718330⟩,
  ⟨3428361,3718278⟩,
  ⟨3428304,3718226⟩,
  ⟨3428247,3718173⟩,
  ⟨3428190,3718121⟩,
  ⟨3428132,3718069⟩,
  ⟨3428075,3718017⟩,
  ⟨3428018,3717965⟩,
  ⟨3427961,3717912⟩,
  ⟨3427904,3717860⟩,
  ⟨3427847,3717808⟩,
  ⟨3427790,3717756⟩,
  ⟨3427732,3717704⟩,
  ⟨3427675,3717652⟩,
  ⟨3427618,3717599⟩,
  ⟨3427561,3717547⟩,
  ⟨3427504,3717495⟩,
  ⟨3427447,3717443⟩,
  ⟨3427390,3717391⟩,
  ⟨3427333,3717339⟩,
  ⟨3427276,3717286⟩
]

theorem screenA165100Block09664_09696 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09664 screenA165100Boundary09696 screenA165100Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9664 screenA165100Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09696_09728 : List CellEndpoint := [
  ⟨3427219,3717234⟩,
  ⟨3427162,3717182⟩,
  ⟨3427105,3717130⟩,
  ⟨3427048,3717078⟩,
  ⟨3426990,3717026⟩,
  ⟨3426933,3716974⟩,
  ⟨3426876,3716922⟩,
  ⟨3426819,3716870⟩,
  ⟨3426762,3716817⟩,
  ⟨3426705,3716765⟩,
  ⟨3426648,3716713⟩,
  ⟨3426591,3716661⟩,
  ⟨3426534,3716609⟩,
  ⟨3426477,3716557⟩,
  ⟨3426420,3716505⟩,
  ⟨3426363,3716453⟩,
  ⟨3426306,3716401⟩,
  ⟨3426249,3716349⟩,
  ⟨3426192,3716297⟩,
  ⟨3426135,3716245⟩,
  ⟨3426078,3716193⟩,
  ⟨3426021,3716141⟩,
  ⟨3425964,3716089⟩,
  ⟨3425907,3716037⟩,
  ⟨3425850,3715985⟩,
  ⟨3425793,3715933⟩,
  ⟨3425737,3715881⟩,
  ⟨3425680,3715829⟩,
  ⟨3425623,3715777⟩,
  ⟨3425566,3715725⟩,
  ⟨3425509,3715673⟩,
  ⟨3425452,3715621⟩
]

theorem screenA165100Block09696_09728 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09696 screenA165100Boundary09728 screenA165100Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9696 screenA165100Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09216_09280 : List CellEndpoint := screenA165100Rows09216_09248++screenA165100Rows09248_09280
theorem screenA165100Block09216_09280 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09216 screenA165100Boundary09280 screenA165100Rows09216_09280 :=
  screenA165100Block09216_09248.append screenA165100Block09248_09280

def screenA165100Rows09280_09344 : List CellEndpoint := screenA165100Rows09280_09312++screenA165100Rows09312_09344
theorem screenA165100Block09280_09344 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09280 screenA165100Boundary09344 screenA165100Rows09280_09344 :=
  screenA165100Block09280_09312.append screenA165100Block09312_09344

def screenA165100Rows09216_09344 : List CellEndpoint := screenA165100Rows09216_09280++screenA165100Rows09280_09344
theorem screenA165100Block09216_09344 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09216 screenA165100Boundary09344 screenA165100Rows09216_09344 :=
  screenA165100Block09216_09280.append screenA165100Block09280_09344

def screenA165100Rows09344_09408 : List CellEndpoint := screenA165100Rows09344_09376++screenA165100Rows09376_09408
theorem screenA165100Block09344_09408 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09344 screenA165100Boundary09408 screenA165100Rows09344_09408 :=
  screenA165100Block09344_09376.append screenA165100Block09376_09408

def screenA165100Rows09408_09472 : List CellEndpoint := screenA165100Rows09408_09440++screenA165100Rows09440_09472
theorem screenA165100Block09408_09472 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09408 screenA165100Boundary09472 screenA165100Rows09408_09472 :=
  screenA165100Block09408_09440.append screenA165100Block09440_09472

def screenA165100Rows09344_09472 : List CellEndpoint := screenA165100Rows09344_09408++screenA165100Rows09408_09472
theorem screenA165100Block09344_09472 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09344 screenA165100Boundary09472 screenA165100Rows09344_09472 :=
  screenA165100Block09344_09408.append screenA165100Block09408_09472

def screenA165100Rows09216_09472 : List CellEndpoint := screenA165100Rows09216_09344++screenA165100Rows09344_09472
theorem screenA165100Block09216_09472 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09216 screenA165100Boundary09472 screenA165100Rows09216_09472 :=
  screenA165100Block09216_09344.append screenA165100Block09344_09472

def screenA165100Rows09472_09536 : List CellEndpoint := screenA165100Rows09472_09504++screenA165100Rows09504_09536
theorem screenA165100Block09472_09536 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09472 screenA165100Boundary09536 screenA165100Rows09472_09536 :=
  screenA165100Block09472_09504.append screenA165100Block09504_09536

def screenA165100Rows09536_09600 : List CellEndpoint := screenA165100Rows09536_09568++screenA165100Rows09568_09600
theorem screenA165100Block09536_09600 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09536 screenA165100Boundary09600 screenA165100Rows09536_09600 :=
  screenA165100Block09536_09568.append screenA165100Block09568_09600

def screenA165100Rows09472_09600 : List CellEndpoint := screenA165100Rows09472_09536++screenA165100Rows09536_09600
theorem screenA165100Block09472_09600 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09472 screenA165100Boundary09600 screenA165100Rows09472_09600 :=
  screenA165100Block09472_09536.append screenA165100Block09536_09600

def screenA165100Rows09600_09664 : List CellEndpoint := screenA165100Rows09600_09632++screenA165100Rows09632_09664
theorem screenA165100Block09600_09664 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09600 screenA165100Boundary09664 screenA165100Rows09600_09664 :=
  screenA165100Block09600_09632.append screenA165100Block09632_09664

def screenA165100Rows09664_09728 : List CellEndpoint := screenA165100Rows09664_09696++screenA165100Rows09696_09728
theorem screenA165100Block09664_09728 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09664 screenA165100Boundary09728 screenA165100Rows09664_09728 :=
  screenA165100Block09664_09696.append screenA165100Block09696_09728

def screenA165100Rows09600_09728 : List CellEndpoint := screenA165100Rows09600_09664++screenA165100Rows09664_09728
theorem screenA165100Block09600_09728 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09600 screenA165100Boundary09728 screenA165100Rows09600_09728 :=
  screenA165100Block09600_09664.append screenA165100Block09664_09728

def screenA165100Rows09472_09728 : List CellEndpoint := screenA165100Rows09472_09600++screenA165100Rows09600_09728
theorem screenA165100Block09472_09728 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09472 screenA165100Boundary09728 screenA165100Rows09472_09728 :=
  screenA165100Block09472_09600.append screenA165100Block09600_09728

def screenA165100Rows09216_09728 : List CellEndpoint := screenA165100Rows09216_09472++screenA165100Rows09472_09728
theorem screenA165100Block09216_09728 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09216 screenA165100Boundary09728 screenA165100Rows09216_09728 :=
  screenA165100Block09216_09472.append screenA165100Block09472_09728

end V8.RealModel.ScreenGrid
