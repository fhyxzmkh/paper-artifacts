import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows04096_04128 : List CellEndpoint := [
  ⟨3887098,4146238⟩,
  ⟨3886979,4146127⟩,
  ⟨3886861,4146015⟩,
  ⟨3886742,4145903⟩,
  ⟨3886624,4145791⟩,
  ⟨3886505,4145680⟩,
  ⟨3886387,4145568⟩,
  ⟨3886269,4145456⟩,
  ⟨3886150,4145344⟩,
  ⟨3886032,4145233⟩,
  ⟨3885914,4145121⟩,
  ⟨3885795,4145010⟩,
  ⟨3885677,4144898⟩,
  ⟨3885559,4144786⟩,
  ⟨3885441,4144675⟩,
  ⟨3885322,4144563⟩,
  ⟨3885204,4144452⟩,
  ⟨3885086,4144340⟩,
  ⟨3884968,4144229⟩,
  ⟨3884850,4144118⟩,
  ⟨3884732,4144006⟩,
  ⟨3884614,4143895⟩,
  ⟨3884496,4143784⟩,
  ⟨3884378,4143672⟩,
  ⟨3884260,4143561⟩,
  ⟨3884142,4143450⟩,
  ⟨3884024,4143338⟩,
  ⟨3883906,4143227⟩,
  ⟨3883788,4143116⟩,
  ⟨3883670,4143005⟩,
  ⟨3883553,4142894⟩,
  ⟨3883435,4142783⟩
]

theorem screenA175400Block04096_04128 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04096 screenA175400Boundary04128 screenA175400Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4096 screenA175400Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04128_04160 : List CellEndpoint := [
  ⟨3883317,4142672⟩,
  ⟨3883199,4142561⟩,
  ⟨3883082,4142449⟩,
  ⟨3882964,4142338⟩,
  ⟨3882846,4142227⟩,
  ⟨3882729,4142116⟩,
  ⟨3882611,4142006⟩,
  ⟨3882493,4141895⟩,
  ⟨3882376,4141784⟩,
  ⟨3882258,4141673⟩,
  ⟨3882141,4141562⟩,
  ⟨3882023,4141451⟩,
  ⟨3881906,4141340⟩,
  ⟨3881788,4141230⟩,
  ⟨3881671,4141119⟩,
  ⟨3881554,4141008⟩,
  ⟨3881436,4140897⟩,
  ⟨3881319,4140787⟩,
  ⟨3881202,4140676⟩,
  ⟨3881084,4140565⟩,
  ⟨3880967,4140455⟩,
  ⟨3880850,4140344⟩,
  ⟨3880733,4140234⟩,
  ⟨3880616,4140123⟩,
  ⟨3880498,4140013⟩,
  ⟨3880381,4139902⟩,
  ⟨3880264,4139792⟩,
  ⟨3880147,4139681⟩,
  ⟨3880030,4139571⟩,
  ⟨3879913,4139460⟩,
  ⟨3879796,4139350⟩,
  ⟨3879679,4139240⟩
]

theorem screenA175400Block04128_04160 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04128 screenA175400Boundary04160 screenA175400Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4128 screenA175400Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04160_04192 : List CellEndpoint := [
  ⟨3879562,4139129⟩,
  ⟨3879445,4139019⟩,
  ⟨3879328,4138909⟩,
  ⟨3879211,4138799⟩,
  ⟨3879094,4138688⟩,
  ⟨3878978,4138578⟩,
  ⟨3878861,4138468⟩,
  ⟨3878744,4138358⟩,
  ⟨3878627,4138248⟩,
  ⟨3878511,4138138⟩,
  ⟨3878394,4138028⟩,
  ⟨3878277,4137917⟩,
  ⟨3878161,4137807⟩,
  ⟨3878044,4137697⟩,
  ⟨3877927,4137587⟩,
  ⟨3877811,4137477⟩,
  ⟨3877694,4137368⟩,
  ⟨3877578,4137258⟩,
  ⟨3877461,4137148⟩,
  ⟨3877345,4137038⟩,
  ⟨3877228,4136928⟩,
  ⟨3877112,4136818⟩,
  ⟨3876995,4136708⟩,
  ⟨3876879,4136599⟩,
  ⟨3876763,4136489⟩,
  ⟨3876646,4136379⟩,
  ⟨3876530,4136269⟩,
  ⟨3876414,4136160⟩,
  ⟨3876297,4136050⟩,
  ⟨3876181,4135940⟩,
  ⟨3876065,4135831⟩,
  ⟨3875949,4135721⟩
]

theorem screenA175400Block04160_04192 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04160 screenA175400Boundary04192 screenA175400Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4160 screenA175400Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04192_04224 : List CellEndpoint := [
  ⟨3875833,4135612⟩,
  ⟨3875716,4135502⟩,
  ⟨3875600,4135393⟩,
  ⟨3875484,4135283⟩,
  ⟨3875368,4135174⟩,
  ⟨3875252,4135064⟩,
  ⟨3875136,4134955⟩,
  ⟨3875020,4134845⟩,
  ⟨3874904,4134736⟩,
  ⟨3874788,4134627⟩,
  ⟨3874672,4134517⟩,
  ⟨3874556,4134408⟩,
  ⟨3874441,4134299⟩,
  ⟨3874325,4134190⟩,
  ⟨3874209,4134080⟩,
  ⟨3874093,4133971⟩,
  ⟨3873977,4133862⟩,
  ⟨3873862,4133753⟩,
  ⟨3873746,4133644⟩,
  ⟨3873630,4133534⟩,
  ⟨3873515,4133425⟩,
  ⟨3873399,4133316⟩,
  ⟨3873283,4133207⟩,
  ⟨3873168,4133098⟩,
  ⟨3873052,4132989⟩,
  ⟨3872936,4132880⟩,
  ⟨3872821,4132771⟩,
  ⟨3872705,4132662⟩,
  ⟨3872590,4132553⟩,
  ⟨3872475,4132445⟩,
  ⟨3872359,4132336⟩,
  ⟨3872244,4132227⟩
]

theorem screenA175400Block04192_04224 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04192 screenA175400Boundary04224 screenA175400Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4192 screenA175400Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04224_04256 : List CellEndpoint := [
  ⟨3872128,4132118⟩,
  ⟨3872013,4132009⟩,
  ⟨3871898,4131900⟩,
  ⟨3871782,4131792⟩,
  ⟨3871667,4131683⟩,
  ⟨3871552,4131574⟩,
  ⟨3871437,4131466⟩,
  ⟨3871321,4131357⟩,
  ⟨3871206,4131248⟩,
  ⟨3871091,4131140⟩,
  ⟨3870976,4131031⟩,
  ⟨3870861,4130923⟩,
  ⟨3870746,4130814⟩,
  ⟨3870631,4130706⟩,
  ⟨3870515,4130597⟩,
  ⟨3870400,4130489⟩,
  ⟨3870285,4130380⟩,
  ⟨3870170,4130272⟩,
  ⟨3870056,4130163⟩,
  ⟨3869941,4130055⟩,
  ⟨3869826,4129947⟩,
  ⟨3869711,4129838⟩,
  ⟨3869596,4129730⟩,
  ⟨3869481,4129622⟩,
  ⟨3869366,4129513⟩,
  ⟨3869252,4129405⟩,
  ⟨3869137,4129297⟩,
  ⟨3869022,4129189⟩,
  ⟨3868907,4129081⟩,
  ⟨3868793,4128972⟩,
  ⟨3868678,4128864⟩,
  ⟨3868563,4128756⟩
]

theorem screenA175400Block04224_04256 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04224 screenA175400Boundary04256 screenA175400Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4224 screenA175400Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04256_04288 : List CellEndpoint := [
  ⟨3868449,4128648⟩,
  ⟨3868334,4128540⟩,
  ⟨3868220,4128432⟩,
  ⟨3868105,4128324⟩,
  ⟨3867991,4128216⟩,
  ⟨3867876,4128108⟩,
  ⟨3867762,4128000⟩,
  ⟨3867647,4127892⟩,
  ⟨3867533,4127784⟩,
  ⟨3867418,4127676⟩,
  ⟨3867304,4127569⟩,
  ⟨3867190,4127461⟩,
  ⟨3867075,4127353⟩,
  ⟨3866961,4127245⟩,
  ⟨3866847,4127137⟩,
  ⟨3866732,4127030⟩,
  ⟨3866618,4126922⟩,
  ⟨3866504,4126814⟩,
  ⟨3866390,4126707⟩,
  ⟨3866276,4126599⟩,
  ⟨3866161,4126491⟩,
  ⟨3866047,4126384⟩,
  ⟨3865933,4126276⟩,
  ⟨3865819,4126169⟩,
  ⟨3865705,4126061⟩,
  ⟨3865591,4125954⟩,
  ⟨3865477,4125846⟩,
  ⟨3865363,4125739⟩,
  ⟨3865249,4125631⟩,
  ⟨3865135,4125524⟩,
  ⟨3865021,4125416⟩,
  ⟨3864907,4125309⟩
]

theorem screenA175400Block04256_04288 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04256 screenA175400Boundary04288 screenA175400Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4256 screenA175400Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04288_04320 : List CellEndpoint := [
  ⟨3864794,4125202⟩,
  ⟨3864680,4125094⟩,
  ⟨3864566,4124987⟩,
  ⟨3864452,4124880⟩,
  ⟨3864338,4124772⟩,
  ⟨3864225,4124665⟩,
  ⟨3864111,4124558⟩,
  ⟨3863997,4124451⟩,
  ⟨3863884,4124344⟩,
  ⟨3863770,4124236⟩,
  ⟨3863656,4124129⟩,
  ⟨3863543,4124022⟩,
  ⟨3863429,4123915⟩,
  ⟨3863316,4123808⟩,
  ⟨3863202,4123701⟩,
  ⟨3863089,4123594⟩,
  ⟨3862975,4123487⟩,
  ⟨3862862,4123380⟩,
  ⟨3862748,4123273⟩,
  ⟨3862635,4123166⟩,
  ⟨3862521,4123059⟩,
  ⟨3862408,4122952⟩,
  ⟨3862295,4122845⟩,
  ⟨3862181,4122739⟩,
  ⟨3862068,4122632⟩,
  ⟨3861955,4122525⟩,
  ⟨3861842,4122418⟩,
  ⟨3861728,4122311⟩,
  ⟨3861615,4122205⟩,
  ⟨3861502,4122098⟩,
  ⟨3861389,4121991⟩,
  ⟨3861276,4121885⟩
]

theorem screenA175400Block04288_04320 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04288 screenA175400Boundary04320 screenA175400Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4288 screenA175400Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04320_04352 : List CellEndpoint := [
  ⟨3861163,4121778⟩,
  ⟨3861049,4121671⟩,
  ⟨3860936,4121565⟩,
  ⟨3860823,4121458⟩,
  ⟨3860710,4121352⟩,
  ⟨3860597,4121245⟩,
  ⟨3860484,4121139⟩,
  ⟨3860371,4121032⟩,
  ⟨3860258,4120926⟩,
  ⟨3860146,4120819⟩,
  ⟨3860033,4120713⟩,
  ⟨3859920,4120606⟩,
  ⟨3859807,4120500⟩,
  ⟨3859694,4120394⟩,
  ⟨3859581,4120287⟩,
  ⟨3859469,4120181⟩,
  ⟨3859356,4120075⟩,
  ⟨3859243,4119969⟩,
  ⟨3859131,4119862⟩,
  ⟨3859018,4119756⟩,
  ⟨3858905,4119650⟩,
  ⟨3858793,4119544⟩,
  ⟨3858680,4119438⟩,
  ⟨3858567,4119331⟩,
  ⟨3858455,4119225⟩,
  ⟨3858342,4119119⟩,
  ⟨3858230,4119013⟩,
  ⟨3858117,4118907⟩,
  ⟨3858005,4118801⟩,
  ⟨3857892,4118695⟩,
  ⟨3857780,4118589⟩,
  ⟨3857668,4118483⟩
]

theorem screenA175400Block04320_04352 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04320 screenA175400Boundary04352 screenA175400Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4320 screenA175400Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04352_04384 : List CellEndpoint := [
  ⟨3857555,4118377⟩,
  ⟨3857443,4118271⟩,
  ⟨3857331,4118165⟩,
  ⟨3857218,4118060⟩,
  ⟨3857106,4117954⟩,
  ⟨3856994,4117848⟩,
  ⟨3856881,4117742⟩,
  ⟨3856769,4117636⟩,
  ⟨3856657,4117531⟩,
  ⟨3856545,4117425⟩,
  ⟨3856433,4117319⟩,
  ⟨3856321,4117213⟩,
  ⟨3856208,4117108⟩,
  ⟨3856096,4117002⟩,
  ⟨3855984,4116896⟩,
  ⟨3855872,4116791⟩,
  ⟨3855760,4116685⟩,
  ⟨3855648,4116580⟩,
  ⟨3855536,4116474⟩,
  ⟨3855424,4116369⟩,
  ⟨3855312,4116263⟩,
  ⟨3855201,4116158⟩,
  ⟨3855089,4116052⟩,
  ⟨3854977,4115947⟩,
  ⟨3854865,4115841⟩,
  ⟨3854753,4115736⟩,
  ⟨3854641,4115631⟩,
  ⟨3854530,4115525⟩,
  ⟨3854418,4115420⟩,
  ⟨3854306,4115315⟩,
  ⟨3854195,4115209⟩,
  ⟨3854083,4115104⟩
]

theorem screenA175400Block04352_04384 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04352 screenA175400Boundary04384 screenA175400Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4352 screenA175400Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04384_04416 : List CellEndpoint := [
  ⟨3853971,4114999⟩,
  ⟨3853860,4114894⟩,
  ⟨3853748,4114788⟩,
  ⟨3853636,4114683⟩,
  ⟨3853525,4114578⟩,
  ⟨3853413,4114473⟩,
  ⟨3853302,4114368⟩,
  ⟨3853190,4114263⟩,
  ⟨3853079,4114158⟩,
  ⟨3852967,4114053⟩,
  ⟨3852856,4113948⟩,
  ⟨3852745,4113843⟩,
  ⟨3852633,4113738⟩,
  ⟨3852522,4113633⟩,
  ⟨3852411,4113528⟩,
  ⟨3852299,4113423⟩,
  ⟨3852188,4113318⟩,
  ⟨3852077,4113213⟩,
  ⟨3851965,4113108⟩,
  ⟨3851854,4113003⟩,
  ⟨3851743,4112899⟩,
  ⟨3851632,4112794⟩,
  ⟨3851521,4112689⟩,
  ⟨3851409,4112584⟩,
  ⟨3851298,4112480⟩,
  ⟨3851187,4112375⟩,
  ⟨3851076,4112270⟩,
  ⟨3850965,4112165⟩,
  ⟨3850854,4112061⟩,
  ⟨3850743,4111956⟩,
  ⟨3850632,4111852⟩,
  ⟨3850521,4111747⟩
]

theorem screenA175400Block04384_04416 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04384 screenA175400Boundary04416 screenA175400Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4384 screenA175400Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04416_04448 : List CellEndpoint := [
  ⟨3850410,4111642⟩,
  ⟨3850299,4111538⟩,
  ⟨3850189,4111433⟩,
  ⟨3850078,4111329⟩,
  ⟨3849967,4111224⟩,
  ⟨3849856,4111120⟩,
  ⟨3849745,4111016⟩,
  ⟨3849634,4110911⟩,
  ⟨3849524,4110807⟩,
  ⟨3849413,4110702⟩,
  ⟨3849302,4110598⟩,
  ⟨3849192,4110494⟩,
  ⟨3849081,4110389⟩,
  ⟨3848970,4110285⟩,
  ⟨3848860,4110181⟩,
  ⟨3848749,4110077⟩,
  ⟨3848638,4109972⟩,
  ⟨3848528,4109868⟩,
  ⟨3848417,4109764⟩,
  ⟨3848307,4109660⟩,
  ⟨3848196,4109556⟩,
  ⟨3848086,4109452⟩,
  ⟨3847975,4109348⟩,
  ⟨3847865,4109244⟩,
  ⟨3847755,4109140⟩,
  ⟨3847644,4109036⟩,
  ⟨3847534,4108931⟩,
  ⟨3847423,4108828⟩,
  ⟨3847313,4108724⟩,
  ⟨3847203,4108620⟩,
  ⟨3847093,4108516⟩,
  ⟨3846982,4108412⟩
]

theorem screenA175400Block04416_04448 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04416 screenA175400Boundary04448 screenA175400Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4416 screenA175400Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04448_04480 : List CellEndpoint := [
  ⟨3846872,4108308⟩,
  ⟨3846762,4108204⟩,
  ⟨3846652,4108100⟩,
  ⟨3846542,4107996⟩,
  ⟨3846431,4107893⟩,
  ⟨3846321,4107789⟩,
  ⟨3846211,4107685⟩,
  ⟨3846101,4107581⟩,
  ⟨3845991,4107478⟩,
  ⟨3845881,4107374⟩,
  ⟨3845771,4107270⟩,
  ⟨3845661,4107167⟩,
  ⟨3845551,4107063⟩,
  ⟨3845441,4106959⟩,
  ⟨3845331,4106856⟩,
  ⟨3845221,4106752⟩,
  ⟨3845111,4106649⟩,
  ⟨3845002,4106545⟩,
  ⟨3844892,4106442⟩,
  ⟨3844782,4106338⟩,
  ⟨3844672,4106235⟩,
  ⟨3844562,4106131⟩,
  ⟨3844453,4106028⟩,
  ⟨3844343,4105924⟩,
  ⟨3844233,4105821⟩,
  ⟨3844124,4105718⟩,
  ⟨3844014,4105614⟩,
  ⟨3843904,4105511⟩,
  ⟨3843795,4105408⟩,
  ⟨3843685,4105305⟩,
  ⟨3843575,4105201⟩,
  ⟨3843466,4105098⟩
]

theorem screenA175400Block04448_04480 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04448 screenA175400Boundary04480 screenA175400Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4448 screenA175400Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04480_04512 : List CellEndpoint := [
  ⟨3843356,4104995⟩,
  ⟨3843247,4104892⟩,
  ⟨3843137,4104788⟩,
  ⟨3843028,4104685⟩,
  ⟨3842918,4104582⟩,
  ⟨3842809,4104479⟩,
  ⟨3842700,4104376⟩,
  ⟨3842590,4104273⟩,
  ⟨3842481,4104170⟩,
  ⟨3842372,4104067⟩,
  ⟨3842262,4103964⟩,
  ⟨3842153,4103861⟩,
  ⟨3842044,4103758⟩,
  ⟨3841934,4103655⟩,
  ⟨3841825,4103552⟩,
  ⟨3841716,4103449⟩,
  ⟨3841607,4103346⟩,
  ⟨3841498,4103243⟩,
  ⟨3841388,4103141⟩,
  ⟨3841279,4103038⟩,
  ⟨3841170,4102935⟩,
  ⟨3841061,4102832⟩,
  ⟨3840952,4102729⟩,
  ⟨3840843,4102627⟩,
  ⟨3840734,4102524⟩,
  ⟨3840625,4102421⟩,
  ⟨3840516,4102319⟩,
  ⟨3840407,4102216⟩,
  ⟨3840298,4102113⟩,
  ⟨3840189,4102011⟩,
  ⟨3840080,4101908⟩,
  ⟨3839972,4101805⟩
]

theorem screenA175400Block04480_04512 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04480 screenA175400Boundary04512 screenA175400Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4480 screenA175400Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04512_04544 : List CellEndpoint := [
  ⟨3839863,4101703⟩,
  ⟨3839754,4101600⟩,
  ⟨3839645,4101498⟩,
  ⟨3839536,4101395⟩,
  ⟨3839428,4101293⟩,
  ⟨3839319,4101190⟩,
  ⟨3839210,4101088⟩,
  ⟨3839101,4100986⟩,
  ⟨3838993,4100883⟩,
  ⟨3838884,4100781⟩,
  ⟨3838775,4100678⟩,
  ⟨3838667,4100576⟩,
  ⟨3838558,4100474⟩,
  ⟨3838450,4100372⟩,
  ⟨3838341,4100269⟩,
  ⟨3838233,4100167⟩,
  ⟨3838124,4100065⟩,
  ⟨3838016,4099963⟩,
  ⟨3837907,4099860⟩,
  ⟨3837799,4099758⟩,
  ⟨3837690,4099656⟩,
  ⟨3837582,4099554⟩,
  ⟨3837473,4099452⟩,
  ⟨3837365,4099350⟩,
  ⟨3837257,4099248⟩,
  ⟨3837148,4099146⟩,
  ⟨3837040,4099044⟩,
  ⟨3836932,4098942⟩,
  ⟨3836824,4098840⟩,
  ⟨3836715,4098738⟩,
  ⟨3836607,4098636⟩,
  ⟨3836499,4098534⟩
]

theorem screenA175400Block04512_04544 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04512 screenA175400Boundary04544 screenA175400Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4512 screenA175400Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04544_04576 : List CellEndpoint := [
  ⟨3836391,4098432⟩,
  ⟨3836283,4098330⟩,
  ⟨3836175,4098228⟩,
  ⟨3836066,4098126⟩,
  ⟨3835958,4098024⟩,
  ⟨3835850,4097923⟩,
  ⟨3835742,4097821⟩,
  ⟨3835634,4097719⟩,
  ⟨3835526,4097617⟩,
  ⟨3835418,4097516⟩,
  ⟨3835310,4097414⟩,
  ⟨3835202,4097312⟩,
  ⟨3835094,4097211⟩,
  ⟨3834987,4097109⟩,
  ⟨3834879,4097007⟩,
  ⟨3834771,4096906⟩,
  ⟨3834663,4096804⟩,
  ⟨3834555,4096703⟩,
  ⟨3834447,4096601⟩,
  ⟨3834340,4096500⟩,
  ⟨3834232,4096398⟩,
  ⟨3834124,4096297⟩,
  ⟨3834016,4096195⟩,
  ⟨3833909,4096094⟩,
  ⟨3833801,4095992⟩,
  ⟨3833693,4095891⟩,
  ⟨3833586,4095789⟩,
  ⟨3833478,4095688⟩,
  ⟨3833371,4095587⟩,
  ⟨3833263,4095485⟩,
  ⟨3833156,4095384⟩,
  ⟨3833048,4095283⟩
]

theorem screenA175400Block04544_04576 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04544 screenA175400Boundary04576 screenA175400Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4544 screenA175400Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04576_04608 : List CellEndpoint := [
  ⟨3832941,4095182⟩,
  ⟨3832833,4095080⟩,
  ⟨3832726,4094979⟩,
  ⟨3832618,4094878⟩,
  ⟨3832511,4094777⟩,
  ⟨3832403,4094675⟩,
  ⟨3832296,4094574⟩,
  ⟨3832189,4094473⟩,
  ⟨3832081,4094372⟩,
  ⟨3831974,4094271⟩,
  ⟨3831867,4094170⟩,
  ⟨3831759,4094069⟩,
  ⟨3831652,4093968⟩,
  ⟨3831545,4093867⟩,
  ⟨3831438,4093766⟩,
  ⟨3831331,4093665⟩,
  ⟨3831223,4093564⟩,
  ⟨3831116,4093463⟩,
  ⟨3831009,4093362⟩,
  ⟨3830902,4093261⟩,
  ⟨3830795,4093160⟩,
  ⟨3830688,4093060⟩,
  ⟨3830581,4092959⟩,
  ⟨3830474,4092858⟩,
  ⟨3830367,4092757⟩,
  ⟨3830260,4092656⟩,
  ⟨3830153,4092556⟩,
  ⟨3830046,4092455⟩,
  ⟨3829939,4092354⟩,
  ⟨3829832,4092253⟩,
  ⟨3829725,4092153⟩,
  ⟨3829618,4092052⟩
]

theorem screenA175400Block04576_04608 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04576 screenA175400Boundary04608 screenA175400Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 4576 screenA175400Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows04096_04160 : List CellEndpoint := screenA175400Rows04096_04128++screenA175400Rows04128_04160
theorem screenA175400Block04096_04160 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04096 screenA175400Boundary04160 screenA175400Rows04096_04160 :=
  screenA175400Block04096_04128.append screenA175400Block04128_04160

def screenA175400Rows04160_04224 : List CellEndpoint := screenA175400Rows04160_04192++screenA175400Rows04192_04224
theorem screenA175400Block04160_04224 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04160 screenA175400Boundary04224 screenA175400Rows04160_04224 :=
  screenA175400Block04160_04192.append screenA175400Block04192_04224

def screenA175400Rows04096_04224 : List CellEndpoint := screenA175400Rows04096_04160++screenA175400Rows04160_04224
theorem screenA175400Block04096_04224 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04096 screenA175400Boundary04224 screenA175400Rows04096_04224 :=
  screenA175400Block04096_04160.append screenA175400Block04160_04224

def screenA175400Rows04224_04288 : List CellEndpoint := screenA175400Rows04224_04256++screenA175400Rows04256_04288
theorem screenA175400Block04224_04288 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04224 screenA175400Boundary04288 screenA175400Rows04224_04288 :=
  screenA175400Block04224_04256.append screenA175400Block04256_04288

def screenA175400Rows04288_04352 : List CellEndpoint := screenA175400Rows04288_04320++screenA175400Rows04320_04352
theorem screenA175400Block04288_04352 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04288 screenA175400Boundary04352 screenA175400Rows04288_04352 :=
  screenA175400Block04288_04320.append screenA175400Block04320_04352

def screenA175400Rows04224_04352 : List CellEndpoint := screenA175400Rows04224_04288++screenA175400Rows04288_04352
theorem screenA175400Block04224_04352 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04224 screenA175400Boundary04352 screenA175400Rows04224_04352 :=
  screenA175400Block04224_04288.append screenA175400Block04288_04352

def screenA175400Rows04096_04352 : List CellEndpoint := screenA175400Rows04096_04224++screenA175400Rows04224_04352
theorem screenA175400Block04096_04352 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04096 screenA175400Boundary04352 screenA175400Rows04096_04352 :=
  screenA175400Block04096_04224.append screenA175400Block04224_04352

def screenA175400Rows04352_04416 : List CellEndpoint := screenA175400Rows04352_04384++screenA175400Rows04384_04416
theorem screenA175400Block04352_04416 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04352 screenA175400Boundary04416 screenA175400Rows04352_04416 :=
  screenA175400Block04352_04384.append screenA175400Block04384_04416

def screenA175400Rows04416_04480 : List CellEndpoint := screenA175400Rows04416_04448++screenA175400Rows04448_04480
theorem screenA175400Block04416_04480 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04416 screenA175400Boundary04480 screenA175400Rows04416_04480 :=
  screenA175400Block04416_04448.append screenA175400Block04448_04480

def screenA175400Rows04352_04480 : List CellEndpoint := screenA175400Rows04352_04416++screenA175400Rows04416_04480
theorem screenA175400Block04352_04480 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04352 screenA175400Boundary04480 screenA175400Rows04352_04480 :=
  screenA175400Block04352_04416.append screenA175400Block04416_04480

def screenA175400Rows04480_04544 : List CellEndpoint := screenA175400Rows04480_04512++screenA175400Rows04512_04544
theorem screenA175400Block04480_04544 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04480 screenA175400Boundary04544 screenA175400Rows04480_04544 :=
  screenA175400Block04480_04512.append screenA175400Block04512_04544

def screenA175400Rows04544_04608 : List CellEndpoint := screenA175400Rows04544_04576++screenA175400Rows04576_04608
theorem screenA175400Block04544_04608 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04544 screenA175400Boundary04608 screenA175400Rows04544_04608 :=
  screenA175400Block04544_04576.append screenA175400Block04576_04608

def screenA175400Rows04480_04608 : List CellEndpoint := screenA175400Rows04480_04544++screenA175400Rows04544_04608
theorem screenA175400Block04480_04608 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04480 screenA175400Boundary04608 screenA175400Rows04480_04608 :=
  screenA175400Block04480_04544.append screenA175400Block04544_04608

def screenA175400Rows04352_04608 : List CellEndpoint := screenA175400Rows04352_04480++screenA175400Rows04480_04608
theorem screenA175400Block04352_04608 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04352 screenA175400Boundary04608 screenA175400Rows04352_04608 :=
  screenA175400Block04352_04480.append screenA175400Block04480_04608

def screenA175400Rows04096_04608 : List CellEndpoint := screenA175400Rows04096_04352++screenA175400Rows04352_04608
theorem screenA175400Block04096_04608 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04096 screenA175400Boundary04608 screenA175400Rows04096_04608 :=
  screenA175400Block04096_04352.append screenA175400Block04352_04608

end V8.RealModel.ScreenGrid
