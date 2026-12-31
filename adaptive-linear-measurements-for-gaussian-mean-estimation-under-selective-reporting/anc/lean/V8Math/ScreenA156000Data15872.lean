import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows15872_15904 : List CellEndpoint := [
  ⟨3120416,3444805⟩,
  ⟨3120376,3444771⟩,
  ⟨3120337,3444737⟩,
  ⟨3120297,3444703⟩,
  ⟨3120257,3444669⟩,
  ⟨3120218,3444634⟩,
  ⟨3120178,3444600⟩,
  ⟨3120139,3444566⟩,
  ⟨3120099,3444532⟩,
  ⟨3120059,3444498⟩,
  ⟨3120020,3444464⟩,
  ⟨3119980,3444430⟩,
  ⟨3119940,3444396⟩,
  ⟨3119901,3444362⟩,
  ⟨3119861,3444328⟩,
  ⟨3119822,3444294⟩,
  ⟨3119782,3444260⟩,
  ⟨3119742,3444226⟩,
  ⟨3119703,3444192⟩,
  ⟨3119663,3444158⟩,
  ⟨3119623,3444124⟩,
  ⟨3119584,3444090⟩,
  ⟨3119544,3444056⟩,
  ⟨3119505,3444022⟩,
  ⟨3119465,3443988⟩,
  ⟨3119425,3443954⟩,
  ⟨3119386,3443920⟩,
  ⟨3119346,3443886⟩,
  ⟨3119307,3443852⟩,
  ⟨3119267,3443818⟩,
  ⟨3119227,3443784⟩,
  ⟨3119188,3443750⟩
]

theorem screenA156000Block15872_15904 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15872 screenA156000Boundary15904 screenA156000Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15872 screenA156000Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15904_15936 : List CellEndpoint := [
  ⟨3119148,3443716⟩,
  ⟨3119109,3443682⟩,
  ⟨3119069,3443648⟩,
  ⟨3119030,3443614⟩,
  ⟨3118990,3443580⟩,
  ⟨3118950,3443546⟩,
  ⟨3118911,3443512⟩,
  ⟨3118871,3443478⟩,
  ⟨3118832,3443444⟩,
  ⟨3118792,3443410⟩,
  ⟨3118752,3443376⟩,
  ⟨3118713,3443342⟩,
  ⟨3118673,3443308⟩,
  ⟨3118634,3443274⟩,
  ⟨3118594,3443240⟩,
  ⟨3118555,3443206⟩,
  ⟨3118515,3443172⟩,
  ⟨3118476,3443138⟩,
  ⟨3118436,3443104⟩,
  ⟨3118396,3443070⟩,
  ⟨3118357,3443036⟩,
  ⟨3118317,3443002⟩,
  ⟨3118278,3442968⟩,
  ⟨3118238,3442934⟩,
  ⟨3118199,3442900⟩,
  ⟨3118159,3442866⟩,
  ⟨3118120,3442832⟩,
  ⟨3118080,3442798⟩,
  ⟨3118040,3442764⟩,
  ⟨3118001,3442730⟩,
  ⟨3117961,3442696⟩,
  ⟨3117922,3442663⟩
]

theorem screenA156000Block15904_15936 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15904 screenA156000Boundary15936 screenA156000Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15904 screenA156000Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15936_15968 : List CellEndpoint := [
  ⟨3117882,3442629⟩,
  ⟨3117843,3442595⟩,
  ⟨3117803,3442561⟩,
  ⟨3117764,3442527⟩,
  ⟨3117724,3442493⟩,
  ⟨3117685,3442459⟩,
  ⟨3117645,3442425⟩,
  ⟨3117606,3442391⟩,
  ⟨3117566,3442357⟩,
  ⟨3117527,3442323⟩,
  ⟨3117487,3442289⟩,
  ⟨3117448,3442255⟩,
  ⟨3117408,3442221⟩,
  ⟨3117368,3442187⟩,
  ⟨3117329,3442154⟩,
  ⟨3117289,3442120⟩,
  ⟨3117250,3442086⟩,
  ⟨3117210,3442052⟩,
  ⟨3117171,3442018⟩,
  ⟨3117131,3441984⟩,
  ⟨3117092,3441950⟩,
  ⟨3117052,3441916⟩,
  ⟨3117013,3441882⟩,
  ⟨3116973,3441848⟩,
  ⟨3116934,3441814⟩,
  ⟨3116894,3441781⟩,
  ⟨3116855,3441747⟩,
  ⟨3116815,3441713⟩,
  ⟨3116776,3441679⟩,
  ⟨3116736,3441645⟩,
  ⟨3116697,3441611⟩,
  ⟨3116658,3441577⟩
]

theorem screenA156000Block15936_15968 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15936 screenA156000Boundary15968 screenA156000Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15936 screenA156000Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15968_16000 : List CellEndpoint := [
  ⟨3116618,3441543⟩,
  ⟨3116579,3441509⟩,
  ⟨3116539,3441476⟩,
  ⟨3116500,3441442⟩,
  ⟨3116460,3441408⟩,
  ⟨3116421,3441374⟩,
  ⟨3116381,3441340⟩,
  ⟨3116342,3441306⟩,
  ⟨3116302,3441272⟩,
  ⟨3116263,3441238⟩,
  ⟨3116223,3441205⟩,
  ⟨3116184,3441171⟩,
  ⟨3116144,3441137⟩,
  ⟨3116105,3441103⟩,
  ⟨3116066,3441069⟩,
  ⟨3116026,3441035⟩,
  ⟨3115987,3441001⟩,
  ⟨3115947,3440968⟩,
  ⟨3115908,3440934⟩,
  ⟨3115868,3440900⟩,
  ⟨3115829,3440866⟩,
  ⟨3115789,3440832⟩,
  ⟨3115750,3440798⟩,
  ⟨3115711,3440764⟩,
  ⟨3115671,3440731⟩,
  ⟨3115632,3440697⟩,
  ⟨3115592,3440663⟩,
  ⟨3115553,3440629⟩,
  ⟨3115513,3440595⟩,
  ⟨3115474,3440561⟩,
  ⟨3115434,3440528⟩,
  ⟨3115395,3440494⟩
]

theorem screenA156000Block15968_16000 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15968 screenA156000Boundary16000 screenA156000Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15968 screenA156000Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows16000_16032 : List CellEndpoint := [
  ⟨3115356,3440460⟩,
  ⟨3115316,3440426⟩,
  ⟨3115277,3440392⟩,
  ⟨3115237,3440358⟩,
  ⟨3115198,3440325⟩,
  ⟨3115159,3440291⟩,
  ⟨3115119,3440257⟩,
  ⟨3115080,3440223⟩,
  ⟨3115040,3440189⟩,
  ⟨3115001,3440156⟩,
  ⟨3114961,3440122⟩,
  ⟨3114922,3440088⟩,
  ⟨3114883,3440054⟩,
  ⟨3114843,3440020⟩,
  ⟨3114804,3439987⟩,
  ⟨3114764,3439953⟩,
  ⟨3114725,3439919⟩,
  ⟨3114686,3439885⟩,
  ⟨3114646,3439851⟩,
  ⟨3114607,3439818⟩,
  ⟨3114568,3439784⟩,
  ⟨3114528,3439750⟩,
  ⟨3114489,3439716⟩,
  ⟨3114449,3439682⟩,
  ⟨3114410,3439649⟩,
  ⟨3114371,3439615⟩,
  ⟨3114331,3439581⟩,
  ⟨3114292,3439547⟩,
  ⟨3114252,3439513⟩,
  ⟨3114213,3439480⟩,
  ⟨3114174,3439446⟩,
  ⟨3114134,3439412⟩
]

theorem screenA156000Block16000_16032 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16000 screenA156000Boundary16032 screenA156000Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 16000 screenA156000Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows16032_16064 : List CellEndpoint := [
  ⟨3114095,3439378⟩,
  ⟨3114056,3439345⟩,
  ⟨3114016,3439311⟩,
  ⟨3113977,3439277⟩,
  ⟨3113938,3439243⟩,
  ⟨3113898,3439210⟩,
  ⟨3113859,3439176⟩,
  ⟨3113819,3439142⟩,
  ⟨3113780,3439108⟩,
  ⟨3113741,3439075⟩,
  ⟨3113701,3439041⟩,
  ⟨3113662,3439007⟩,
  ⟨3113623,3438973⟩,
  ⟨3113583,3438940⟩,
  ⟨3113544,3438906⟩,
  ⟨3113505,3438872⟩,
  ⟨3113465,3438838⟩,
  ⟨3113426,3438805⟩,
  ⟨3113387,3438771⟩,
  ⟨3113347,3438737⟩,
  ⟨3113308,3438703⟩,
  ⟨3113269,3438670⟩,
  ⟨3113229,3438636⟩,
  ⟨3113190,3438602⟩,
  ⟨3113151,3438568⟩,
  ⟨3113111,3438535⟩,
  ⟨3113072,3438501⟩,
  ⟨3113033,3438467⟩,
  ⟨3112993,3438434⟩,
  ⟨3112954,3438400⟩,
  ⟨3112915,3438366⟩,
  ⟨3112875,3438332⟩
]

theorem screenA156000Block16032_16064 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16032 screenA156000Boundary16064 screenA156000Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 16032 screenA156000Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows16064_16096 : List CellEndpoint := [
  ⟨3112836,3438299⟩,
  ⟨3112797,3438265⟩,
  ⟨3112758,3438231⟩,
  ⟨3112718,3438198⟩,
  ⟨3112679,3438164⟩,
  ⟨3112640,3438130⟩,
  ⟨3112600,3438096⟩,
  ⟨3112561,3438063⟩,
  ⟨3112522,3438029⟩,
  ⟨3112482,3437995⟩,
  ⟨3112443,3437962⟩,
  ⟨3112404,3437928⟩,
  ⟨3112365,3437894⟩,
  ⟨3112325,3437861⟩,
  ⟨3112286,3437827⟩,
  ⟨3112247,3437793⟩,
  ⟨3112207,3437760⟩,
  ⟨3112168,3437726⟩,
  ⟨3112129,3437692⟩,
  ⟨3112090,3437659⟩,
  ⟨3112050,3437625⟩,
  ⟨3112011,3437591⟩,
  ⟨3111972,3437558⟩,
  ⟨3111933,3437524⟩,
  ⟨3111893,3437490⟩,
  ⟨3111854,3437456⟩,
  ⟨3111815,3437423⟩,
  ⟨3111775,3437389⟩,
  ⟨3111736,3437356⟩,
  ⟨3111697,3437322⟩,
  ⟨3111658,3437288⟩,
  ⟨3111618,3437255⟩
]

theorem screenA156000Block16064_16096 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16064 screenA156000Boundary16096 screenA156000Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 16064 screenA156000Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows16096_16128 : List CellEndpoint := [
  ⟨3111579,3437221⟩,
  ⟨3111540,3437187⟩,
  ⟨3111501,3437154⟩,
  ⟨3111461,3437120⟩,
  ⟨3111422,3437086⟩,
  ⟨3111383,3437053⟩,
  ⟨3111344,3437019⟩,
  ⟨3111305,3436985⟩,
  ⟨3111265,3436952⟩,
  ⟨3111226,3436918⟩,
  ⟨3111187,3436884⟩,
  ⟨3111148,3436851⟩,
  ⟨3111108,3436817⟩,
  ⟨3111069,3436784⟩,
  ⟨3111030,3436750⟩,
  ⟨3110991,3436716⟩,
  ⟨3110951,3436683⟩,
  ⟨3110912,3436649⟩,
  ⟨3110873,3436615⟩,
  ⟨3110834,3436582⟩,
  ⟨3110794,3436548⟩,
  ⟨3110755,3436515⟩,
  ⟨3110716,3436481⟩,
  ⟨3110677,3436447⟩,
  ⟨3110638,3436414⟩,
  ⟨3110598,3436380⟩,
  ⟨3110559,3436347⟩,
  ⟨3110520,3436313⟩,
  ⟨3110481,3436279⟩,
  ⟨3110442,3436246⟩,
  ⟨3110402,3436212⟩,
  ⟨3110363,3436179⟩
]

theorem screenA156000Block16096_16128 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16096 screenA156000Boundary16128 screenA156000Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 16096 screenA156000Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows16128_16160 : List CellEndpoint := [
  ⟨3110324,3436145⟩,
  ⟨3110285,3436111⟩,
  ⟨3110245,3436078⟩,
  ⟨3110206,3436044⟩,
  ⟨3110167,3436011⟩,
  ⟨3110128,3435977⟩,
  ⟨3110089,3435943⟩,
  ⟨3110050,3435910⟩,
  ⟨3110010,3435876⟩,
  ⟨3109971,3435843⟩,
  ⟨3109932,3435809⟩,
  ⟨3109893,3435775⟩,
  ⟨3109854,3435742⟩,
  ⟨3109814,3435708⟩,
  ⟨3109775,3435675⟩,
  ⟨3109736,3435641⟩,
  ⟨3109697,3435608⟩,
  ⟨3109658,3435574⟩,
  ⟨3109619,3435540⟩,
  ⟨3109579,3435507⟩,
  ⟨3109540,3435473⟩,
  ⟨3109501,3435440⟩,
  ⟨3109462,3435406⟩,
  ⟨3109423,3435373⟩,
  ⟨3109384,3435339⟩,
  ⟨3109344,3435306⟩,
  ⟨3109305,3435272⟩,
  ⟨3109266,3435238⟩,
  ⟨3109227,3435205⟩,
  ⟨3109188,3435171⟩,
  ⟨3109149,3435138⟩,
  ⟨3109109,3435104⟩
]

theorem screenA156000Block16128_16160 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16128 screenA156000Boundary16160 screenA156000Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 16128 screenA156000Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows16160_16192 : List CellEndpoint := [
  ⟨3109070,3435071⟩,
  ⟨3109031,3435037⟩,
  ⟨3108992,3435004⟩,
  ⟨3108953,3434970⟩,
  ⟨3108914,3434937⟩,
  ⟨3108875,3434903⟩,
  ⟨3108835,3434870⟩,
  ⟨3108796,3434836⟩,
  ⟨3108757,3434803⟩,
  ⟨3108718,3434769⟩,
  ⟨3108679,3434735⟩,
  ⟨3108640,3434702⟩,
  ⟨3108601,3434668⟩,
  ⟨3108562,3434635⟩,
  ⟨3108522,3434601⟩,
  ⟨3108483,3434568⟩,
  ⟨3108444,3434534⟩,
  ⟨3108405,3434501⟩,
  ⟨3108366,3434467⟩,
  ⟨3108327,3434434⟩,
  ⟨3108288,3434400⟩,
  ⟨3108249,3434367⟩,
  ⟨3108209,3434333⟩,
  ⟨3108170,3434300⟩,
  ⟨3108131,3434266⟩,
  ⟨3108092,3434233⟩,
  ⟨3108053,3434199⟩,
  ⟨3108014,3434166⟩,
  ⟨3107975,3434132⟩,
  ⟨3107936,3434099⟩,
  ⟨3107897,3434065⟩,
  ⟨3107858,3434032⟩
]

theorem screenA156000Block16160_16192 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16160 screenA156000Boundary16192 screenA156000Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 16160 screenA156000Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows16192_16224 : List CellEndpoint := [
  ⟨3107818,3433998⟩,
  ⟨3107779,3433965⟩,
  ⟨3107740,3433932⟩,
  ⟨3107701,3433898⟩,
  ⟨3107662,3433865⟩,
  ⟨3107623,3433831⟩,
  ⟨3107584,3433798⟩,
  ⟨3107545,3433764⟩,
  ⟨3107506,3433731⟩,
  ⟨3107467,3433697⟩,
  ⟨3107428,3433664⟩,
  ⟨3107389,3433630⟩,
  ⟨3107350,3433597⟩,
  ⟨3107310,3433563⟩,
  ⟨3107271,3433530⟩,
  ⟨3107232,3433496⟩,
  ⟨3107193,3433463⟩,
  ⟨3107154,3433430⟩,
  ⟨3107115,3433396⟩,
  ⟨3107076,3433363⟩,
  ⟨3107037,3433329⟩,
  ⟨3106998,3433296⟩,
  ⟨3106959,3433262⟩,
  ⟨3106920,3433229⟩,
  ⟨3106881,3433195⟩,
  ⟨3106842,3433162⟩,
  ⟨3106803,3433129⟩,
  ⟨3106764,3433095⟩,
  ⟨3106725,3433062⟩,
  ⟨3106686,3433028⟩,
  ⟨3106647,3432995⟩,
  ⟨3106608,3432961⟩
]

theorem screenA156000Block16192_16224 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16192 screenA156000Boundary16224 screenA156000Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 16192 screenA156000Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows16224_16256 : List CellEndpoint := [
  ⟨3106569,3432928⟩,
  ⟨3106530,3432895⟩,
  ⟨3106490,3432861⟩,
  ⟨3106451,3432828⟩,
  ⟨3106412,3432794⟩,
  ⟨3106373,3432761⟩,
  ⟨3106334,3432727⟩,
  ⟨3106295,3432694⟩,
  ⟨3106256,3432661⟩,
  ⟨3106217,3432627⟩,
  ⟨3106178,3432594⟩,
  ⟨3106139,3432560⟩,
  ⟨3106100,3432527⟩,
  ⟨3106061,3432494⟩,
  ⟨3106022,3432460⟩,
  ⟨3105983,3432427⟩,
  ⟨3105944,3432393⟩,
  ⟨3105905,3432360⟩,
  ⟨3105866,3432327⟩,
  ⟨3105827,3432293⟩,
  ⟨3105788,3432260⟩,
  ⟨3105749,3432226⟩,
  ⟨3105710,3432193⟩,
  ⟨3105671,3432160⟩,
  ⟨3105632,3432126⟩,
  ⟨3105593,3432093⟩,
  ⟨3105554,3432060⟩,
  ⟨3105515,3432026⟩,
  ⟨3105476,3431993⟩,
  ⟨3105437,3431959⟩,
  ⟨3105398,3431926⟩,
  ⟨3105359,3431893⟩
]

theorem screenA156000Block16224_16256 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16224 screenA156000Boundary16256 screenA156000Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 16224 screenA156000Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows16256_16288 : List CellEndpoint := [
  ⟨3105320,3431859⟩,
  ⟨3105281,3431826⟩,
  ⟨3105242,3431793⟩,
  ⟨3105203,3431759⟩,
  ⟨3105164,3431726⟩,
  ⟨3105125,3431693⟩,
  ⟨3105086,3431659⟩,
  ⟨3105048,3431626⟩,
  ⟨3105009,3431592⟩,
  ⟨3104970,3431559⟩,
  ⟨3104931,3431526⟩,
  ⟨3104892,3431492⟩,
  ⟨3104853,3431459⟩,
  ⟨3104814,3431426⟩,
  ⟨3104775,3431392⟩,
  ⟨3104736,3431359⟩,
  ⟨3104697,3431326⟩,
  ⟨3104658,3431292⟩,
  ⟨3104619,3431259⟩,
  ⟨3104580,3431226⟩,
  ⟨3104541,3431192⟩,
  ⟨3104502,3431159⟩,
  ⟨3104463,3431126⟩,
  ⟨3104424,3431092⟩,
  ⟨3104385,3431059⟩,
  ⟨3104346,3431026⟩,
  ⟨3104307,3430992⟩,
  ⟨3104268,3430959⟩,
  ⟨3104229,3430926⟩,
  ⟨3104191,3430892⟩,
  ⟨3104152,3430859⟩,
  ⟨3104113,3430826⟩
]

theorem screenA156000Block16256_16288 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16256 screenA156000Boundary16288 screenA156000Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 16256 screenA156000Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows16288_16320 : List CellEndpoint := [
  ⟨3104074,3430792⟩,
  ⟨3104035,3430759⟩,
  ⟨3103996,3430726⟩,
  ⟨3103957,3430693⟩,
  ⟨3103918,3430659⟩,
  ⟨3103879,3430626⟩,
  ⟨3103840,3430593⟩,
  ⟨3103801,3430559⟩,
  ⟨3103762,3430526⟩,
  ⟨3103723,3430493⟩,
  ⟨3103685,3430459⟩,
  ⟨3103646,3430426⟩,
  ⟨3103607,3430393⟩,
  ⟨3103568,3430360⟩,
  ⟨3103529,3430326⟩,
  ⟨3103490,3430293⟩,
  ⟨3103451,3430260⟩,
  ⟨3103412,3430226⟩,
  ⟨3103373,3430193⟩,
  ⟨3103334,3430160⟩,
  ⟨3103295,3430127⟩,
  ⟨3103257,3430093⟩,
  ⟨3103218,3430060⟩,
  ⟨3103179,3430027⟩,
  ⟨3103140,3429994⟩,
  ⟨3103101,3429960⟩,
  ⟨3103062,3429927⟩,
  ⟨3103023,3429894⟩,
  ⟨3102984,3429860⟩,
  ⟨3102945,3429827⟩,
  ⟨3102907,3429794⟩,
  ⟨3102868,3429761⟩
]

theorem screenA156000Block16288_16320 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16288 screenA156000Boundary16320 screenA156000Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 16288 screenA156000Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows16320_16352 : List CellEndpoint := [
  ⟨3102829,3429727⟩,
  ⟨3102790,3429694⟩,
  ⟨3102751,3429661⟩,
  ⟨3102712,3429628⟩,
  ⟨3102673,3429594⟩,
  ⟨3102635,3429561⟩,
  ⟨3102596,3429528⟩,
  ⟨3102557,3429495⟩,
  ⟨3102518,3429461⟩,
  ⟨3102479,3429428⟩,
  ⟨3102440,3429395⟩,
  ⟨3102401,3429362⟩,
  ⟨3102363,3429329⟩,
  ⟨3102324,3429295⟩,
  ⟨3102285,3429262⟩,
  ⟨3102246,3429229⟩,
  ⟨3102207,3429196⟩,
  ⟨3102168,3429162⟩,
  ⟨3102129,3429129⟩,
  ⟨3102091,3429096⟩,
  ⟨3102052,3429063⟩,
  ⟨3102013,3429029⟩,
  ⟨3101974,3428996⟩,
  ⟨3101935,3428963⟩,
  ⟨3101896,3428930⟩,
  ⟨3101858,3428897⟩,
  ⟨3101819,3428863⟩,
  ⟨3101780,3428830⟩,
  ⟨3101741,3428797⟩,
  ⟨3101702,3428764⟩,
  ⟨3101663,3428731⟩,
  ⟨3101625,3428697⟩
]

theorem screenA156000Block16320_16352 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16320 screenA156000Boundary16352 screenA156000Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 16320 screenA156000Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows16352_16384 : List CellEndpoint := [
  ⟨3101586,3428664⟩,
  ⟨3101547,3428631⟩,
  ⟨3101508,3428598⟩,
  ⟨3101469,3428565⟩,
  ⟨3101431,3428531⟩,
  ⟨3101392,3428498⟩,
  ⟨3101353,3428465⟩,
  ⟨3101314,3428432⟩,
  ⟨3101275,3428399⟩,
  ⟨3101237,3428365⟩,
  ⟨3101198,3428332⟩,
  ⟨3101159,3428299⟩,
  ⟨3101120,3428266⟩,
  ⟨3101081,3428233⟩,
  ⟨3101043,3428200⟩,
  ⟨3101004,3428166⟩,
  ⟨3100965,3428133⟩,
  ⟨3100926,3428100⟩,
  ⟨3100887,3428067⟩,
  ⟨3100849,3428034⟩,
  ⟨3100810,3428001⟩,
  ⟨3100771,3427967⟩,
  ⟨3100732,3427934⟩,
  ⟨3100693,3427901⟩,
  ⟨3100655,3427868⟩,
  ⟨3100616,3427835⟩,
  ⟨3100577,3427802⟩,
  ⟨3100538,3427768⟩,
  ⟨3100500,3427735⟩,
  ⟨3100461,3427702⟩,
  ⟨3100422,3427669⟩,
  ⟨3100383,3427636⟩
]

theorem screenA156000Block16352_16384 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16352 screenA156000Boundary16384 screenA156000Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 16352 screenA156000Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15872_15936 : List CellEndpoint := screenA156000Rows15872_15904++screenA156000Rows15904_15936
theorem screenA156000Block15872_15936 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15872 screenA156000Boundary15936 screenA156000Rows15872_15936 :=
  screenA156000Block15872_15904.append screenA156000Block15904_15936

def screenA156000Rows15936_16000 : List CellEndpoint := screenA156000Rows15936_15968++screenA156000Rows15968_16000
theorem screenA156000Block15936_16000 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15936 screenA156000Boundary16000 screenA156000Rows15936_16000 :=
  screenA156000Block15936_15968.append screenA156000Block15968_16000

def screenA156000Rows15872_16000 : List CellEndpoint := screenA156000Rows15872_15936++screenA156000Rows15936_16000
theorem screenA156000Block15872_16000 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15872 screenA156000Boundary16000 screenA156000Rows15872_16000 :=
  screenA156000Block15872_15936.append screenA156000Block15936_16000

def screenA156000Rows16000_16064 : List CellEndpoint := screenA156000Rows16000_16032++screenA156000Rows16032_16064
theorem screenA156000Block16000_16064 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16000 screenA156000Boundary16064 screenA156000Rows16000_16064 :=
  screenA156000Block16000_16032.append screenA156000Block16032_16064

def screenA156000Rows16064_16128 : List CellEndpoint := screenA156000Rows16064_16096++screenA156000Rows16096_16128
theorem screenA156000Block16064_16128 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16064 screenA156000Boundary16128 screenA156000Rows16064_16128 :=
  screenA156000Block16064_16096.append screenA156000Block16096_16128

def screenA156000Rows16000_16128 : List CellEndpoint := screenA156000Rows16000_16064++screenA156000Rows16064_16128
theorem screenA156000Block16000_16128 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16000 screenA156000Boundary16128 screenA156000Rows16000_16128 :=
  screenA156000Block16000_16064.append screenA156000Block16064_16128

def screenA156000Rows15872_16128 : List CellEndpoint := screenA156000Rows15872_16000++screenA156000Rows16000_16128
theorem screenA156000Block15872_16128 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15872 screenA156000Boundary16128 screenA156000Rows15872_16128 :=
  screenA156000Block15872_16000.append screenA156000Block16000_16128

def screenA156000Rows16128_16192 : List CellEndpoint := screenA156000Rows16128_16160++screenA156000Rows16160_16192
theorem screenA156000Block16128_16192 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16128 screenA156000Boundary16192 screenA156000Rows16128_16192 :=
  screenA156000Block16128_16160.append screenA156000Block16160_16192

def screenA156000Rows16192_16256 : List CellEndpoint := screenA156000Rows16192_16224++screenA156000Rows16224_16256
theorem screenA156000Block16192_16256 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16192 screenA156000Boundary16256 screenA156000Rows16192_16256 :=
  screenA156000Block16192_16224.append screenA156000Block16224_16256

def screenA156000Rows16128_16256 : List CellEndpoint := screenA156000Rows16128_16192++screenA156000Rows16192_16256
theorem screenA156000Block16128_16256 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16128 screenA156000Boundary16256 screenA156000Rows16128_16256 :=
  screenA156000Block16128_16192.append screenA156000Block16192_16256

def screenA156000Rows16256_16320 : List CellEndpoint := screenA156000Rows16256_16288++screenA156000Rows16288_16320
theorem screenA156000Block16256_16320 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16256 screenA156000Boundary16320 screenA156000Rows16256_16320 :=
  screenA156000Block16256_16288.append screenA156000Block16288_16320

def screenA156000Rows16320_16384 : List CellEndpoint := screenA156000Rows16320_16352++screenA156000Rows16352_16384
theorem screenA156000Block16320_16384 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16320 screenA156000Boundary16384 screenA156000Rows16320_16384 :=
  screenA156000Block16320_16352.append screenA156000Block16352_16384

def screenA156000Rows16256_16384 : List CellEndpoint := screenA156000Rows16256_16320++screenA156000Rows16320_16384
theorem screenA156000Block16256_16384 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16256 screenA156000Boundary16384 screenA156000Rows16256_16384 :=
  screenA156000Block16256_16320.append screenA156000Block16320_16384

def screenA156000Rows16128_16384 : List CellEndpoint := screenA156000Rows16128_16256++screenA156000Rows16256_16384
theorem screenA156000Block16128_16384 : GridCertificateBlock screenA156000Parameters screenA156000Boundary16128 screenA156000Boundary16384 screenA156000Rows16128_16384 :=
  screenA156000Block16128_16256.append screenA156000Block16256_16384

def screenA156000Rows15872_16384 : List CellEndpoint := screenA156000Rows15872_16128++screenA156000Rows16128_16384
theorem screenA156000Block15872_16384 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15872 screenA156000Boundary16384 screenA156000Rows15872_16384 :=
  screenA156000Block15872_16128.append screenA156000Block16128_16384

end V8.RealModel.ScreenGrid
