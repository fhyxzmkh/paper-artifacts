import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows07168_07200 : List CellEndpoint := [
  ⟨3574720,3853263⟩,
  ⟨3574647,3853195⟩,
  ⟨3574574,3853126⟩,
  ⟨3574500,3853058⟩,
  ⟨3574427,3852990⟩,
  ⟨3574353,3852922⟩,
  ⟨3574280,3852853⟩,
  ⟨3574206,3852785⟩,
  ⟨3574133,3852717⟩,
  ⟨3574060,3852649⟩,
  ⟨3573986,3852581⟩,
  ⟨3573913,3852512⟩,
  ⟨3573840,3852444⟩,
  ⟨3573766,3852376⟩,
  ⟨3573693,3852308⟩,
  ⟨3573619,3852240⟩,
  ⟨3573546,3852172⟩,
  ⟨3573473,3852103⟩,
  ⟨3573400,3852035⟩,
  ⟨3573326,3851967⟩,
  ⟨3573253,3851899⟩,
  ⟨3573180,3851831⟩,
  ⟨3573106,3851763⟩,
  ⟨3573033,3851695⟩,
  ⟨3572960,3851627⟩,
  ⟨3572887,3851558⟩,
  ⟨3572813,3851490⟩,
  ⟨3572740,3851422⟩,
  ⟨3572667,3851354⟩,
  ⟨3572594,3851286⟩,
  ⟨3572520,3851218⟩,
  ⟨3572447,3851150⟩
]

theorem screenA156000Block07168_07200 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07168 screenA156000Boundary07200 screenA156000Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7168 screenA156000Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07200_07232 : List CellEndpoint := [
  ⟨3572374,3851082⟩,
  ⟨3572301,3851014⟩,
  ⟨3572228,3850946⟩,
  ⟨3572154,3850878⟩,
  ⟨3572081,3850810⟩,
  ⟨3572008,3850742⟩,
  ⟨3571935,3850674⟩,
  ⟨3571862,3850606⟩,
  ⟨3571789,3850538⟩,
  ⟨3571716,3850470⟩,
  ⟨3571643,3850402⟩,
  ⟨3571569,3850334⟩,
  ⟨3571496,3850267⟩,
  ⟨3571423,3850199⟩,
  ⟨3571350,3850131⟩,
  ⟨3571277,3850063⟩,
  ⟨3571204,3849995⟩,
  ⟨3571131,3849927⟩,
  ⟨3571058,3849859⟩,
  ⟨3570985,3849791⟩,
  ⟨3570912,3849723⟩,
  ⟨3570839,3849656⟩,
  ⟨3570766,3849588⟩,
  ⟨3570693,3849520⟩,
  ⟨3570620,3849452⟩,
  ⟨3570547,3849384⟩,
  ⟨3570474,3849316⟩,
  ⟨3570401,3849249⟩,
  ⟨3570328,3849181⟩,
  ⟨3570255,3849113⟩,
  ⟨3570182,3849045⟩,
  ⟨3570109,3848978⟩
]

theorem screenA156000Block07200_07232 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07200 screenA156000Boundary07232 screenA156000Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7200 screenA156000Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07232_07264 : List CellEndpoint := [
  ⟨3570036,3848910⟩,
  ⟨3569963,3848842⟩,
  ⟨3569890,3848774⟩,
  ⟨3569818,3848707⟩,
  ⟨3569745,3848639⟩,
  ⟨3569672,3848571⟩,
  ⟨3569599,3848503⟩,
  ⟨3569526,3848436⟩,
  ⟨3569453,3848368⟩,
  ⟨3569380,3848300⟩,
  ⟨3569308,3848233⟩,
  ⟨3569235,3848165⟩,
  ⟨3569162,3848097⟩,
  ⟨3569089,3848030⟩,
  ⟨3569016,3847962⟩,
  ⟨3568943,3847894⟩,
  ⟨3568871,3847827⟩,
  ⟨3568798,3847759⟩,
  ⟨3568725,3847692⟩,
  ⟨3568652,3847624⟩,
  ⟨3568580,3847556⟩,
  ⟨3568507,3847489⟩,
  ⟨3568434,3847421⟩,
  ⟨3568361,3847354⟩,
  ⟨3568289,3847286⟩,
  ⟨3568216,3847219⟩,
  ⟨3568143,3847151⟩,
  ⟨3568071,3847084⟩,
  ⟨3567998,3847016⟩,
  ⟨3567925,3846948⟩,
  ⟨3567853,3846881⟩,
  ⟨3567780,3846813⟩
]

theorem screenA156000Block07232_07264 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07232 screenA156000Boundary07264 screenA156000Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7232 screenA156000Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07264_07296 : List CellEndpoint := [
  ⟨3567707,3846746⟩,
  ⟨3567635,3846679⟩,
  ⟨3567562,3846611⟩,
  ⟨3567489,3846544⟩,
  ⟨3567417,3846476⟩,
  ⟨3567344,3846409⟩,
  ⟨3567272,3846341⟩,
  ⟨3567199,3846274⟩,
  ⟨3567126,3846206⟩,
  ⟨3567054,3846139⟩,
  ⟨3566981,3846072⟩,
  ⟨3566909,3846004⟩,
  ⟨3566836,3845937⟩,
  ⟨3566764,3845869⟩,
  ⟨3566691,3845802⟩,
  ⟨3566619,3845735⟩,
  ⟨3566546,3845667⟩,
  ⟨3566473,3845600⟩,
  ⟨3566401,3845533⟩,
  ⟨3566329,3845465⟩,
  ⟨3566256,3845398⟩,
  ⟨3566184,3845331⟩,
  ⟨3566111,3845263⟩,
  ⟨3566039,3845196⟩,
  ⟨3565966,3845129⟩,
  ⟨3565894,3845061⟩,
  ⟨3565821,3844994⟩,
  ⟨3565749,3844927⟩,
  ⟨3565676,3844860⟩,
  ⟨3565604,3844792⟩,
  ⟨3565532,3844725⟩,
  ⟨3565459,3844658⟩
]

theorem screenA156000Block07264_07296 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07264 screenA156000Boundary07296 screenA156000Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7264 screenA156000Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07296_07328 : List CellEndpoint := [
  ⟨3565387,3844591⟩,
  ⟨3565315,3844523⟩,
  ⟨3565242,3844456⟩,
  ⟨3565170,3844389⟩,
  ⟨3565097,3844322⟩,
  ⟨3565025,3844255⟩,
  ⟨3564953,3844187⟩,
  ⟨3564880,3844120⟩,
  ⟨3564808,3844053⟩,
  ⟨3564736,3843986⟩,
  ⟨3564664,3843919⟩,
  ⟨3564591,3843852⟩,
  ⟨3564519,3843784⟩,
  ⟨3564447,3843717⟩,
  ⟨3564374,3843650⟩,
  ⟨3564302,3843583⟩,
  ⟨3564230,3843516⟩,
  ⟨3564158,3843449⟩,
  ⟨3564085,3843382⟩,
  ⟨3564013,3843315⟩,
  ⟨3563941,3843248⟩,
  ⟨3563869,3843181⟩,
  ⟨3563796,3843114⟩,
  ⟨3563724,3843047⟩,
  ⟨3563652,3842980⟩,
  ⟨3563580,3842912⟩,
  ⟨3563508,3842845⟩,
  ⟨3563436,3842778⟩,
  ⟨3563363,3842711⟩,
  ⟨3563291,3842644⟩,
  ⟨3563219,3842577⟩,
  ⟨3563147,3842511⟩
]

theorem screenA156000Block07296_07328 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07296 screenA156000Boundary07328 screenA156000Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7296 screenA156000Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07328_07360 : List CellEndpoint := [
  ⟨3563075,3842444⟩,
  ⟨3563003,3842377⟩,
  ⟨3562931,3842310⟩,
  ⟨3562859,3842243⟩,
  ⟨3562786,3842176⟩,
  ⟨3562714,3842109⟩,
  ⟨3562642,3842042⟩,
  ⟨3562570,3841975⟩,
  ⟨3562498,3841908⟩,
  ⟨3562426,3841841⟩,
  ⟨3562354,3841774⟩,
  ⟨3562282,3841707⟩,
  ⟨3562210,3841641⟩,
  ⟨3562138,3841574⟩,
  ⟨3562066,3841507⟩,
  ⟨3561994,3841440⟩,
  ⟨3561922,3841373⟩,
  ⟨3561850,3841306⟩,
  ⟨3561778,3841239⟩,
  ⟨3561706,3841173⟩,
  ⟨3561634,3841106⟩,
  ⟨3561562,3841039⟩,
  ⟨3561490,3840972⟩,
  ⟨3561418,3840905⟩,
  ⟨3561346,3840839⟩,
  ⟨3561275,3840772⟩,
  ⟨3561203,3840705⟩,
  ⟨3561131,3840638⟩,
  ⟨3561059,3840572⟩,
  ⟨3560987,3840505⟩,
  ⟨3560915,3840438⟩,
  ⟨3560843,3840371⟩
]

theorem screenA156000Block07328_07360 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07328 screenA156000Boundary07360 screenA156000Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7328 screenA156000Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07360_07392 : List CellEndpoint := [
  ⟨3560771,3840305⟩,
  ⟨3560700,3840238⟩,
  ⟨3560628,3840171⟩,
  ⟨3560556,3840105⟩,
  ⟨3560484,3840038⟩,
  ⟨3560412,3839971⟩,
  ⟨3560340,3839905⟩,
  ⟨3560269,3839838⟩,
  ⟨3560197,3839771⟩,
  ⟨3560125,3839705⟩,
  ⟨3560053,3839638⟩,
  ⟨3559982,3839571⟩,
  ⟨3559910,3839505⟩,
  ⟨3559838,3839438⟩,
  ⟨3559766,3839372⟩,
  ⟨3559695,3839305⟩,
  ⟨3559623,3839238⟩,
  ⟨3559551,3839172⟩,
  ⟨3559479,3839105⟩,
  ⟨3559408,3839039⟩,
  ⟨3559336,3838972⟩,
  ⟨3559264,3838906⟩,
  ⟨3559193,3838839⟩,
  ⟨3559121,3838773⟩,
  ⟨3559049,3838706⟩,
  ⟨3558978,3838640⟩,
  ⟨3558906,3838573⟩,
  ⟨3558834,3838507⟩,
  ⟨3558763,3838440⟩,
  ⟨3558691,3838374⟩,
  ⟨3558620,3838307⟩,
  ⟨3558548,3838241⟩
]

theorem screenA156000Block07360_07392 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07360 screenA156000Boundary07392 screenA156000Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7360 screenA156000Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07392_07424 : List CellEndpoint := [
  ⟨3558476,3838174⟩,
  ⟨3558405,3838108⟩,
  ⟨3558333,3838041⟩,
  ⟨3558262,3837975⟩,
  ⟨3558190,3837909⟩,
  ⟨3558118,3837842⟩,
  ⟨3558047,3837776⟩,
  ⟨3557975,3837709⟩,
  ⟨3557904,3837643⟩,
  ⟨3557832,3837577⟩,
  ⟨3557761,3837510⟩,
  ⟨3557689,3837444⟩,
  ⟨3557618,3837377⟩,
  ⟨3557546,3837311⟩,
  ⟨3557475,3837245⟩,
  ⟨3557403,3837178⟩,
  ⟨3557332,3837112⟩,
  ⟨3557260,3837046⟩,
  ⟨3557189,3836979⟩,
  ⟨3557117,3836913⟩,
  ⟨3557046,3836847⟩,
  ⟨3556975,3836781⟩,
  ⟨3556903,3836714⟩,
  ⟨3556832,3836648⟩,
  ⟨3556760,3836582⟩,
  ⟨3556689,3836515⟩,
  ⟨3556618,3836449⟩,
  ⟨3556546,3836383⟩,
  ⟨3556475,3836317⟩,
  ⟨3556403,3836250⟩,
  ⟨3556332,3836184⟩,
  ⟨3556261,3836118⟩
]

theorem screenA156000Block07392_07424 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07392 screenA156000Boundary07424 screenA156000Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7392 screenA156000Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07424_07456 : List CellEndpoint := [
  ⟨3556189,3836052⟩,
  ⟨3556118,3835986⟩,
  ⟨3556047,3835919⟩,
  ⟨3555975,3835853⟩,
  ⟨3555904,3835787⟩,
  ⟨3555833,3835721⟩,
  ⟨3555762,3835655⟩,
  ⟨3555690,3835589⟩,
  ⟨3555619,3835523⟩,
  ⟨3555548,3835456⟩,
  ⟨3555476,3835390⟩,
  ⟨3555405,3835324⟩,
  ⟨3555334,3835258⟩,
  ⟨3555263,3835192⟩,
  ⟨3555192,3835126⟩,
  ⟨3555120,3835060⟩,
  ⟨3555049,3834994⟩,
  ⟨3554978,3834928⟩,
  ⟨3554907,3834862⟩,
  ⟨3554835,3834796⟩,
  ⟨3554764,3834729⟩,
  ⟨3554693,3834663⟩,
  ⟨3554622,3834597⟩,
  ⟨3554551,3834531⟩,
  ⟨3554480,3834465⟩,
  ⟨3554409,3834399⟩,
  ⟨3554337,3834333⟩,
  ⟨3554266,3834267⟩,
  ⟨3554195,3834201⟩,
  ⟨3554124,3834135⟩,
  ⟨3554053,3834069⟩,
  ⟨3553982,3834004⟩
]

theorem screenA156000Block07424_07456 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07424 screenA156000Boundary07456 screenA156000Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7424 screenA156000Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07456_07488 : List CellEndpoint := [
  ⟨3553911,3833938⟩,
  ⟨3553840,3833872⟩,
  ⟨3553769,3833806⟩,
  ⟨3553698,3833740⟩,
  ⟨3553627,3833674⟩,
  ⟨3553556,3833608⟩,
  ⟨3553485,3833542⟩,
  ⟨3553413,3833476⟩,
  ⟨3553342,3833410⟩,
  ⟨3553271,3833344⟩,
  ⟨3553200,3833278⟩,
  ⟨3553129,3833213⟩,
  ⟨3553059,3833147⟩,
  ⟨3552988,3833081⟩,
  ⟨3552917,3833015⟩,
  ⟨3552846,3832949⟩,
  ⟨3552775,3832883⟩,
  ⟨3552704,3832818⟩,
  ⟨3552633,3832752⟩,
  ⟨3552562,3832686⟩,
  ⟨3552491,3832620⟩,
  ⟨3552420,3832554⟩,
  ⟨3552349,3832489⟩,
  ⟨3552278,3832423⟩,
  ⟨3552207,3832357⟩,
  ⟨3552136,3832291⟩,
  ⟨3552066,3832226⟩,
  ⟨3551995,3832160⟩,
  ⟨3551924,3832094⟩,
  ⟨3551853,3832028⟩,
  ⟨3551782,3831963⟩,
  ⟨3551711,3831897⟩
]

theorem screenA156000Block07456_07488 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07456 screenA156000Boundary07488 screenA156000Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7456 screenA156000Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07488_07520 : List CellEndpoint := [
  ⟨3551640,3831831⟩,
  ⟨3551570,3831766⟩,
  ⟨3551499,3831700⟩,
  ⟨3551428,3831634⟩,
  ⟨3551357,3831569⟩,
  ⟨3551286,3831503⟩,
  ⟨3551216,3831437⟩,
  ⟨3551145,3831372⟩,
  ⟨3551074,3831306⟩,
  ⟨3551003,3831240⟩,
  ⟨3550933,3831175⟩,
  ⟨3550862,3831109⟩,
  ⟨3550791,3831043⟩,
  ⟨3550720,3830978⟩,
  ⟨3550650,3830912⟩,
  ⟨3550579,3830847⟩,
  ⟨3550508,3830781⟩,
  ⟨3550437,3830716⟩,
  ⟨3550367,3830650⟩,
  ⟨3550296,3830584⟩,
  ⟨3550225,3830519⟩,
  ⟨3550155,3830453⟩,
  ⟨3550084,3830388⟩,
  ⟨3550013,3830322⟩,
  ⟨3549943,3830257⟩,
  ⟨3549872,3830191⟩,
  ⟨3549802,3830126⟩,
  ⟨3549731,3830060⟩,
  ⟨3549660,3829995⟩,
  ⟨3549590,3829929⟩,
  ⟨3549519,3829864⟩,
  ⟨3549448,3829798⟩
]

theorem screenA156000Block07488_07520 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07488 screenA156000Boundary07520 screenA156000Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7488 screenA156000Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07520_07552 : List CellEndpoint := [
  ⟨3549378,3829733⟩,
  ⟨3549307,3829667⟩,
  ⟨3549237,3829602⟩,
  ⟨3549166,3829537⟩,
  ⟨3549096,3829471⟩,
  ⟨3549025,3829406⟩,
  ⟨3548955,3829340⟩,
  ⟨3548884,3829275⟩,
  ⟨3548814,3829210⟩,
  ⟨3548743,3829144⟩,
  ⟨3548673,3829079⟩,
  ⟨3548602,3829013⟩,
  ⟨3548532,3828948⟩,
  ⟨3548461,3828883⟩,
  ⟨3548391,3828817⟩,
  ⟨3548320,3828752⟩,
  ⟨3548250,3828687⟩,
  ⟨3548179,3828621⟩,
  ⟨3548109,3828556⟩,
  ⟨3548038,3828491⟩,
  ⟨3547968,3828425⟩,
  ⟨3547898,3828360⟩,
  ⟨3547827,3828295⟩,
  ⟨3547757,3828230⟩,
  ⟨3547686,3828164⟩,
  ⟨3547616,3828099⟩,
  ⟨3547546,3828034⟩,
  ⟨3547475,3827969⟩,
  ⟨3547405,3827903⟩,
  ⟨3547335,3827838⟩,
  ⟨3547264,3827773⟩,
  ⟨3547194,3827708⟩
]

theorem screenA156000Block07520_07552 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07520 screenA156000Boundary07552 screenA156000Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7520 screenA156000Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07552_07584 : List CellEndpoint := [
  ⟨3547124,3827642⟩,
  ⟨3547053,3827577⟩,
  ⟨3546983,3827512⟩,
  ⟨3546913,3827447⟩,
  ⟨3546842,3827382⟩,
  ⟨3546772,3827317⟩,
  ⟨3546702,3827251⟩,
  ⟨3546632,3827186⟩,
  ⟨3546561,3827121⟩,
  ⟨3546491,3827056⟩,
  ⟨3546421,3826991⟩,
  ⟨3546350,3826926⟩,
  ⟨3546280,3826861⟩,
  ⟨3546210,3826795⟩,
  ⟨3546140,3826730⟩,
  ⟨3546070,3826665⟩,
  ⟨3545999,3826600⟩,
  ⟨3545929,3826535⟩,
  ⟨3545859,3826470⟩,
  ⟨3545789,3826405⟩,
  ⟨3545719,3826340⟩,
  ⟨3545649,3826275⟩,
  ⟨3545578,3826210⟩,
  ⟨3545508,3826145⟩,
  ⟨3545438,3826080⟩,
  ⟨3545368,3826015⟩,
  ⟨3545298,3825950⟩,
  ⟨3545228,3825885⟩,
  ⟨3545158,3825820⟩,
  ⟨3545088,3825755⟩,
  ⟨3545017,3825690⟩,
  ⟨3544947,3825625⟩
]

theorem screenA156000Block07552_07584 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07552 screenA156000Boundary07584 screenA156000Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7552 screenA156000Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07584_07616 : List CellEndpoint := [
  ⟨3544877,3825560⟩,
  ⟨3544807,3825495⟩,
  ⟨3544737,3825430⟩,
  ⟨3544667,3825365⟩,
  ⟨3544597,3825300⟩,
  ⟨3544527,3825235⟩,
  ⟨3544457,3825170⟩,
  ⟨3544387,3825105⟩,
  ⟨3544317,3825040⟩,
  ⟨3544247,3824976⟩,
  ⟨3544177,3824911⟩,
  ⟨3544107,3824846⟩,
  ⟨3544037,3824781⟩,
  ⟨3543967,3824716⟩,
  ⟨3543897,3824651⟩,
  ⟨3543827,3824586⟩,
  ⟨3543757,3824521⟩,
  ⟨3543687,3824457⟩,
  ⟨3543617,3824392⟩,
  ⟨3543547,3824327⟩,
  ⟨3543477,3824262⟩,
  ⟨3543407,3824197⟩,
  ⟨3543337,3824133⟩,
  ⟨3543267,3824068⟩,
  ⟨3543197,3824003⟩,
  ⟨3543128,3823938⟩,
  ⟨3543058,3823873⟩,
  ⟨3542988,3823809⟩,
  ⟨3542918,3823744⟩,
  ⟨3542848,3823679⟩,
  ⟨3542778,3823614⟩,
  ⟨3542708,3823550⟩
]

theorem screenA156000Block07584_07616 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07584 screenA156000Boundary07616 screenA156000Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7584 screenA156000Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07616_07648 : List CellEndpoint := [
  ⟨3542638,3823485⟩,
  ⟨3542569,3823420⟩,
  ⟨3542499,3823356⟩,
  ⟨3542429,3823291⟩,
  ⟨3542359,3823226⟩,
  ⟨3542289,3823161⟩,
  ⟨3542220,3823097⟩,
  ⟨3542150,3823032⟩,
  ⟨3542080,3822967⟩,
  ⟨3542010,3822903⟩,
  ⟨3541941,3822838⟩,
  ⟨3541871,3822774⟩,
  ⟨3541801,3822709⟩,
  ⟨3541731,3822644⟩,
  ⟨3541662,3822580⟩,
  ⟨3541592,3822515⟩,
  ⟨3541522,3822450⟩,
  ⟨3541452,3822386⟩,
  ⟨3541383,3822321⟩,
  ⟨3541313,3822257⟩,
  ⟨3541243,3822192⟩,
  ⟨3541174,3822128⟩,
  ⟨3541104,3822063⟩,
  ⟨3541034,3821998⟩,
  ⟨3540965,3821934⟩,
  ⟨3540895,3821869⟩,
  ⟨3540825,3821805⟩,
  ⟨3540756,3821740⟩,
  ⟨3540686,3821676⟩,
  ⟨3540617,3821611⟩,
  ⟨3540547,3821547⟩,
  ⟨3540477,3821482⟩
]

theorem screenA156000Block07616_07648 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07616 screenA156000Boundary07648 screenA156000Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7616 screenA156000Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07648_07680 : List CellEndpoint := [
  ⟨3540408,3821418⟩,
  ⟨3540338,3821353⟩,
  ⟨3540269,3821289⟩,
  ⟨3540199,3821224⟩,
  ⟨3540129,3821160⟩,
  ⟨3540060,3821096⟩,
  ⟨3539990,3821031⟩,
  ⟨3539921,3820967⟩,
  ⟨3539851,3820902⟩,
  ⟨3539782,3820838⟩,
  ⟨3539712,3820773⟩,
  ⟨3539643,3820709⟩,
  ⟨3539573,3820645⟩,
  ⟨3539504,3820580⟩,
  ⟨3539434,3820516⟩,
  ⟨3539365,3820451⟩,
  ⟨3539295,3820387⟩,
  ⟨3539226,3820323⟩,
  ⟨3539156,3820258⟩,
  ⟨3539087,3820194⟩,
  ⟨3539018,3820130⟩,
  ⟨3538948,3820065⟩,
  ⟨3538879,3820001⟩,
  ⟨3538809,3819937⟩,
  ⟨3538740,3819872⟩,
  ⟨3538671,3819808⟩,
  ⟨3538601,3819744⟩,
  ⟨3538532,3819680⟩,
  ⟨3538462,3819615⟩,
  ⟨3538393,3819551⟩,
  ⟨3538324,3819487⟩,
  ⟨3538254,3819423⟩
]

theorem screenA156000Block07648_07680 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07648 screenA156000Boundary07680 screenA156000Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 7648 screenA156000Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows07168_07232 : List CellEndpoint := screenA156000Rows07168_07200++screenA156000Rows07200_07232
theorem screenA156000Block07168_07232 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07168 screenA156000Boundary07232 screenA156000Rows07168_07232 :=
  screenA156000Block07168_07200.append screenA156000Block07200_07232

def screenA156000Rows07232_07296 : List CellEndpoint := screenA156000Rows07232_07264++screenA156000Rows07264_07296
theorem screenA156000Block07232_07296 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07232 screenA156000Boundary07296 screenA156000Rows07232_07296 :=
  screenA156000Block07232_07264.append screenA156000Block07264_07296

def screenA156000Rows07168_07296 : List CellEndpoint := screenA156000Rows07168_07232++screenA156000Rows07232_07296
theorem screenA156000Block07168_07296 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07168 screenA156000Boundary07296 screenA156000Rows07168_07296 :=
  screenA156000Block07168_07232.append screenA156000Block07232_07296

def screenA156000Rows07296_07360 : List CellEndpoint := screenA156000Rows07296_07328++screenA156000Rows07328_07360
theorem screenA156000Block07296_07360 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07296 screenA156000Boundary07360 screenA156000Rows07296_07360 :=
  screenA156000Block07296_07328.append screenA156000Block07328_07360

def screenA156000Rows07360_07424 : List CellEndpoint := screenA156000Rows07360_07392++screenA156000Rows07392_07424
theorem screenA156000Block07360_07424 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07360 screenA156000Boundary07424 screenA156000Rows07360_07424 :=
  screenA156000Block07360_07392.append screenA156000Block07392_07424

def screenA156000Rows07296_07424 : List CellEndpoint := screenA156000Rows07296_07360++screenA156000Rows07360_07424
theorem screenA156000Block07296_07424 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07296 screenA156000Boundary07424 screenA156000Rows07296_07424 :=
  screenA156000Block07296_07360.append screenA156000Block07360_07424

def screenA156000Rows07168_07424 : List CellEndpoint := screenA156000Rows07168_07296++screenA156000Rows07296_07424
theorem screenA156000Block07168_07424 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07168 screenA156000Boundary07424 screenA156000Rows07168_07424 :=
  screenA156000Block07168_07296.append screenA156000Block07296_07424

def screenA156000Rows07424_07488 : List CellEndpoint := screenA156000Rows07424_07456++screenA156000Rows07456_07488
theorem screenA156000Block07424_07488 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07424 screenA156000Boundary07488 screenA156000Rows07424_07488 :=
  screenA156000Block07424_07456.append screenA156000Block07456_07488

def screenA156000Rows07488_07552 : List CellEndpoint := screenA156000Rows07488_07520++screenA156000Rows07520_07552
theorem screenA156000Block07488_07552 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07488 screenA156000Boundary07552 screenA156000Rows07488_07552 :=
  screenA156000Block07488_07520.append screenA156000Block07520_07552

def screenA156000Rows07424_07552 : List CellEndpoint := screenA156000Rows07424_07488++screenA156000Rows07488_07552
theorem screenA156000Block07424_07552 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07424 screenA156000Boundary07552 screenA156000Rows07424_07552 :=
  screenA156000Block07424_07488.append screenA156000Block07488_07552

def screenA156000Rows07552_07616 : List CellEndpoint := screenA156000Rows07552_07584++screenA156000Rows07584_07616
theorem screenA156000Block07552_07616 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07552 screenA156000Boundary07616 screenA156000Rows07552_07616 :=
  screenA156000Block07552_07584.append screenA156000Block07584_07616

def screenA156000Rows07616_07680 : List CellEndpoint := screenA156000Rows07616_07648++screenA156000Rows07648_07680
theorem screenA156000Block07616_07680 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07616 screenA156000Boundary07680 screenA156000Rows07616_07680 :=
  screenA156000Block07616_07648.append screenA156000Block07648_07680

def screenA156000Rows07552_07680 : List CellEndpoint := screenA156000Rows07552_07616++screenA156000Rows07616_07680
theorem screenA156000Block07552_07680 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07552 screenA156000Boundary07680 screenA156000Rows07552_07680 :=
  screenA156000Block07552_07616.append screenA156000Block07616_07680

def screenA156000Rows07424_07680 : List CellEndpoint := screenA156000Rows07424_07552++screenA156000Rows07552_07680
theorem screenA156000Block07424_07680 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07424 screenA156000Boundary07680 screenA156000Rows07424_07680 :=
  screenA156000Block07424_07552.append screenA156000Block07552_07680

def screenA156000Rows07168_07680 : List CellEndpoint := screenA156000Rows07168_07424++screenA156000Rows07424_07680
theorem screenA156000Block07168_07680 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07168 screenA156000Boundary07680 screenA156000Rows07168_07680 :=
  screenA156000Block07168_07424.append screenA156000Block07424_07680

end V8.RealModel.ScreenGrid
