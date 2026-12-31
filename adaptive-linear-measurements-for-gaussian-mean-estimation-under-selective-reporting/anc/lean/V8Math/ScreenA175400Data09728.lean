import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows09728_09760 : List CellEndpoint := [
  ⟨3442386,3731103⟩,
  ⟨3442330,3731052⟩,
  ⟨3442273,3731000⟩,
  ⟨3442217,3730948⟩,
  ⟨3442160,3730896⟩,
  ⟨3442104,3730845⟩,
  ⟨3442047,3730793⟩,
  ⟨3441991,3730741⟩,
  ⟨3441934,3730689⟩,
  ⟨3441878,3730637⟩,
  ⟨3441821,3730586⟩,
  ⟨3441765,3730534⟩,
  ⟨3441708,3730482⟩,
  ⟨3441651,3730431⟩,
  ⟨3441595,3730379⟩,
  ⟨3441538,3730327⟩,
  ⟨3441482,3730275⟩,
  ⟨3441425,3730224⟩,
  ⟨3441369,3730172⟩,
  ⟨3441312,3730120⟩,
  ⟨3441256,3730069⟩,
  ⟨3441200,3730017⟩,
  ⟨3441143,3729965⟩,
  ⟨3441087,3729914⟩,
  ⟨3441030,3729862⟩,
  ⟨3440974,3729810⟩,
  ⟨3440917,3729758⟩,
  ⟨3440861,3729707⟩,
  ⟨3440804,3729655⟩,
  ⟨3440748,3729604⟩,
  ⟨3440692,3729552⟩,
  ⟨3440635,3729500⟩
]

theorem screenA175400Block09728_09760 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09728 screenA175400Boundary09760 screenA175400Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9728 screenA175400Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09760_09792 : List CellEndpoint := [
  ⟨3440579,3729449⟩,
  ⟨3440522,3729397⟩,
  ⟨3440466,3729345⟩,
  ⟨3440409,3729294⟩,
  ⟨3440353,3729242⟩,
  ⟨3440297,3729190⟩,
  ⟨3440240,3729139⟩,
  ⟨3440184,3729087⟩,
  ⟨3440127,3729036⟩,
  ⟨3440071,3728984⟩,
  ⟨3440015,3728932⟩,
  ⟨3439958,3728881⟩,
  ⟨3439902,3728829⟩,
  ⟨3439846,3728778⟩,
  ⟨3439789,3728726⟩,
  ⟨3439733,3728675⟩,
  ⟨3439677,3728623⟩,
  ⟨3439620,3728571⟩,
  ⟨3439564,3728520⟩,
  ⟨3439508,3728468⟩,
  ⟨3439451,3728417⟩,
  ⟨3439395,3728365⟩,
  ⟨3439339,3728314⟩,
  ⟨3439282,3728262⟩,
  ⟨3439226,3728211⟩,
  ⟨3439170,3728159⟩,
  ⟨3439113,3728108⟩,
  ⟨3439057,3728056⟩,
  ⟨3439001,3728005⟩,
  ⟨3438945,3727953⟩,
  ⟨3438888,3727902⟩,
  ⟨3438832,3727850⟩
]

theorem screenA175400Block09760_09792 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09760 screenA175400Boundary09792 screenA175400Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9760 screenA175400Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09792_09824 : List CellEndpoint := [
  ⟨3438776,3727799⟩,
  ⟨3438719,3727747⟩,
  ⟨3438663,3727696⟩,
  ⟨3438607,3727644⟩,
  ⟨3438551,3727593⟩,
  ⟨3438494,3727541⟩,
  ⟨3438438,3727490⟩,
  ⟨3438382,3727438⟩,
  ⟨3438326,3727387⟩,
  ⟨3438270,3727335⟩,
  ⟨3438213,3727284⟩,
  ⟨3438157,3727232⟩,
  ⟨3438101,3727181⟩,
  ⟨3438045,3727130⟩,
  ⟨3437988,3727078⟩,
  ⟨3437932,3727027⟩,
  ⟨3437876,3726975⟩,
  ⟨3437820,3726924⟩,
  ⟨3437764,3726872⟩,
  ⟨3437707,3726821⟩,
  ⟨3437651,3726770⟩,
  ⟨3437595,3726718⟩,
  ⟨3437539,3726667⟩,
  ⟨3437483,3726616⟩,
  ⟨3437427,3726564⟩,
  ⟨3437370,3726513⟩,
  ⟨3437314,3726461⟩,
  ⟨3437258,3726410⟩,
  ⟨3437202,3726359⟩,
  ⟨3437146,3726307⟩,
  ⟨3437090,3726256⟩,
  ⟨3437033,3726205⟩
]

theorem screenA175400Block09792_09824 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09792 screenA175400Boundary09824 screenA175400Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9792 screenA175400Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09824_09856 : List CellEndpoint := [
  ⟨3436977,3726153⟩,
  ⟨3436921,3726102⟩,
  ⟨3436865,3726051⟩,
  ⟨3436809,3725999⟩,
  ⟨3436753,3725948⟩,
  ⟨3436697,3725897⟩,
  ⟨3436641,3725845⟩,
  ⟨3436585,3725794⟩,
  ⟨3436528,3725743⟩,
  ⟨3436472,3725691⟩,
  ⟨3436416,3725640⟩,
  ⟨3436360,3725589⟩,
  ⟨3436304,3725537⟩,
  ⟨3436248,3725486⟩,
  ⟨3436192,3725435⟩,
  ⟨3436136,3725384⟩,
  ⟨3436080,3725332⟩,
  ⟨3436024,3725281⟩,
  ⟨3435968,3725230⟩,
  ⟨3435912,3725179⟩,
  ⟨3435856,3725127⟩,
  ⟨3435800,3725076⟩,
  ⟨3435744,3725025⟩,
  ⟨3435688,3724974⟩,
  ⟨3435632,3724922⟩,
  ⟨3435576,3724871⟩,
  ⟨3435520,3724820⟩,
  ⟨3435464,3724769⟩,
  ⟨3435408,3724717⟩,
  ⟨3435352,3724666⟩,
  ⟨3435296,3724615⟩,
  ⟨3435240,3724564⟩
]

theorem screenA175400Block09824_09856 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09824 screenA175400Boundary09856 screenA175400Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9824 screenA175400Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09856_09888 : List CellEndpoint := [
  ⟨3435184,3724513⟩,
  ⟨3435128,3724461⟩,
  ⟨3435072,3724410⟩,
  ⟨3435016,3724359⟩,
  ⟨3434960,3724308⟩,
  ⟨3434904,3724257⟩,
  ⟨3434848,3724206⟩,
  ⟨3434792,3724154⟩,
  ⟨3434736,3724103⟩,
  ⟨3434680,3724052⟩,
  ⟨3434624,3724001⟩,
  ⟨3434568,3723950⟩,
  ⟨3434512,3723899⟩,
  ⟨3434456,3723848⟩,
  ⟨3434400,3723796⟩,
  ⟨3434344,3723745⟩,
  ⟨3434288,3723694⟩,
  ⟨3434233,3723643⟩,
  ⟨3434177,3723592⟩,
  ⟨3434121,3723541⟩,
  ⟨3434065,3723490⟩,
  ⟨3434009,3723439⟩,
  ⟨3433953,3723387⟩,
  ⟨3433897,3723336⟩,
  ⟨3433841,3723285⟩,
  ⟨3433786,3723234⟩,
  ⟨3433730,3723183⟩,
  ⟨3433674,3723132⟩,
  ⟨3433618,3723081⟩,
  ⟨3433562,3723030⟩,
  ⟨3433506,3722979⟩,
  ⟨3433450,3722928⟩
]

theorem screenA175400Block09856_09888 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09856 screenA175400Boundary09888 screenA175400Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9856 screenA175400Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09888_09920 : List CellEndpoint := [
  ⟨3433395,3722877⟩,
  ⟨3433339,3722826⟩,
  ⟨3433283,3722775⟩,
  ⟨3433227,3722724⟩,
  ⟨3433171,3722673⟩,
  ⟨3433115,3722622⟩,
  ⟨3433060,3722571⟩,
  ⟨3433004,3722520⟩,
  ⟨3432948,3722468⟩,
  ⟨3432892,3722417⟩,
  ⟨3432837,3722366⟩,
  ⟨3432781,3722315⟩,
  ⟨3432725,3722264⟩,
  ⟨3432669,3722213⟩,
  ⟨3432613,3722163⟩,
  ⟨3432558,3722112⟩,
  ⟨3432502,3722061⟩,
  ⟨3432446,3722010⟩,
  ⟨3432390,3721959⟩,
  ⟨3432335,3721908⟩,
  ⟨3432279,3721857⟩,
  ⟨3432223,3721806⟩,
  ⟨3432167,3721755⟩,
  ⟨3432112,3721704⟩,
  ⟨3432056,3721653⟩,
  ⟨3432000,3721602⟩,
  ⟨3431945,3721551⟩,
  ⟨3431889,3721500⟩,
  ⟨3431833,3721449⟩,
  ⟨3431777,3721398⟩,
  ⟨3431722,3721347⟩,
  ⟨3431666,3721296⟩
]

theorem screenA175400Block09888_09920 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09888 screenA175400Boundary09920 screenA175400Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9888 screenA175400Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09920_09952 : List CellEndpoint := [
  ⟨3431610,3721245⟩,
  ⟨3431555,3721195⟩,
  ⟨3431499,3721144⟩,
  ⟨3431443,3721093⟩,
  ⟨3431388,3721042⟩,
  ⟨3431332,3720991⟩,
  ⟨3431276,3720940⟩,
  ⟨3431221,3720889⟩,
  ⟨3431165,3720838⟩,
  ⟨3431109,3720788⟩,
  ⟨3431054,3720737⟩,
  ⟨3430998,3720686⟩,
  ⟨3430942,3720635⟩,
  ⟨3430887,3720584⟩,
  ⟨3430831,3720533⟩,
  ⟨3430775,3720482⟩,
  ⟨3430720,3720432⟩,
  ⟨3430664,3720381⟩,
  ⟨3430609,3720330⟩,
  ⟨3430553,3720279⟩,
  ⟨3430497,3720228⟩,
  ⟨3430442,3720177⟩,
  ⟨3430386,3720127⟩,
  ⟨3430331,3720076⟩,
  ⟨3430275,3720025⟩,
  ⟨3430219,3719974⟩,
  ⟨3430164,3719923⟩,
  ⟨3430108,3719873⟩,
  ⟨3430053,3719822⟩,
  ⟨3429997,3719771⟩,
  ⟨3429941,3719720⟩,
  ⟨3429886,3719670⟩
]

theorem screenA175400Block09920_09952 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09920 screenA175400Boundary09952 screenA175400Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9920 screenA175400Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09952_09984 : List CellEndpoint := [
  ⟨3429830,3719619⟩,
  ⟨3429775,3719568⟩,
  ⟨3429719,3719517⟩,
  ⟨3429664,3719467⟩,
  ⟨3429608,3719416⟩,
  ⟨3429553,3719365⟩,
  ⟨3429497,3719314⟩,
  ⟨3429442,3719264⟩,
  ⟨3429386,3719213⟩,
  ⟨3429331,3719162⟩,
  ⟨3429275,3719111⟩,
  ⟨3429220,3719061⟩,
  ⟨3429164,3719010⟩,
  ⟨3429109,3718959⟩,
  ⟨3429053,3718909⟩,
  ⟨3428998,3718858⟩,
  ⟨3428942,3718807⟩,
  ⟨3428887,3718757⟩,
  ⟨3428831,3718706⟩,
  ⟨3428776,3718655⟩,
  ⟨3428720,3718605⟩,
  ⟨3428665,3718554⟩,
  ⟨3428609,3718503⟩,
  ⟨3428554,3718453⟩,
  ⟨3428498,3718402⟩,
  ⟨3428443,3718351⟩,
  ⟨3428388,3718301⟩,
  ⟨3428332,3718250⟩,
  ⟨3428277,3718199⟩,
  ⟨3428221,3718149⟩,
  ⟨3428166,3718098⟩,
  ⟨3428110,3718047⟩
]

theorem screenA175400Block09952_09984 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09952 screenA175400Boundary09984 screenA175400Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9952 screenA175400Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09984_10016 : List CellEndpoint := [
  ⟨3428055,3717997⟩,
  ⟨3428000,3717946⟩,
  ⟨3427944,3717896⟩,
  ⟨3427889,3717845⟩,
  ⟨3427833,3717794⟩,
  ⟨3427778,3717744⟩,
  ⟨3427723,3717693⟩,
  ⟨3427667,3717643⟩,
  ⟨3427612,3717592⟩,
  ⟨3427557,3717541⟩,
  ⟨3427501,3717491⟩,
  ⟨3427446,3717440⟩,
  ⟨3427390,3717390⟩,
  ⟨3427335,3717339⟩,
  ⟨3427280,3717289⟩,
  ⟨3427224,3717238⟩,
  ⟨3427169,3717187⟩,
  ⟨3427114,3717137⟩,
  ⟨3427058,3717086⟩,
  ⟨3427003,3717036⟩,
  ⟨3426948,3716985⟩,
  ⟨3426892,3716935⟩,
  ⟨3426837,3716884⟩,
  ⟨3426782,3716834⟩,
  ⟨3426727,3716783⟩,
  ⟨3426671,3716733⟩,
  ⟨3426616,3716682⟩,
  ⟨3426561,3716632⟩,
  ⟨3426505,3716581⟩,
  ⟨3426450,3716531⟩,
  ⟨3426395,3716480⟩,
  ⟨3426340,3716430⟩
]

theorem screenA175400Block09984_10016 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09984 screenA175400Boundary10016 screenA175400Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 9984 screenA175400Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10016_10048 : List CellEndpoint := [
  ⟨3426284,3716379⟩,
  ⟨3426229,3716329⟩,
  ⟨3426174,3716278⟩,
  ⟨3426119,3716228⟩,
  ⟨3426063,3716177⟩,
  ⟨3426008,3716127⟩,
  ⟨3425953,3716077⟩,
  ⟨3425898,3716026⟩,
  ⟨3425842,3715976⟩,
  ⟨3425787,3715925⟩,
  ⟨3425732,3715875⟩,
  ⟨3425677,3715824⟩,
  ⟨3425621,3715774⟩,
  ⟨3425566,3715723⟩,
  ⟨3425511,3715673⟩,
  ⟨3425456,3715623⟩,
  ⟨3425401,3715572⟩,
  ⟨3425345,3715522⟩,
  ⟨3425290,3715471⟩,
  ⟨3425235,3715421⟩,
  ⟨3425180,3715371⟩,
  ⟨3425125,3715320⟩,
  ⟨3425070,3715270⟩,
  ⟨3425014,3715220⟩,
  ⟨3424959,3715169⟩,
  ⟨3424904,3715119⟩,
  ⟨3424849,3715068⟩,
  ⟨3424794,3715018⟩,
  ⟨3424739,3714968⟩,
  ⟨3424684,3714917⟩,
  ⟨3424628,3714867⟩,
  ⟨3424573,3714817⟩
]

theorem screenA175400Block10016_10048 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10016 screenA175400Boundary10048 screenA175400Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10016 screenA175400Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10048_10080 : List CellEndpoint := [
  ⟨3424518,3714766⟩,
  ⟨3424463,3714716⟩,
  ⟨3424408,3714666⟩,
  ⟨3424353,3714615⟩,
  ⟨3424298,3714565⟩,
  ⟨3424243,3714515⟩,
  ⟨3424187,3714464⟩,
  ⟨3424132,3714414⟩,
  ⟨3424077,3714364⟩,
  ⟨3424022,3714314⟩,
  ⟨3423967,3714263⟩,
  ⟨3423912,3714213⟩,
  ⟨3423857,3714163⟩,
  ⟨3423802,3714112⟩,
  ⟨3423747,3714062⟩,
  ⟨3423692,3714012⟩,
  ⟨3423637,3713962⟩,
  ⟨3423582,3713911⟩,
  ⟨3423527,3713861⟩,
  ⟨3423472,3713811⟩,
  ⟨3423416,3713761⟩,
  ⟨3423361,3713710⟩,
  ⟨3423306,3713660⟩,
  ⟨3423251,3713610⟩,
  ⟨3423196,3713560⟩,
  ⟨3423141,3713509⟩,
  ⟨3423086,3713459⟩,
  ⟨3423031,3713409⟩,
  ⟨3422976,3713359⟩,
  ⟨3422921,3713308⟩,
  ⟨3422866,3713258⟩,
  ⟨3422811,3713208⟩
]

theorem screenA175400Block10048_10080 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10048 screenA175400Boundary10080 screenA175400Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10048 screenA175400Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10080_10112 : List CellEndpoint := [
  ⟨3422756,3713158⟩,
  ⟨3422701,3713108⟩,
  ⟨3422646,3713058⟩,
  ⟨3422591,3713007⟩,
  ⟨3422536,3712957⟩,
  ⟨3422481,3712907⟩,
  ⟨3422426,3712857⟩,
  ⟨3422372,3712807⟩,
  ⟨3422317,3712756⟩,
  ⟨3422262,3712706⟩,
  ⟨3422207,3712656⟩,
  ⟨3422152,3712606⟩,
  ⟨3422097,3712556⟩,
  ⟨3422042,3712506⟩,
  ⟨3421987,3712456⟩,
  ⟨3421932,3712405⟩,
  ⟨3421877,3712355⟩,
  ⟨3421822,3712305⟩,
  ⟨3421767,3712255⟩,
  ⟨3421712,3712205⟩,
  ⟨3421657,3712155⟩,
  ⟨3421603,3712105⟩,
  ⟨3421548,3712055⟩,
  ⟨3421493,3712005⟩,
  ⟨3421438,3711954⟩,
  ⟨3421383,3711904⟩,
  ⟨3421328,3711854⟩,
  ⟨3421273,3711804⟩,
  ⟨3421218,3711754⟩,
  ⟨3421163,3711704⟩,
  ⟨3421109,3711654⟩,
  ⟨3421054,3711604⟩
]

theorem screenA175400Block10080_10112 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10080 screenA175400Boundary10112 screenA175400Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10080 screenA175400Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10112_10144 : List CellEndpoint := [
  ⟨3420999,3711554⟩,
  ⟨3420944,3711504⟩,
  ⟨3420889,3711454⟩,
  ⟨3420834,3711404⟩,
  ⟨3420780,3711354⟩,
  ⟨3420725,3711304⟩,
  ⟨3420670,3711254⟩,
  ⟨3420615,3711204⟩,
  ⟨3420560,3711154⟩,
  ⟨3420505,3711104⟩,
  ⟨3420451,3711054⟩,
  ⟨3420396,3711004⟩,
  ⟨3420341,3710954⟩,
  ⟨3420286,3710904⟩,
  ⟨3420231,3710854⟩,
  ⟨3420177,3710804⟩,
  ⟨3420122,3710754⟩,
  ⟨3420067,3710704⟩,
  ⟨3420012,3710654⟩,
  ⟨3419958,3710604⟩,
  ⟨3419903,3710554⟩,
  ⟨3419848,3710504⟩,
  ⟨3419793,3710454⟩,
  ⟨3419738,3710404⟩,
  ⟨3419684,3710354⟩,
  ⟨3419629,3710304⟩,
  ⟨3419574,3710254⟩,
  ⟨3419520,3710204⟩,
  ⟨3419465,3710154⟩,
  ⟨3419410,3710104⟩,
  ⟨3419355,3710054⟩,
  ⟨3419301,3710004⟩
]

theorem screenA175400Block10112_10144 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10112 screenA175400Boundary10144 screenA175400Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10112 screenA175400Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10144_10176 : List CellEndpoint := [
  ⟨3419246,3709954⟩,
  ⟨3419191,3709904⟩,
  ⟨3419136,3709855⟩,
  ⟨3419082,3709805⟩,
  ⟨3419027,3709755⟩,
  ⟨3418972,3709705⟩,
  ⟨3418918,3709655⟩,
  ⟨3418863,3709605⟩,
  ⟨3418808,3709555⟩,
  ⟨3418754,3709505⟩,
  ⟨3418699,3709455⟩,
  ⟨3418644,3709406⟩,
  ⟨3418590,3709356⟩,
  ⟨3418535,3709306⟩,
  ⟨3418480,3709256⟩,
  ⟨3418426,3709206⟩,
  ⟨3418371,3709156⟩,
  ⟨3418316,3709106⟩,
  ⟨3418262,3709057⟩,
  ⟨3418207,3709007⟩,
  ⟨3418153,3708957⟩,
  ⟨3418098,3708907⟩,
  ⟨3418043,3708857⟩,
  ⟨3417989,3708807⟩,
  ⟨3417934,3708758⟩,
  ⟨3417880,3708708⟩,
  ⟨3417825,3708658⟩,
  ⟨3417770,3708608⟩,
  ⟨3417716,3708558⟩,
  ⟨3417661,3708509⟩,
  ⟨3417607,3708459⟩,
  ⟨3417552,3708409⟩
]

theorem screenA175400Block10144_10176 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10144 screenA175400Boundary10176 screenA175400Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10144 screenA175400Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10176_10208 : List CellEndpoint := [
  ⟨3417497,3708359⟩,
  ⟨3417443,3708310⟩,
  ⟨3417388,3708260⟩,
  ⟨3417334,3708210⟩,
  ⟨3417279,3708160⟩,
  ⟨3417225,3708110⟩,
  ⟨3417170,3708061⟩,
  ⟨3417116,3708011⟩,
  ⟨3417061,3707961⟩,
  ⟨3417006,3707911⟩,
  ⟨3416952,3707862⟩,
  ⟨3416897,3707812⟩,
  ⟨3416843,3707762⟩,
  ⟨3416788,3707713⟩,
  ⟨3416734,3707663⟩,
  ⟨3416679,3707613⟩,
  ⟨3416625,3707563⟩,
  ⟨3416570,3707514⟩,
  ⟨3416516,3707464⟩,
  ⟨3416461,3707414⟩,
  ⟨3416407,3707365⟩,
  ⟨3416352,3707315⟩,
  ⟨3416298,3707265⟩,
  ⟨3416243,3707216⟩,
  ⟨3416189,3707166⟩,
  ⟨3416134,3707116⟩,
  ⟨3416080,3707067⟩,
  ⟨3416025,3707017⟩,
  ⟨3415971,3706967⟩,
  ⟨3415917,3706918⟩,
  ⟨3415862,3706868⟩,
  ⟨3415808,3706818⟩
]

theorem screenA175400Block10176_10208 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10176 screenA175400Boundary10208 screenA175400Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10176 screenA175400Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10208_10240 : List CellEndpoint := [
  ⟨3415753,3706769⟩,
  ⟨3415699,3706719⟩,
  ⟨3415644,3706669⟩,
  ⟨3415590,3706620⟩,
  ⟨3415535,3706570⟩,
  ⟨3415481,3706520⟩,
  ⟨3415427,3706471⟩,
  ⟨3415372,3706421⟩,
  ⟨3415318,3706372⟩,
  ⟨3415263,3706322⟩,
  ⟨3415209,3706272⟩,
  ⟨3415155,3706223⟩,
  ⟨3415100,3706173⟩,
  ⟨3415046,3706124⟩,
  ⟨3414991,3706074⟩,
  ⟨3414937,3706024⟩,
  ⟨3414883,3705975⟩,
  ⟨3414828,3705925⟩,
  ⟨3414774,3705876⟩,
  ⟨3414720,3705826⟩,
  ⟨3414665,3705777⟩,
  ⟨3414611,3705727⟩,
  ⟨3414557,3705678⟩,
  ⟨3414502,3705628⟩,
  ⟨3414448,3705578⟩,
  ⟨3414394,3705529⟩,
  ⟨3414339,3705479⟩,
  ⟨3414285,3705430⟩,
  ⟨3414231,3705380⟩,
  ⟨3414176,3705331⟩,
  ⟨3414122,3705281⟩,
  ⟨3414068,3705232⟩
]

theorem screenA175400Block10208_10240 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10208 screenA175400Boundary10240 screenA175400Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10208 screenA175400Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows09728_09792 : List CellEndpoint := screenA175400Rows09728_09760++screenA175400Rows09760_09792
theorem screenA175400Block09728_09792 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09728 screenA175400Boundary09792 screenA175400Rows09728_09792 :=
  screenA175400Block09728_09760.append screenA175400Block09760_09792

def screenA175400Rows09792_09856 : List CellEndpoint := screenA175400Rows09792_09824++screenA175400Rows09824_09856
theorem screenA175400Block09792_09856 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09792 screenA175400Boundary09856 screenA175400Rows09792_09856 :=
  screenA175400Block09792_09824.append screenA175400Block09824_09856

def screenA175400Rows09728_09856 : List CellEndpoint := screenA175400Rows09728_09792++screenA175400Rows09792_09856
theorem screenA175400Block09728_09856 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09728 screenA175400Boundary09856 screenA175400Rows09728_09856 :=
  screenA175400Block09728_09792.append screenA175400Block09792_09856

def screenA175400Rows09856_09920 : List CellEndpoint := screenA175400Rows09856_09888++screenA175400Rows09888_09920
theorem screenA175400Block09856_09920 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09856 screenA175400Boundary09920 screenA175400Rows09856_09920 :=
  screenA175400Block09856_09888.append screenA175400Block09888_09920

def screenA175400Rows09920_09984 : List CellEndpoint := screenA175400Rows09920_09952++screenA175400Rows09952_09984
theorem screenA175400Block09920_09984 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09920 screenA175400Boundary09984 screenA175400Rows09920_09984 :=
  screenA175400Block09920_09952.append screenA175400Block09952_09984

def screenA175400Rows09856_09984 : List CellEndpoint := screenA175400Rows09856_09920++screenA175400Rows09920_09984
theorem screenA175400Block09856_09984 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09856 screenA175400Boundary09984 screenA175400Rows09856_09984 :=
  screenA175400Block09856_09920.append screenA175400Block09920_09984

def screenA175400Rows09728_09984 : List CellEndpoint := screenA175400Rows09728_09856++screenA175400Rows09856_09984
theorem screenA175400Block09728_09984 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09728 screenA175400Boundary09984 screenA175400Rows09728_09984 :=
  screenA175400Block09728_09856.append screenA175400Block09856_09984

def screenA175400Rows09984_10048 : List CellEndpoint := screenA175400Rows09984_10016++screenA175400Rows10016_10048
theorem screenA175400Block09984_10048 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09984 screenA175400Boundary10048 screenA175400Rows09984_10048 :=
  screenA175400Block09984_10016.append screenA175400Block10016_10048

def screenA175400Rows10048_10112 : List CellEndpoint := screenA175400Rows10048_10080++screenA175400Rows10080_10112
theorem screenA175400Block10048_10112 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10048 screenA175400Boundary10112 screenA175400Rows10048_10112 :=
  screenA175400Block10048_10080.append screenA175400Block10080_10112

def screenA175400Rows09984_10112 : List CellEndpoint := screenA175400Rows09984_10048++screenA175400Rows10048_10112
theorem screenA175400Block09984_10112 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09984 screenA175400Boundary10112 screenA175400Rows09984_10112 :=
  screenA175400Block09984_10048.append screenA175400Block10048_10112

def screenA175400Rows10112_10176 : List CellEndpoint := screenA175400Rows10112_10144++screenA175400Rows10144_10176
theorem screenA175400Block10112_10176 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10112 screenA175400Boundary10176 screenA175400Rows10112_10176 :=
  screenA175400Block10112_10144.append screenA175400Block10144_10176

def screenA175400Rows10176_10240 : List CellEndpoint := screenA175400Rows10176_10208++screenA175400Rows10208_10240
theorem screenA175400Block10176_10240 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10176 screenA175400Boundary10240 screenA175400Rows10176_10240 :=
  screenA175400Block10176_10208.append screenA175400Block10208_10240

def screenA175400Rows10112_10240 : List CellEndpoint := screenA175400Rows10112_10176++screenA175400Rows10176_10240
theorem screenA175400Block10112_10240 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10112 screenA175400Boundary10240 screenA175400Rows10112_10240 :=
  screenA175400Block10112_10176.append screenA175400Block10176_10240

def screenA175400Rows09984_10240 : List CellEndpoint := screenA175400Rows09984_10112++screenA175400Rows10112_10240
theorem screenA175400Block09984_10240 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09984 screenA175400Boundary10240 screenA175400Rows09984_10240 :=
  screenA175400Block09984_10112.append screenA175400Block10112_10240

def screenA175400Rows09728_10240 : List CellEndpoint := screenA175400Rows09728_09984++screenA175400Rows09984_10240
theorem screenA175400Block09728_10240 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09728 screenA175400Boundary10240 screenA175400Rows09728_10240 :=
  screenA175400Block09728_09984.append screenA175400Block09984_10240

end V8.RealModel.ScreenGrid
