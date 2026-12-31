import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows07680_07712 : List CellEndpoint := [
  ⟨3899955,4158486⟩,
  ⟨3899892,4158426⟩,
  ⟨3899829,4158367⟩,
  ⟨3899766,4158307⟩,
  ⟨3899703,4158248⟩,
  ⟨3899639,4158188⟩,
  ⟨3899576,4158129⟩,
  ⟨3899513,4158069⟩,
  ⟨3899450,4158010⟩,
  ⟨3899387,4157950⟩,
  ⟨3899323,4157891⟩,
  ⟨3899260,4157832⟩,
  ⟨3899197,4157772⟩,
  ⟨3899134,4157713⟩,
  ⟨3899071,4157653⟩,
  ⟨3899008,4157594⟩,
  ⟨3898945,4157535⟩,
  ⟨3898882,4157475⟩,
  ⟨3898818,4157416⟩,
  ⟨3898755,4157356⟩,
  ⟨3898692,4157297⟩,
  ⟨3898629,4157238⟩,
  ⟨3898566,4157178⟩,
  ⟨3898503,4157119⟩,
  ⟨3898440,4157060⟩,
  ⟨3898377,4157000⟩,
  ⟨3898314,4156941⟩,
  ⟨3898251,4156882⟩,
  ⟨3898188,4156822⟩,
  ⟨3898125,4156763⟩,
  ⟨3898062,4156704⟩,
  ⟨3897999,4156645⟩
]

theorem screenA606900Block07680_07712 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07680 screenA606900Boundary07712 screenA606900Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7680 screenA606900Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07712_07744 : List CellEndpoint := [
  ⟨3897936,4156585⟩,
  ⟨3897873,4156526⟩,
  ⟨3897810,4156467⟩,
  ⟨3897747,4156407⟩,
  ⟨3897684,4156348⟩,
  ⟨3897621,4156289⟩,
  ⟨3897558,4156230⟩,
  ⟨3897495,4156170⟩,
  ⟨3897432,4156111⟩,
  ⟨3897369,4156052⟩,
  ⟨3897306,4155993⟩,
  ⟨3897243,4155934⟩,
  ⟨3897180,4155874⟩,
  ⟨3897117,4155815⟩,
  ⟨3897054,4155756⟩,
  ⟨3896991,4155697⟩,
  ⟨3896929,4155638⟩,
  ⟨3896866,4155579⟩,
  ⟨3896803,4155519⟩,
  ⟨3896740,4155460⟩,
  ⟨3896677,4155401⟩,
  ⟨3896614,4155342⟩,
  ⟨3896551,4155283⟩,
  ⟨3896488,4155224⟩,
  ⟨3896426,4155165⟩,
  ⟨3896363,4155106⟩,
  ⟨3896300,4155046⟩,
  ⟨3896237,4154987⟩,
  ⟨3896174,4154928⟩,
  ⟨3896112,4154869⟩,
  ⟨3896049,4154810⟩,
  ⟨3895986,4154751⟩
]

theorem screenA606900Block07712_07744 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07712 screenA606900Boundary07744 screenA606900Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7712 screenA606900Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07744_07776 : List CellEndpoint := [
  ⟨3895923,4154692⟩,
  ⟨3895860,4154633⟩,
  ⟨3895798,4154574⟩,
  ⟨3895735,4154515⟩,
  ⟨3895672,4154456⟩,
  ⟨3895609,4154397⟩,
  ⟨3895547,4154338⟩,
  ⟨3895484,4154279⟩,
  ⟨3895421,4154220⟩,
  ⟨3895359,4154161⟩,
  ⟨3895296,4154102⟩,
  ⟨3895233,4154043⟩,
  ⟨3895170,4153984⟩,
  ⟨3895108,4153925⟩,
  ⟨3895045,4153866⟩,
  ⟨3894982,4153807⟩,
  ⟨3894920,4153748⟩,
  ⟨3894857,4153689⟩,
  ⟨3894794,4153630⟩,
  ⟨3894732,4153571⟩,
  ⟨3894669,4153512⟩,
  ⟨3894606,4153453⟩,
  ⟨3894544,4153394⟩,
  ⟨3894481,4153336⟩,
  ⟨3894419,4153277⟩,
  ⟨3894356,4153218⟩,
  ⟨3894293,4153159⟩,
  ⟨3894231,4153100⟩,
  ⟨3894168,4153041⟩,
  ⟨3894106,4152982⟩,
  ⟨3894043,4152923⟩,
  ⟨3893981,4152865⟩
]

theorem screenA606900Block07744_07776 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07744 screenA606900Boundary07776 screenA606900Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7744 screenA606900Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07776_07808 : List CellEndpoint := [
  ⟨3893918,4152806⟩,
  ⟨3893855,4152747⟩,
  ⟨3893793,4152688⟩,
  ⟨3893730,4152629⟩,
  ⟨3893668,4152570⟩,
  ⟨3893605,4152512⟩,
  ⟨3893543,4152453⟩,
  ⟨3893480,4152394⟩,
  ⟨3893418,4152335⟩,
  ⟨3893355,4152276⟩,
  ⟨3893293,4152218⟩,
  ⟨3893230,4152159⟩,
  ⟨3893168,4152100⟩,
  ⟨3893105,4152041⟩,
  ⟨3893043,4151983⟩,
  ⟨3892981,4151924⟩,
  ⟨3892918,4151865⟩,
  ⟨3892856,4151806⟩,
  ⟨3892793,4151748⟩,
  ⟨3892731,4151689⟩,
  ⟨3892668,4151630⟩,
  ⟨3892606,4151572⟩,
  ⟨3892544,4151513⟩,
  ⟨3892481,4151454⟩,
  ⟨3892419,4151396⟩,
  ⟨3892356,4151337⟩,
  ⟨3892294,4151278⟩,
  ⟨3892232,4151220⟩,
  ⟨3892169,4151161⟩,
  ⟨3892107,4151102⟩,
  ⟨3892045,4151044⟩,
  ⟨3891982,4150985⟩
]

theorem screenA606900Block07776_07808 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07776 screenA606900Boundary07808 screenA606900Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7776 screenA606900Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07808_07840 : List CellEndpoint := [
  ⟨3891920,4150926⟩,
  ⟨3891858,4150868⟩,
  ⟨3891795,4150809⟩,
  ⟨3891733,4150751⟩,
  ⟨3891671,4150692⟩,
  ⟨3891608,4150633⟩,
  ⟨3891546,4150575⟩,
  ⟨3891484,4150516⟩,
  ⟨3891421,4150458⟩,
  ⟨3891359,4150399⟩,
  ⟨3891297,4150341⟩,
  ⟨3891235,4150282⟩,
  ⟨3891172,4150223⟩,
  ⟨3891110,4150165⟩,
  ⟨3891048,4150106⟩,
  ⟨3890986,4150048⟩,
  ⟨3890923,4149989⟩,
  ⟨3890861,4149931⟩,
  ⟨3890799,4149872⟩,
  ⟨3890737,4149814⟩,
  ⟨3890675,4149755⟩,
  ⟨3890612,4149697⟩,
  ⟨3890550,4149638⟩,
  ⟨3890488,4149580⟩,
  ⟨3890426,4149522⟩,
  ⟨3890364,4149463⟩,
  ⟨3890302,4149405⟩,
  ⟨3890239,4149346⟩,
  ⟨3890177,4149288⟩,
  ⟨3890115,4149229⟩,
  ⟨3890053,4149171⟩,
  ⟨3889991,4149112⟩
]

theorem screenA606900Block07808_07840 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07808 screenA606900Boundary07840 screenA606900Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7808 screenA606900Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07840_07872 : List CellEndpoint := [
  ⟨3889929,4149054⟩,
  ⟨3889867,4148996⟩,
  ⟨3889805,4148937⟩,
  ⟨3889742,4148879⟩,
  ⟨3889680,4148821⟩,
  ⟨3889618,4148762⟩,
  ⟨3889556,4148704⟩,
  ⟨3889494,4148645⟩,
  ⟨3889432,4148587⟩,
  ⟨3889370,4148529⟩,
  ⟨3889308,4148470⟩,
  ⟨3889246,4148412⟩,
  ⟨3889184,4148354⟩,
  ⟨3889122,4148295⟩,
  ⟨3889060,4148237⟩,
  ⟨3888998,4148179⟩,
  ⟨3888936,4148120⟩,
  ⟨3888874,4148062⟩,
  ⟨3888812,4148004⟩,
  ⟨3888750,4147946⟩,
  ⟨3888688,4147887⟩,
  ⟨3888626,4147829⟩,
  ⟨3888564,4147771⟩,
  ⟨3888502,4147713⟩,
  ⟨3888440,4147654⟩,
  ⟨3888378,4147596⟩,
  ⟨3888316,4147538⟩,
  ⟨3888254,4147480⟩,
  ⟨3888192,4147421⟩,
  ⟨3888130,4147363⟩,
  ⟨3888069,4147305⟩,
  ⟨3888007,4147247⟩
]

theorem screenA606900Block07840_07872 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07840 screenA606900Boundary07872 screenA606900Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7840 screenA606900Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07872_07904 : List CellEndpoint := [
  ⟨3887945,4147189⟩,
  ⟨3887883,4147130⟩,
  ⟨3887821,4147072⟩,
  ⟨3887759,4147014⟩,
  ⟨3887697,4146956⟩,
  ⟨3887635,4146898⟩,
  ⟨3887574,4146840⟩,
  ⟨3887512,4146781⟩,
  ⟨3887450,4146723⟩,
  ⟨3887388,4146665⟩,
  ⟨3887326,4146607⟩,
  ⟨3887264,4146549⟩,
  ⟨3887203,4146491⟩,
  ⟨3887141,4146433⟩,
  ⟨3887079,4146375⟩,
  ⟨3887017,4146316⟩,
  ⟨3886955,4146258⟩,
  ⟨3886894,4146200⟩,
  ⟨3886832,4146142⟩,
  ⟨3886770,4146084⟩,
  ⟨3886708,4146026⟩,
  ⟨3886647,4145968⟩,
  ⟨3886585,4145910⟩,
  ⟨3886523,4145852⟩,
  ⟨3886461,4145794⟩,
  ⟨3886400,4145736⟩,
  ⟨3886338,4145678⟩,
  ⟨3886276,4145620⟩,
  ⟨3886214,4145562⟩,
  ⟨3886153,4145504⟩,
  ⟨3886091,4145446⟩,
  ⟨3886029,4145388⟩
]

theorem screenA606900Block07872_07904 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07872 screenA606900Boundary07904 screenA606900Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7872 screenA606900Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07904_07936 : List CellEndpoint := [
  ⟨3885968,4145330⟩,
  ⟨3885906,4145272⟩,
  ⟨3885844,4145214⟩,
  ⟨3885783,4145156⟩,
  ⟨3885721,4145098⟩,
  ⟨3885659,4145040⟩,
  ⟨3885598,4144982⟩,
  ⟨3885536,4144924⟩,
  ⟨3885475,4144866⟩,
  ⟨3885413,4144808⟩,
  ⟨3885351,4144750⟩,
  ⟨3885290,4144693⟩,
  ⟨3885228,4144635⟩,
  ⟨3885167,4144577⟩,
  ⟨3885105,4144519⟩,
  ⟨3885043,4144461⟩,
  ⟨3884982,4144403⟩,
  ⟨3884920,4144345⟩,
  ⟨3884859,4144287⟩,
  ⟨3884797,4144229⟩,
  ⟨3884736,4144172⟩,
  ⟨3884674,4144114⟩,
  ⟨3884613,4144056⟩,
  ⟨3884551,4143998⟩,
  ⟨3884490,4143940⟩,
  ⟨3884428,4143882⟩,
  ⟨3884366,4143825⟩,
  ⟨3884305,4143767⟩,
  ⟨3884244,4143709⟩,
  ⟨3884182,4143651⟩,
  ⟨3884121,4143593⟩,
  ⟨3884059,4143536⟩
]

theorem screenA606900Block07904_07936 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07904 screenA606900Boundary07936 screenA606900Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7904 screenA606900Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07936_07968 : List CellEndpoint := [
  ⟨3883998,4143478⟩,
  ⟨3883936,4143420⟩,
  ⟨3883875,4143362⟩,
  ⟨3883813,4143305⟩,
  ⟨3883752,4143247⟩,
  ⟨3883690,4143189⟩,
  ⟨3883629,4143131⟩,
  ⟨3883568,4143074⟩,
  ⟨3883506,4143016⟩,
  ⟨3883445,4142958⟩,
  ⟨3883383,4142901⟩,
  ⟨3883322,4142843⟩,
  ⟨3883261,4142785⟩,
  ⟨3883199,4142728⟩,
  ⟨3883138,4142670⟩,
  ⟨3883076,4142612⟩,
  ⟨3883015,4142554⟩,
  ⟨3882954,4142497⟩,
  ⟨3882892,4142439⟩,
  ⟨3882831,4142382⟩,
  ⟨3882770,4142324⟩,
  ⟨3882708,4142266⟩,
  ⟨3882647,4142209⟩,
  ⟨3882586,4142151⟩,
  ⟨3882524,4142093⟩,
  ⟨3882463,4142036⟩,
  ⟨3882402,4141978⟩,
  ⟨3882341,4141921⟩,
  ⟨3882279,4141863⟩,
  ⟨3882218,4141805⟩,
  ⟨3882157,4141748⟩,
  ⟨3882095,4141690⟩
]

theorem screenA606900Block07936_07968 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07936 screenA606900Boundary07968 screenA606900Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7936 screenA606900Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07968_08000 : List CellEndpoint := [
  ⟨3882034,4141633⟩,
  ⟨3881973,4141575⟩,
  ⟨3881912,4141518⟩,
  ⟨3881851,4141460⟩,
  ⟨3881789,4141403⟩,
  ⟨3881728,4141345⟩,
  ⟨3881667,4141287⟩,
  ⟨3881606,4141230⟩,
  ⟨3881544,4141172⟩,
  ⟨3881483,4141115⟩,
  ⟨3881422,4141057⟩,
  ⟨3881361,4141000⟩,
  ⟨3881300,4140942⟩,
  ⟨3881239,4140885⟩,
  ⟨3881177,4140828⟩,
  ⟨3881116,4140770⟩,
  ⟨3881055,4140713⟩,
  ⟨3880994,4140655⟩,
  ⟨3880933,4140598⟩,
  ⟨3880872,4140540⟩,
  ⟨3880811,4140483⟩,
  ⟨3880750,4140425⟩,
  ⟨3880688,4140368⟩,
  ⟨3880627,4140311⟩,
  ⟨3880566,4140253⟩,
  ⟨3880505,4140196⟩,
  ⟨3880444,4140138⟩,
  ⟨3880383,4140081⟩,
  ⟨3880322,4140024⟩,
  ⟨3880261,4139966⟩,
  ⟨3880200,4139909⟩,
  ⟨3880139,4139851⟩
]

theorem screenA606900Block07968_08000 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07968 screenA606900Boundary08000 screenA606900Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7968 screenA606900Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08000_08032 : List CellEndpoint := [
  ⟨3880078,4139794⟩,
  ⟨3880017,4139737⟩,
  ⟨3879956,4139679⟩,
  ⟨3879895,4139622⟩,
  ⟨3879834,4139565⟩,
  ⟨3879773,4139507⟩,
  ⟨3879712,4139450⟩,
  ⟨3879651,4139393⟩,
  ⟨3879590,4139336⟩,
  ⟨3879529,4139278⟩,
  ⟨3879468,4139221⟩,
  ⟨3879407,4139164⟩,
  ⟨3879346,4139106⟩,
  ⟨3879285,4139049⟩,
  ⟨3879224,4138992⟩,
  ⟨3879163,4138935⟩,
  ⟨3879102,4138877⟩,
  ⟨3879041,4138820⟩,
  ⟨3878980,4138763⟩,
  ⟨3878919,4138706⟩,
  ⟨3878858,4138648⟩,
  ⟨3878797,4138591⟩,
  ⟨3878737,4138534⟩,
  ⟨3878676,4138477⟩,
  ⟨3878615,4138420⟩,
  ⟨3878554,4138362⟩,
  ⟨3878493,4138305⟩,
  ⟨3878432,4138248⟩,
  ⟨3878371,4138191⟩,
  ⟨3878310,4138134⟩,
  ⟨3878250,4138076⟩,
  ⟨3878189,4138019⟩
]

theorem screenA606900Block08000_08032 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08000 screenA606900Boundary08032 screenA606900Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8000 screenA606900Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08032_08064 : List CellEndpoint := [
  ⟨3878128,4137962⟩,
  ⟨3878067,4137905⟩,
  ⟨3878006,4137848⟩,
  ⟨3877946,4137791⟩,
  ⟨3877885,4137734⟩,
  ⟨3877824,4137677⟩,
  ⟨3877763,4137619⟩,
  ⟨3877702,4137562⟩,
  ⟨3877642,4137505⟩,
  ⟨3877581,4137448⟩,
  ⟨3877520,4137391⟩,
  ⟨3877459,4137334⟩,
  ⟨3877399,4137277⟩,
  ⟨3877338,4137220⟩,
  ⟨3877277,4137163⟩,
  ⟨3877216,4137106⟩,
  ⟨3877156,4137049⟩,
  ⟨3877095,4136992⟩,
  ⟨3877034,4136935⟩,
  ⟨3876973,4136878⟩,
  ⟨3876913,4136821⟩,
  ⟨3876852,4136764⟩,
  ⟨3876791,4136706⟩,
  ⟨3876731,4136649⟩,
  ⟨3876670,4136592⟩,
  ⟨3876609,4136536⟩,
  ⟨3876549,4136479⟩,
  ⟨3876488,4136422⟩,
  ⟨3876427,4136365⟩,
  ⟨3876367,4136308⟩,
  ⟨3876306,4136251⟩,
  ⟨3876245,4136194⟩
]

theorem screenA606900Block08032_08064 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08032 screenA606900Boundary08064 screenA606900Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8032 screenA606900Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08064_08096 : List CellEndpoint := [
  ⟨3876185,4136137⟩,
  ⟨3876124,4136080⟩,
  ⟨3876064,4136023⟩,
  ⟨3876003,4135966⟩,
  ⟨3875942,4135909⟩,
  ⟨3875882,4135852⟩,
  ⟨3875821,4135795⟩,
  ⟨3875761,4135738⟩,
  ⟨3875700,4135681⟩,
  ⟨3875640,4135625⟩,
  ⟨3875579,4135568⟩,
  ⟨3875518,4135511⟩,
  ⟨3875458,4135454⟩,
  ⟨3875397,4135397⟩,
  ⟨3875337,4135340⟩,
  ⟨3875276,4135283⟩,
  ⟨3875216,4135226⟩,
  ⟨3875155,4135170⟩,
  ⟨3875095,4135113⟩,
  ⟨3875034,4135056⟩,
  ⟨3874974,4134999⟩,
  ⟨3874913,4134942⟩,
  ⟨3874853,4134886⟩,
  ⟨3874792,4134829⟩,
  ⟨3874732,4134772⟩,
  ⟨3874671,4134715⟩,
  ⟨3874611,4134658⟩,
  ⟨3874551,4134602⟩,
  ⟨3874490,4134545⟩,
  ⟨3874430,4134488⟩,
  ⟨3874369,4134431⟩,
  ⟨3874309,4134375⟩
]

theorem screenA606900Block08064_08096 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08064 screenA606900Boundary08096 screenA606900Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8064 screenA606900Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08096_08128 : List CellEndpoint := [
  ⟨3874248,4134318⟩,
  ⟨3874188,4134261⟩,
  ⟨3874128,4134204⟩,
  ⟨3874067,4134148⟩,
  ⟨3874007,4134091⟩,
  ⟨3873946,4134034⟩,
  ⟨3873886,4133978⟩,
  ⟨3873826,4133921⟩,
  ⟨3873765,4133864⟩,
  ⟨3873705,4133807⟩,
  ⟨3873645,4133751⟩,
  ⟨3873584,4133694⟩,
  ⟨3873524,4133637⟩,
  ⟨3873464,4133581⟩,
  ⟨3873403,4133524⟩,
  ⟨3873343,4133467⟩,
  ⟨3873283,4133411⟩,
  ⟨3873222,4133354⟩,
  ⟨3873162,4133298⟩,
  ⟨3873102,4133241⟩,
  ⟨3873041,4133184⟩,
  ⟨3872981,4133128⟩,
  ⟨3872921,4133071⟩,
  ⟨3872861,4133014⟩,
  ⟨3872800,4132958⟩,
  ⟨3872740,4132901⟩,
  ⟨3872680,4132845⟩,
  ⟨3872620,4132788⟩,
  ⟨3872559,4132732⟩,
  ⟨3872499,4132675⟩,
  ⟨3872439,4132618⟩,
  ⟨3872379,4132562⟩
]

theorem screenA606900Block08096_08128 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08096 screenA606900Boundary08128 screenA606900Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8096 screenA606900Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08128_08160 : List CellEndpoint := [
  ⟨3872319,4132505⟩,
  ⟨3872258,4132449⟩,
  ⟨3872198,4132392⟩,
  ⟨3872138,4132336⟩,
  ⟨3872078,4132279⟩,
  ⟨3872018,4132223⟩,
  ⟨3871957,4132166⟩,
  ⟨3871897,4132110⟩,
  ⟨3871837,4132053⟩,
  ⟨3871777,4131997⟩,
  ⟨3871717,4131940⟩,
  ⟨3871657,4131884⟩,
  ⟨3871597,4131827⟩,
  ⟨3871536,4131771⟩,
  ⟨3871476,4131714⟩,
  ⟨3871416,4131658⟩,
  ⟨3871356,4131602⟩,
  ⟨3871296,4131545⟩,
  ⟨3871236,4131489⟩,
  ⟨3871176,4131432⟩,
  ⟨3871116,4131376⟩,
  ⟨3871056,4131319⟩,
  ⟨3870996,4131263⟩,
  ⟨3870935,4131207⟩,
  ⟨3870875,4131150⟩,
  ⟨3870815,4131094⟩,
  ⟨3870755,4131037⟩,
  ⟨3870695,4130981⟩,
  ⟨3870635,4130925⟩,
  ⟨3870575,4130868⟩,
  ⟨3870515,4130812⟩,
  ⟨3870455,4130756⟩
]

theorem screenA606900Block08128_08160 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08128 screenA606900Boundary08160 screenA606900Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8128 screenA606900Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08160_08192 : List CellEndpoint := [
  ⟨3870395,4130699⟩,
  ⟨3870335,4130643⟩,
  ⟨3870275,4130587⟩,
  ⟨3870215,4130530⟩,
  ⟨3870155,4130474⟩,
  ⟨3870095,4130418⟩,
  ⟨3870035,4130361⟩,
  ⟨3869975,4130305⟩,
  ⟨3869915,4130249⟩,
  ⟨3869855,4130193⟩,
  ⟨3869795,4130136⟩,
  ⟨3869735,4130080⟩,
  ⟨3869676,4130024⟩,
  ⟨3869616,4129967⟩,
  ⟨3869556,4129911⟩,
  ⟨3869496,4129855⟩,
  ⟨3869436,4129799⟩,
  ⟨3869376,4129742⟩,
  ⟨3869316,4129686⟩,
  ⟨3869256,4129630⟩,
  ⟨3869196,4129574⟩,
  ⟨3869136,4129518⟩,
  ⟨3869077,4129461⟩,
  ⟨3869017,4129405⟩,
  ⟨3868957,4129349⟩,
  ⟨3868897,4129293⟩,
  ⟨3868837,4129237⟩,
  ⟨3868777,4129180⟩,
  ⟨3868717,4129124⟩,
  ⟨3868658,4129068⟩,
  ⟨3868598,4129012⟩,
  ⟨3868538,4128956⟩
]

theorem screenA606900Block08160_08192 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08160 screenA606900Boundary08192 screenA606900Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8160 screenA606900Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07680_07744 : List CellEndpoint := screenA606900Rows07680_07712++screenA606900Rows07712_07744
theorem screenA606900Block07680_07744 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07680 screenA606900Boundary07744 screenA606900Rows07680_07744 :=
  screenA606900Block07680_07712.append screenA606900Block07712_07744

def screenA606900Rows07744_07808 : List CellEndpoint := screenA606900Rows07744_07776++screenA606900Rows07776_07808
theorem screenA606900Block07744_07808 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07744 screenA606900Boundary07808 screenA606900Rows07744_07808 :=
  screenA606900Block07744_07776.append screenA606900Block07776_07808

def screenA606900Rows07680_07808 : List CellEndpoint := screenA606900Rows07680_07744++screenA606900Rows07744_07808
theorem screenA606900Block07680_07808 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07680 screenA606900Boundary07808 screenA606900Rows07680_07808 :=
  screenA606900Block07680_07744.append screenA606900Block07744_07808

def screenA606900Rows07808_07872 : List CellEndpoint := screenA606900Rows07808_07840++screenA606900Rows07840_07872
theorem screenA606900Block07808_07872 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07808 screenA606900Boundary07872 screenA606900Rows07808_07872 :=
  screenA606900Block07808_07840.append screenA606900Block07840_07872

def screenA606900Rows07872_07936 : List CellEndpoint := screenA606900Rows07872_07904++screenA606900Rows07904_07936
theorem screenA606900Block07872_07936 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07872 screenA606900Boundary07936 screenA606900Rows07872_07936 :=
  screenA606900Block07872_07904.append screenA606900Block07904_07936

def screenA606900Rows07808_07936 : List CellEndpoint := screenA606900Rows07808_07872++screenA606900Rows07872_07936
theorem screenA606900Block07808_07936 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07808 screenA606900Boundary07936 screenA606900Rows07808_07936 :=
  screenA606900Block07808_07872.append screenA606900Block07872_07936

def screenA606900Rows07680_07936 : List CellEndpoint := screenA606900Rows07680_07808++screenA606900Rows07808_07936
theorem screenA606900Block07680_07936 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07680 screenA606900Boundary07936 screenA606900Rows07680_07936 :=
  screenA606900Block07680_07808.append screenA606900Block07808_07936

def screenA606900Rows07936_08000 : List CellEndpoint := screenA606900Rows07936_07968++screenA606900Rows07968_08000
theorem screenA606900Block07936_08000 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07936 screenA606900Boundary08000 screenA606900Rows07936_08000 :=
  screenA606900Block07936_07968.append screenA606900Block07968_08000

def screenA606900Rows08000_08064 : List CellEndpoint := screenA606900Rows08000_08032++screenA606900Rows08032_08064
theorem screenA606900Block08000_08064 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08000 screenA606900Boundary08064 screenA606900Rows08000_08064 :=
  screenA606900Block08000_08032.append screenA606900Block08032_08064

def screenA606900Rows07936_08064 : List CellEndpoint := screenA606900Rows07936_08000++screenA606900Rows08000_08064
theorem screenA606900Block07936_08064 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07936 screenA606900Boundary08064 screenA606900Rows07936_08064 :=
  screenA606900Block07936_08000.append screenA606900Block08000_08064

def screenA606900Rows08064_08128 : List CellEndpoint := screenA606900Rows08064_08096++screenA606900Rows08096_08128
theorem screenA606900Block08064_08128 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08064 screenA606900Boundary08128 screenA606900Rows08064_08128 :=
  screenA606900Block08064_08096.append screenA606900Block08096_08128

def screenA606900Rows08128_08192 : List CellEndpoint := screenA606900Rows08128_08160++screenA606900Rows08160_08192
theorem screenA606900Block08128_08192 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08128 screenA606900Boundary08192 screenA606900Rows08128_08192 :=
  screenA606900Block08128_08160.append screenA606900Block08160_08192

def screenA606900Rows08064_08192 : List CellEndpoint := screenA606900Rows08064_08128++screenA606900Rows08128_08192
theorem screenA606900Block08064_08192 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08064 screenA606900Boundary08192 screenA606900Rows08064_08192 :=
  screenA606900Block08064_08128.append screenA606900Block08128_08192

def screenA606900Rows07936_08192 : List CellEndpoint := screenA606900Rows07936_08064++screenA606900Rows08064_08192
theorem screenA606900Block07936_08192 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07936 screenA606900Boundary08192 screenA606900Rows07936_08192 :=
  screenA606900Block07936_08064.append screenA606900Block08064_08192

def screenA606900Rows07680_08192 : List CellEndpoint := screenA606900Rows07680_07936++screenA606900Rows07936_08192
theorem screenA606900Block07680_08192 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07680 screenA606900Boundary08192 screenA606900Rows07680_08192 :=
  screenA606900Block07680_07936.append screenA606900Block07936_08192

end V8.RealModel.ScreenGrid
