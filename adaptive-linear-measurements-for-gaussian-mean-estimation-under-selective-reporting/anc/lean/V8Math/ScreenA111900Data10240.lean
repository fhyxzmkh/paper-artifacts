import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows10240_10272 : List CellEndpoint := [
  ⟨3280545,3581952⟩,
  ⟨3280488,3581901⟩,
  ⟨3280432,3581850⟩,
  ⟨3280375,3581799⟩,
  ⟨3280319,3581748⟩,
  ⟨3280262,3581697⟩,
  ⟨3280206,3581646⟩,
  ⟨3280149,3581595⟩,
  ⟨3280093,3581544⟩,
  ⟨3280037,3581493⟩,
  ⟨3279980,3581442⟩,
  ⟨3279924,3581391⟩,
  ⟨3279867,3581340⟩,
  ⟨3279811,3581289⟩,
  ⟨3279754,3581239⟩,
  ⟨3279698,3581188⟩,
  ⟨3279642,3581137⟩,
  ⟨3279585,3581086⟩,
  ⟨3279529,3581035⟩,
  ⟨3279472,3580984⟩,
  ⟨3279416,3580933⟩,
  ⟨3279360,3580882⟩,
  ⟨3279303,3580831⟩,
  ⟨3279247,3580780⟩,
  ⟨3279190,3580729⟩,
  ⟨3279134,3580678⟩,
  ⟨3279078,3580627⟩,
  ⟨3279021,3580577⟩,
  ⟨3278965,3580526⟩,
  ⟨3278909,3580475⟩,
  ⟨3278852,3580424⟩,
  ⟨3278796,3580373⟩
]

theorem screenA111900Block10240_10272 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10240 screenA111900Boundary10272 screenA111900Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10240 screenA111900Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10272_10304 : List CellEndpoint := [
  ⟨3278740,3580322⟩,
  ⟨3278683,3580271⟩,
  ⟨3278627,3580220⟩,
  ⟨3278571,3580170⟩,
  ⟨3278514,3580119⟩,
  ⟨3278458,3580068⟩,
  ⟨3278402,3580017⟩,
  ⟨3278345,3579966⟩,
  ⟨3278289,3579915⟩,
  ⟨3278233,3579864⟩,
  ⟨3278176,3579814⟩,
  ⟨3278120,3579763⟩,
  ⟨3278064,3579712⟩,
  ⟨3278008,3579661⟩,
  ⟨3277951,3579610⟩,
  ⟨3277895,3579559⟩,
  ⟨3277839,3579509⟩,
  ⟨3277782,3579458⟩,
  ⟨3277726,3579407⟩,
  ⟨3277670,3579356⟩,
  ⟨3277614,3579305⟩,
  ⟨3277557,3579255⟩,
  ⟨3277501,3579204⟩,
  ⟨3277445,3579153⟩,
  ⟨3277389,3579102⟩,
  ⟨3277333,3579052⟩,
  ⟨3277276,3579001⟩,
  ⟨3277220,3578950⟩,
  ⟨3277164,3578899⟩,
  ⟨3277108,3578849⟩,
  ⟨3277051,3578798⟩,
  ⟨3276995,3578747⟩
]

theorem screenA111900Block10272_10304 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10272 screenA111900Boundary10304 screenA111900Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10272 screenA111900Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10304_10336 : List CellEndpoint := [
  ⟨3276939,3578696⟩,
  ⟨3276883,3578646⟩,
  ⟨3276827,3578595⟩,
  ⟨3276770,3578544⟩,
  ⟨3276714,3578493⟩,
  ⟨3276658,3578443⟩,
  ⟨3276602,3578392⟩,
  ⟨3276546,3578341⟩,
  ⟨3276490,3578291⟩,
  ⟨3276433,3578240⟩,
  ⟨3276377,3578189⟩,
  ⟨3276321,3578139⟩,
  ⟨3276265,3578088⟩,
  ⟨3276209,3578037⟩,
  ⟨3276153,3577986⟩,
  ⟨3276096,3577936⟩,
  ⟨3276040,3577885⟩,
  ⟨3275984,3577834⟩,
  ⟨3275928,3577784⟩,
  ⟨3275872,3577733⟩,
  ⟨3275816,3577682⟩,
  ⟨3275760,3577632⟩,
  ⟨3275704,3577581⟩,
  ⟨3275647,3577531⟩,
  ⟨3275591,3577480⟩,
  ⟨3275535,3577429⟩,
  ⟨3275479,3577379⟩,
  ⟨3275423,3577328⟩,
  ⟨3275367,3577277⟩,
  ⟨3275311,3577227⟩,
  ⟨3275255,3577176⟩,
  ⟨3275199,3577126⟩
]

theorem screenA111900Block10304_10336 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10304 screenA111900Boundary10336 screenA111900Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10304 screenA111900Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10336_10368 : List CellEndpoint := [
  ⟨3275143,3577075⟩,
  ⟨3275087,3577024⟩,
  ⟨3275030,3576974⟩,
  ⟨3274974,3576923⟩,
  ⟨3274918,3576873⟩,
  ⟨3274862,3576822⟩,
  ⟨3274806,3576771⟩,
  ⟨3274750,3576721⟩,
  ⟨3274694,3576670⟩,
  ⟨3274638,3576620⟩,
  ⟨3274582,3576569⟩,
  ⟨3274526,3576519⟩,
  ⟨3274470,3576468⟩,
  ⟨3274414,3576418⟩,
  ⟨3274358,3576367⟩,
  ⟨3274302,3576316⟩,
  ⟨3274246,3576266⟩,
  ⟨3274190,3576215⟩,
  ⟨3274134,3576165⟩,
  ⟨3274078,3576114⟩,
  ⟨3274022,3576064⟩,
  ⟨3273966,3576013⟩,
  ⟨3273910,3575963⟩,
  ⟨3273854,3575912⟩,
  ⟨3273798,3575862⟩,
  ⟨3273742,3575811⟩,
  ⟨3273686,3575761⟩,
  ⟨3273630,3575710⟩,
  ⟨3273574,3575660⟩,
  ⟨3273518,3575609⟩,
  ⟨3273462,3575559⟩,
  ⟨3273406,3575508⟩
]

theorem screenA111900Block10336_10368 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10336 screenA111900Boundary10368 screenA111900Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10336 screenA111900Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10368_10400 : List CellEndpoint := [
  ⟨3273350,3575458⟩,
  ⟨3273295,3575408⟩,
  ⟨3273239,3575357⟩,
  ⟨3273183,3575307⟩,
  ⟨3273127,3575256⟩,
  ⟨3273071,3575206⟩,
  ⟨3273015,3575155⟩,
  ⟨3272959,3575105⟩,
  ⟨3272903,3575054⟩,
  ⟨3272847,3575004⟩,
  ⟨3272791,3574954⟩,
  ⟨3272735,3574903⟩,
  ⟨3272680,3574853⟩,
  ⟨3272624,3574802⟩,
  ⟨3272568,3574752⟩,
  ⟨3272512,3574702⟩,
  ⟨3272456,3574651⟩,
  ⟨3272400,3574601⟩,
  ⟨3272344,3574550⟩,
  ⟨3272288,3574500⟩,
  ⟨3272233,3574450⟩,
  ⟨3272177,3574399⟩,
  ⟨3272121,3574349⟩,
  ⟨3272065,3574298⟩,
  ⟨3272009,3574248⟩,
  ⟨3271953,3574198⟩,
  ⟨3271898,3574147⟩,
  ⟨3271842,3574097⟩,
  ⟨3271786,3574047⟩,
  ⟨3271730,3573996⟩,
  ⟨3271674,3573946⟩,
  ⟨3271619,3573896⟩
]

theorem screenA111900Block10368_10400 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10368 screenA111900Boundary10400 screenA111900Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10368 screenA111900Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10400_10432 : List CellEndpoint := [
  ⟨3271563,3573845⟩,
  ⟨3271507,3573795⟩,
  ⟨3271451,3573745⟩,
  ⟨3271395,3573694⟩,
  ⟨3271340,3573644⟩,
  ⟨3271284,3573594⟩,
  ⟨3271228,3573543⟩,
  ⟨3271172,3573493⟩,
  ⟨3271116,3573443⟩,
  ⟨3271061,3573393⟩,
  ⟨3271005,3573342⟩,
  ⟨3270949,3573292⟩,
  ⟨3270893,3573242⟩,
  ⟨3270838,3573191⟩,
  ⟨3270782,3573141⟩,
  ⟨3270726,3573091⟩,
  ⟨3270670,3573041⟩,
  ⟨3270615,3572990⟩,
  ⟨3270559,3572940⟩,
  ⟨3270503,3572890⟩,
  ⟨3270447,3572840⟩,
  ⟨3270392,3572789⟩,
  ⟨3270336,3572739⟩,
  ⟨3270280,3572689⟩,
  ⟨3270225,3572639⟩,
  ⟨3270169,3572588⟩,
  ⟨3270113,3572538⟩,
  ⟨3270057,3572488⟩,
  ⟨3270002,3572438⟩,
  ⟨3269946,3572388⟩,
  ⟨3269890,3572337⟩,
  ⟨3269835,3572287⟩
]

theorem screenA111900Block10400_10432 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10400 screenA111900Boundary10432 screenA111900Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10400 screenA111900Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10432_10464 : List CellEndpoint := [
  ⟨3269779,3572237⟩,
  ⟨3269723,3572187⟩,
  ⟨3269668,3572137⟩,
  ⟨3269612,3572086⟩,
  ⟨3269556,3572036⟩,
  ⟨3269501,3571986⟩,
  ⟨3269445,3571936⟩,
  ⟨3269389,3571886⟩,
  ⟨3269334,3571836⟩,
  ⟨3269278,3571785⟩,
  ⟨3269222,3571735⟩,
  ⟨3269167,3571685⟩,
  ⟨3269111,3571635⟩,
  ⟨3269056,3571585⟩,
  ⟨3269000,3571535⟩,
  ⟨3268944,3571485⟩,
  ⟨3268889,3571434⟩,
  ⟨3268833,3571384⟩,
  ⟨3268778,3571334⟩,
  ⟨3268722,3571284⟩,
  ⟨3268666,3571234⟩,
  ⟨3268611,3571184⟩,
  ⟨3268555,3571134⟩,
  ⟨3268500,3571084⟩,
  ⟨3268444,3571034⟩,
  ⟨3268388,3570983⟩,
  ⟨3268333,3570933⟩,
  ⟨3268277,3570883⟩,
  ⟨3268222,3570833⟩,
  ⟨3268166,3570783⟩,
  ⟨3268111,3570733⟩,
  ⟨3268055,3570683⟩
]

theorem screenA111900Block10432_10464 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10432 screenA111900Boundary10464 screenA111900Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10432 screenA111900Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10464_10496 : List CellEndpoint := [
  ⟨3268000,3570633⟩,
  ⟨3267944,3570583⟩,
  ⟨3267888,3570533⟩,
  ⟨3267833,3570483⟩,
  ⟨3267777,3570433⟩,
  ⟨3267722,3570383⟩,
  ⟨3267666,3570333⟩,
  ⟨3267611,3570283⟩,
  ⟨3267555,3570233⟩,
  ⟨3267500,3570183⟩,
  ⟨3267444,3570133⟩,
  ⟨3267389,3570083⟩,
  ⟨3267333,3570033⟩,
  ⟨3267278,3569983⟩,
  ⟨3267222,3569933⟩,
  ⟨3267167,3569883⟩,
  ⟨3267111,3569833⟩,
  ⟨3267056,3569783⟩,
  ⟨3267000,3569733⟩,
  ⟨3266945,3569683⟩,
  ⟨3266890,3569633⟩,
  ⟨3266834,3569583⟩,
  ⟨3266779,3569533⟩,
  ⟨3266723,3569483⟩,
  ⟨3266668,3569433⟩,
  ⟨3266612,3569383⟩,
  ⟨3266557,3569333⟩,
  ⟨3266501,3569283⟩,
  ⟨3266446,3569233⟩,
  ⟨3266391,3569183⟩,
  ⟨3266335,3569133⟩,
  ⟨3266280,3569083⟩
]

theorem screenA111900Block10464_10496 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10464 screenA111900Boundary10496 screenA111900Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10464 screenA111900Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10496_10528 : List CellEndpoint := [
  ⟨3266224,3569033⟩,
  ⟨3266169,3568983⟩,
  ⟨3266114,3568933⟩,
  ⟨3266058,3568883⟩,
  ⟨3266003,3568833⟩,
  ⟨3265947,3568784⟩,
  ⟨3265892,3568734⟩,
  ⟨3265837,3568684⟩,
  ⟨3265781,3568634⟩,
  ⟨3265726,3568584⟩,
  ⟨3265670,3568534⟩,
  ⟨3265615,3568484⟩,
  ⟨3265560,3568434⟩,
  ⟨3265504,3568384⟩,
  ⟨3265449,3568335⟩,
  ⟨3265394,3568285⟩,
  ⟨3265338,3568235⟩,
  ⟨3265283,3568185⟩,
  ⟨3265228,3568135⟩,
  ⟨3265172,3568085⟩,
  ⟨3265117,3568035⟩,
  ⟨3265062,3567986⟩,
  ⟨3265006,3567936⟩,
  ⟨3264951,3567886⟩,
  ⟨3264896,3567836⟩,
  ⟨3264840,3567786⟩,
  ⟨3264785,3567736⟩,
  ⟨3264730,3567687⟩,
  ⟨3264674,3567637⟩,
  ⟨3264619,3567587⟩,
  ⟨3264564,3567537⟩,
  ⟨3264508,3567487⟩
]

theorem screenA111900Block10496_10528 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10496 screenA111900Boundary10528 screenA111900Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10496 screenA111900Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10528_10560 : List CellEndpoint := [
  ⟨3264453,3567438⟩,
  ⟨3264398,3567388⟩,
  ⟨3264343,3567338⟩,
  ⟨3264287,3567288⟩,
  ⟨3264232,3567238⟩,
  ⟨3264177,3567189⟩,
  ⟨3264121,3567139⟩,
  ⟨3264066,3567089⟩,
  ⟨3264011,3567039⟩,
  ⟨3263956,3566990⟩,
  ⟨3263900,3566940⟩,
  ⟨3263845,3566890⟩,
  ⟨3263790,3566840⟩,
  ⟨3263735,3566791⟩,
  ⟨3263680,3566741⟩,
  ⟨3263624,3566691⟩,
  ⟨3263569,3566641⟩,
  ⟨3263514,3566592⟩,
  ⟨3263459,3566542⟩,
  ⟨3263403,3566492⟩,
  ⟨3263348,3566443⟩,
  ⟨3263293,3566393⟩,
  ⟨3263238,3566343⟩,
  ⟨3263183,3566293⟩,
  ⟨3263127,3566244⟩,
  ⟨3263072,3566194⟩,
  ⟨3263017,3566144⟩,
  ⟨3262962,3566095⟩,
  ⟨3262907,3566045⟩,
  ⟨3262852,3565995⟩,
  ⟨3262796,3565946⟩,
  ⟨3262741,3565896⟩
]

theorem screenA111900Block10528_10560 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10528 screenA111900Boundary10560 screenA111900Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10528 screenA111900Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10560_10592 : List CellEndpoint := [
  ⟨3262686,3565846⟩,
  ⟨3262631,3565797⟩,
  ⟨3262576,3565747⟩,
  ⟨3262521,3565697⟩,
  ⟨3262465,3565648⟩,
  ⟨3262410,3565598⟩,
  ⟨3262355,3565548⟩,
  ⟨3262300,3565499⟩,
  ⟨3262245,3565449⟩,
  ⟨3262190,3565399⟩,
  ⟨3262135,3565350⟩,
  ⟨3262080,3565300⟩,
  ⟨3262025,3565251⟩,
  ⟨3261969,3565201⟩,
  ⟨3261914,3565151⟩,
  ⟨3261859,3565102⟩,
  ⟨3261804,3565052⟩,
  ⟨3261749,3565003⟩,
  ⟨3261694,3564953⟩,
  ⟨3261639,3564903⟩,
  ⟨3261584,3564854⟩,
  ⟨3261529,3564804⟩,
  ⟨3261474,3564755⟩,
  ⟨3261419,3564705⟩,
  ⟨3261364,3564656⟩,
  ⟨3261309,3564606⟩,
  ⟨3261254,3564556⟩,
  ⟨3261199,3564507⟩,
  ⟨3261143,3564457⟩,
  ⟨3261088,3564408⟩,
  ⟨3261033,3564358⟩,
  ⟨3260978,3564309⟩
]

theorem screenA111900Block10560_10592 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10560 screenA111900Boundary10592 screenA111900Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10560 screenA111900Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10592_10624 : List CellEndpoint := [
  ⟨3260923,3564259⟩,
  ⟨3260868,3564210⟩,
  ⟨3260813,3564160⟩,
  ⟨3260758,3564111⟩,
  ⟨3260703,3564061⟩,
  ⟨3260648,3564012⟩,
  ⟨3260593,3563962⟩,
  ⟨3260538,3563913⟩,
  ⟨3260483,3563863⟩,
  ⟨3260428,3563814⟩,
  ⟨3260373,3563764⟩,
  ⟨3260318,3563715⟩,
  ⟨3260263,3563665⟩,
  ⟨3260208,3563616⟩,
  ⟨3260153,3563566⟩,
  ⟨3260098,3563517⟩,
  ⟨3260043,3563467⟩,
  ⟨3259988,3563418⟩,
  ⟨3259933,3563368⟩,
  ⟨3259879,3563319⟩,
  ⟨3259824,3563269⟩,
  ⟨3259769,3563220⟩,
  ⟨3259714,3563170⟩,
  ⟨3259659,3563121⟩,
  ⟨3259604,3563072⟩,
  ⟨3259549,3563022⟩,
  ⟨3259494,3562973⟩,
  ⟨3259439,3562923⟩,
  ⟨3259384,3562874⟩,
  ⟨3259329,3562824⟩,
  ⟨3259274,3562775⟩,
  ⟨3259219,3562726⟩
]

theorem screenA111900Block10592_10624 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10592 screenA111900Boundary10624 screenA111900Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10592 screenA111900Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10624_10656 : List CellEndpoint := [
  ⟨3259164,3562676⟩,
  ⟨3259110,3562627⟩,
  ⟨3259055,3562577⟩,
  ⟨3259000,3562528⟩,
  ⟨3258945,3562479⟩,
  ⟨3258890,3562429⟩,
  ⟨3258835,3562380⟩,
  ⟨3258780,3562330⟩,
  ⟨3258725,3562281⟩,
  ⟨3258670,3562232⟩,
  ⟨3258616,3562182⟩,
  ⟨3258561,3562133⟩,
  ⟨3258506,3562084⟩,
  ⟨3258451,3562034⟩,
  ⟨3258396,3561985⟩,
  ⟨3258341,3561936⟩,
  ⟨3258286,3561886⟩,
  ⟨3258232,3561837⟩,
  ⟨3258177,3561788⟩,
  ⟨3258122,3561738⟩,
  ⟨3258067,3561689⟩,
  ⟨3258012,3561640⟩,
  ⟨3257957,3561590⟩,
  ⟨3257903,3561541⟩,
  ⟨3257848,3561492⟩,
  ⟨3257793,3561442⟩,
  ⟨3257738,3561393⟩,
  ⟨3257683,3561344⟩,
  ⟨3257629,3561294⟩,
  ⟨3257574,3561245⟩,
  ⟨3257519,3561196⟩,
  ⟨3257464,3561147⟩
]

theorem screenA111900Block10624_10656 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10624 screenA111900Boundary10656 screenA111900Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10624 screenA111900Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10656_10688 : List CellEndpoint := [
  ⟨3257409,3561097⟩,
  ⟨3257355,3561048⟩,
  ⟨3257300,3560999⟩,
  ⟨3257245,3560950⟩,
  ⟨3257190,3560900⟩,
  ⟨3257136,3560851⟩,
  ⟨3257081,3560802⟩,
  ⟨3257026,3560753⟩,
  ⟨3256971,3560703⟩,
  ⟨3256917,3560654⟩,
  ⟨3256862,3560605⟩,
  ⟨3256807,3560556⟩,
  ⟨3256752,3560506⟩,
  ⟨3256698,3560457⟩,
  ⟨3256643,3560408⟩,
  ⟨3256588,3560359⟩,
  ⟨3256534,3560309⟩,
  ⟨3256479,3560260⟩,
  ⟨3256424,3560211⟩,
  ⟨3256369,3560162⟩,
  ⟨3256315,3560113⟩,
  ⟨3256260,3560063⟩,
  ⟨3256205,3560014⟩,
  ⟨3256151,3559965⟩,
  ⟨3256096,3559916⟩,
  ⟨3256041,3559867⟩,
  ⟨3255987,3559818⟩,
  ⟨3255932,3559768⟩,
  ⟨3255877,3559719⟩,
  ⟨3255823,3559670⟩,
  ⟨3255768,3559621⟩,
  ⟨3255713,3559572⟩
]

theorem screenA111900Block10656_10688 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10656 screenA111900Boundary10688 screenA111900Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10656 screenA111900Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10688_10720 : List CellEndpoint := [
  ⟨3255659,3559523⟩,
  ⟨3255604,3559473⟩,
  ⟨3255549,3559424⟩,
  ⟨3255495,3559375⟩,
  ⟨3255440,3559326⟩,
  ⟨3255386,3559277⟩,
  ⟨3255331,3559228⟩,
  ⟨3255276,3559179⟩,
  ⟨3255222,3559130⟩,
  ⟨3255167,3559080⟩,
  ⟨3255112,3559031⟩,
  ⟨3255058,3558982⟩,
  ⟨3255003,3558933⟩,
  ⟨3254949,3558884⟩,
  ⟨3254894,3558835⟩,
  ⟨3254839,3558786⟩,
  ⟨3254785,3558737⟩,
  ⟨3254730,3558688⟩,
  ⟨3254676,3558639⟩,
  ⟨3254621,3558590⟩,
  ⟨3254567,3558540⟩,
  ⟨3254512,3558491⟩,
  ⟨3254457,3558442⟩,
  ⟨3254403,3558393⟩,
  ⟨3254348,3558344⟩,
  ⟨3254294,3558295⟩,
  ⟨3254239,3558246⟩,
  ⟨3254185,3558197⟩,
  ⟨3254130,3558148⟩,
  ⟨3254076,3558099⟩,
  ⟨3254021,3558050⟩,
  ⟨3253967,3558001⟩
]

theorem screenA111900Block10688_10720 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10688 screenA111900Boundary10720 screenA111900Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10688 screenA111900Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10720_10752 : List CellEndpoint := [
  ⟨3253912,3557952⟩,
  ⟨3253858,3557903⟩,
  ⟨3253803,3557854⟩,
  ⟨3253749,3557805⟩,
  ⟨3253694,3557756⟩,
  ⟨3253640,3557707⟩,
  ⟨3253585,3557658⟩,
  ⟨3253531,3557609⟩,
  ⟨3253476,3557560⟩,
  ⟨3253422,3557511⟩,
  ⟨3253367,3557462⟩,
  ⟨3253313,3557413⟩,
  ⟨3253258,3557364⟩,
  ⟨3253204,3557315⟩,
  ⟨3253149,3557266⟩,
  ⟨3253095,3557217⟩,
  ⟨3253040,3557168⟩,
  ⟨3252986,3557119⟩,
  ⟨3252931,3557070⟩,
  ⟨3252877,3557021⟩,
  ⟨3252822,3556972⟩,
  ⟨3252768,3556923⟩,
  ⟨3252713,3556875⟩,
  ⟨3252659,3556826⟩,
  ⟨3252605,3556777⟩,
  ⟨3252550,3556728⟩,
  ⟨3252496,3556679⟩,
  ⟨3252441,3556630⟩,
  ⟨3252387,3556581⟩,
  ⟨3252332,3556532⟩,
  ⟨3252278,3556483⟩,
  ⟨3252224,3556434⟩
]

theorem screenA111900Block10720_10752 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10720 screenA111900Boundary10752 screenA111900Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 10720 screenA111900Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows10240_10304 : List CellEndpoint := screenA111900Rows10240_10272++screenA111900Rows10272_10304
theorem screenA111900Block10240_10304 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10240 screenA111900Boundary10304 screenA111900Rows10240_10304 :=
  screenA111900Block10240_10272.append screenA111900Block10272_10304

def screenA111900Rows10304_10368 : List CellEndpoint := screenA111900Rows10304_10336++screenA111900Rows10336_10368
theorem screenA111900Block10304_10368 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10304 screenA111900Boundary10368 screenA111900Rows10304_10368 :=
  screenA111900Block10304_10336.append screenA111900Block10336_10368

def screenA111900Rows10240_10368 : List CellEndpoint := screenA111900Rows10240_10304++screenA111900Rows10304_10368
theorem screenA111900Block10240_10368 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10240 screenA111900Boundary10368 screenA111900Rows10240_10368 :=
  screenA111900Block10240_10304.append screenA111900Block10304_10368

def screenA111900Rows10368_10432 : List CellEndpoint := screenA111900Rows10368_10400++screenA111900Rows10400_10432
theorem screenA111900Block10368_10432 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10368 screenA111900Boundary10432 screenA111900Rows10368_10432 :=
  screenA111900Block10368_10400.append screenA111900Block10400_10432

def screenA111900Rows10432_10496 : List CellEndpoint := screenA111900Rows10432_10464++screenA111900Rows10464_10496
theorem screenA111900Block10432_10496 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10432 screenA111900Boundary10496 screenA111900Rows10432_10496 :=
  screenA111900Block10432_10464.append screenA111900Block10464_10496

def screenA111900Rows10368_10496 : List CellEndpoint := screenA111900Rows10368_10432++screenA111900Rows10432_10496
theorem screenA111900Block10368_10496 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10368 screenA111900Boundary10496 screenA111900Rows10368_10496 :=
  screenA111900Block10368_10432.append screenA111900Block10432_10496

def screenA111900Rows10240_10496 : List CellEndpoint := screenA111900Rows10240_10368++screenA111900Rows10368_10496
theorem screenA111900Block10240_10496 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10240 screenA111900Boundary10496 screenA111900Rows10240_10496 :=
  screenA111900Block10240_10368.append screenA111900Block10368_10496

def screenA111900Rows10496_10560 : List CellEndpoint := screenA111900Rows10496_10528++screenA111900Rows10528_10560
theorem screenA111900Block10496_10560 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10496 screenA111900Boundary10560 screenA111900Rows10496_10560 :=
  screenA111900Block10496_10528.append screenA111900Block10528_10560

def screenA111900Rows10560_10624 : List CellEndpoint := screenA111900Rows10560_10592++screenA111900Rows10592_10624
theorem screenA111900Block10560_10624 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10560 screenA111900Boundary10624 screenA111900Rows10560_10624 :=
  screenA111900Block10560_10592.append screenA111900Block10592_10624

def screenA111900Rows10496_10624 : List CellEndpoint := screenA111900Rows10496_10560++screenA111900Rows10560_10624
theorem screenA111900Block10496_10624 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10496 screenA111900Boundary10624 screenA111900Rows10496_10624 :=
  screenA111900Block10496_10560.append screenA111900Block10560_10624

def screenA111900Rows10624_10688 : List CellEndpoint := screenA111900Rows10624_10656++screenA111900Rows10656_10688
theorem screenA111900Block10624_10688 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10624 screenA111900Boundary10688 screenA111900Rows10624_10688 :=
  screenA111900Block10624_10656.append screenA111900Block10656_10688

def screenA111900Rows10688_10752 : List CellEndpoint := screenA111900Rows10688_10720++screenA111900Rows10720_10752
theorem screenA111900Block10688_10752 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10688 screenA111900Boundary10752 screenA111900Rows10688_10752 :=
  screenA111900Block10688_10720.append screenA111900Block10720_10752

def screenA111900Rows10624_10752 : List CellEndpoint := screenA111900Rows10624_10688++screenA111900Rows10688_10752
theorem screenA111900Block10624_10752 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10624 screenA111900Boundary10752 screenA111900Rows10624_10752 :=
  screenA111900Block10624_10688.append screenA111900Block10688_10752

def screenA111900Rows10496_10752 : List CellEndpoint := screenA111900Rows10496_10624++screenA111900Rows10624_10752
theorem screenA111900Block10496_10752 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10496 screenA111900Boundary10752 screenA111900Rows10496_10752 :=
  screenA111900Block10496_10624.append screenA111900Block10624_10752

def screenA111900Rows10240_10752 : List CellEndpoint := screenA111900Rows10240_10496++screenA111900Rows10496_10752
theorem screenA111900Block10240_10752 : GridCertificateBlock screenA111900Parameters screenA111900Boundary10240 screenA111900Boundary10752 screenA111900Rows10240_10752 :=
  screenA111900Block10240_10496.append screenA111900Block10496_10752

end V8.RealModel.ScreenGrid
