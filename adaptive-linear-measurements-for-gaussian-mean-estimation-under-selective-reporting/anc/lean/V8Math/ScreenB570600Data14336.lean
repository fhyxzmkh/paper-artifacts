import V8Math.ScreenB570600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB570600Rows14336_14368 : List CellEndpoint := [
  ⟨3563781,3848589⟩,
  ⟨3563742,3848555⟩,
  ⟨3563704,3848520⟩,
  ⟨3563666,3848486⟩,
  ⟨3563628,3848452⟩,
  ⟨3563590,3848418⟩,
  ⟨3563552,3848384⟩,
  ⟨3563514,3848349⟩,
  ⟨3563475,3848315⟩,
  ⟨3563437,3848281⟩,
  ⟨3563399,3848247⟩,
  ⟨3563361,3848213⟩,
  ⟨3563323,3848179⟩,
  ⟨3563285,3848145⟩,
  ⟨3563247,3848110⟩,
  ⟨3563209,3848076⟩,
  ⟨3563171,3848042⟩,
  ⟨3563132,3848008⟩,
  ⟨3563094,3847974⟩,
  ⟨3563056,3847940⟩,
  ⟨3563018,3847905⟩,
  ⟨3562980,3847871⟩,
  ⟨3562942,3847837⟩,
  ⟨3562904,3847803⟩,
  ⟨3562866,3847769⟩,
  ⟨3562828,3847735⟩,
  ⟨3562790,3847701⟩,
  ⟨3562752,3847667⟩,
  ⟨3562713,3847632⟩,
  ⟨3562675,3847598⟩,
  ⟨3562637,3847564⟩,
  ⟨3562599,3847530⟩
]

theorem screenB570600Block14336_14368 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14336 screenB570600Boundary14368 screenB570600Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14336 screenB570600Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14368_14400 : List CellEndpoint := [
  ⟨3562561,3847496⟩,
  ⟨3562523,3847462⟩,
  ⟨3562485,3847428⟩,
  ⟨3562447,3847394⟩,
  ⟨3562409,3847360⟩,
  ⟨3562371,3847325⟩,
  ⟨3562333,3847291⟩,
  ⟨3562295,3847257⟩,
  ⟨3562257,3847223⟩,
  ⟨3562219,3847189⟩,
  ⟨3562180,3847155⟩,
  ⟨3562142,3847121⟩,
  ⟨3562104,3847087⟩,
  ⟨3562066,3847053⟩,
  ⟨3562028,3847019⟩,
  ⟨3561990,3846985⟩,
  ⟨3561952,3846950⟩,
  ⟨3561914,3846916⟩,
  ⟨3561876,3846882⟩,
  ⟨3561838,3846848⟩,
  ⟨3561800,3846814⟩,
  ⟨3561762,3846780⟩,
  ⟨3561724,3846746⟩,
  ⟨3561686,3846712⟩,
  ⟨3561648,3846678⟩,
  ⟨3561610,3846644⟩,
  ⟨3561572,3846610⟩,
  ⟨3561534,3846576⟩,
  ⟨3561496,3846542⟩,
  ⟨3561458,3846508⟩,
  ⟨3561420,3846474⟩,
  ⟨3561382,3846439⟩
]

theorem screenB570600Block14368_14400 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14368 screenB570600Boundary14400 screenB570600Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14368 screenB570600Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14400_14432 : List CellEndpoint := [
  ⟨3561344,3846405⟩,
  ⟨3561306,3846371⟩,
  ⟨3561268,3846337⟩,
  ⟨3561230,3846303⟩,
  ⟨3561192,3846269⟩,
  ⟨3561154,3846235⟩,
  ⟨3561116,3846201⟩,
  ⟨3561078,3846167⟩,
  ⟨3561040,3846133⟩,
  ⟨3561002,3846099⟩,
  ⟨3560964,3846065⟩,
  ⟨3560926,3846031⟩,
  ⟨3560888,3845997⟩,
  ⟨3560850,3845963⟩,
  ⟨3560812,3845929⟩,
  ⟨3560774,3845895⟩,
  ⟨3560736,3845861⟩,
  ⟨3560698,3845827⟩,
  ⟨3560660,3845793⟩,
  ⟨3560622,3845759⟩,
  ⟨3560584,3845725⟩,
  ⟨3560546,3845691⟩,
  ⟨3560508,3845657⟩,
  ⟨3560470,3845623⟩,
  ⟨3560432,3845589⟩,
  ⟨3560394,3845555⟩,
  ⟨3560356,3845521⟩,
  ⟨3560318,3845487⟩,
  ⟨3560280,3845453⟩,
  ⟨3560242,3845419⟩,
  ⟨3560204,3845385⟩,
  ⟨3560166,3845351⟩
]

theorem screenB570600Block14400_14432 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14400 screenB570600Boundary14432 screenB570600Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14400 screenB570600Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14432_14464 : List CellEndpoint := [
  ⟨3560129,3845317⟩,
  ⟨3560091,3845283⟩,
  ⟨3560053,3845249⟩,
  ⟨3560015,3845215⟩,
  ⟨3559977,3845181⟩,
  ⟨3559939,3845147⟩,
  ⟨3559901,3845113⟩,
  ⟨3559863,3845079⟩,
  ⟨3559825,3845045⟩,
  ⟨3559787,3845011⟩,
  ⟨3559749,3844977⟩,
  ⟨3559711,3844943⟩,
  ⟨3559673,3844909⟩,
  ⟨3559635,3844875⟩,
  ⟨3559598,3844841⟩,
  ⟨3559560,3844808⟩,
  ⟨3559522,3844774⟩,
  ⟨3559484,3844740⟩,
  ⟨3559446,3844706⟩,
  ⟨3559408,3844672⟩,
  ⟨3559370,3844638⟩,
  ⟨3559332,3844604⟩,
  ⟨3559294,3844570⟩,
  ⟨3559256,3844536⟩,
  ⟨3559218,3844502⟩,
  ⟨3559181,3844468⟩,
  ⟨3559143,3844434⟩,
  ⟨3559105,3844400⟩,
  ⟨3559067,3844366⟩,
  ⟨3559029,3844332⟩,
  ⟨3558991,3844299⟩,
  ⟨3558953,3844265⟩
]

theorem screenB570600Block14432_14464 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14432 screenB570600Boundary14464 screenB570600Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14432 screenB570600Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14464_14496 : List CellEndpoint := [
  ⟨3558915,3844231⟩,
  ⟨3558877,3844197⟩,
  ⟨3558840,3844163⟩,
  ⟨3558802,3844129⟩,
  ⟨3558764,3844095⟩,
  ⟨3558726,3844061⟩,
  ⟨3558688,3844027⟩,
  ⟨3558650,3843993⟩,
  ⟨3558612,3843959⟩,
  ⟨3558574,3843926⟩,
  ⟨3558537,3843892⟩,
  ⟨3558499,3843858⟩,
  ⟨3558461,3843824⟩,
  ⟨3558423,3843790⟩,
  ⟨3558385,3843756⟩,
  ⟨3558347,3843722⟩,
  ⟨3558309,3843688⟩,
  ⟨3558272,3843655⟩,
  ⟨3558234,3843621⟩,
  ⟨3558196,3843587⟩,
  ⟨3558158,3843553⟩,
  ⟨3558120,3843519⟩,
  ⟨3558082,3843485⟩,
  ⟨3558045,3843451⟩,
  ⟨3558007,3843417⟩,
  ⟨3557969,3843384⟩,
  ⟨3557931,3843350⟩,
  ⟨3557893,3843316⟩,
  ⟨3557855,3843282⟩,
  ⟨3557818,3843248⟩,
  ⟨3557780,3843214⟩,
  ⟨3557742,3843180⟩
]

theorem screenB570600Block14464_14496 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14464 screenB570600Boundary14496 screenB570600Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14464 screenB570600Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14496_14528 : List CellEndpoint := [
  ⟨3557704,3843147⟩,
  ⟨3557666,3843113⟩,
  ⟨3557629,3843079⟩,
  ⟨3557591,3843045⟩,
  ⟨3557553,3843011⟩,
  ⟨3557515,3842977⟩,
  ⟨3557477,3842944⟩,
  ⟨3557440,3842910⟩,
  ⟨3557402,3842876⟩,
  ⟨3557364,3842842⟩,
  ⟨3557326,3842808⟩,
  ⟨3557288,3842774⟩,
  ⟨3557251,3842741⟩,
  ⟨3557213,3842707⟩,
  ⟨3557175,3842673⟩,
  ⟨3557137,3842639⟩,
  ⟨3557099,3842605⟩,
  ⟨3557062,3842571⟩,
  ⟨3557024,3842538⟩,
  ⟨3556986,3842504⟩,
  ⟨3556948,3842470⟩,
  ⟨3556911,3842436⟩,
  ⟨3556873,3842402⟩,
  ⟨3556835,3842369⟩,
  ⟨3556797,3842335⟩,
  ⟨3556760,3842301⟩,
  ⟨3556722,3842267⟩,
  ⟨3556684,3842233⟩,
  ⟨3556646,3842200⟩,
  ⟨3556608,3842166⟩,
  ⟨3556571,3842132⟩,
  ⟨3556533,3842098⟩
]

theorem screenB570600Block14496_14528 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14496 screenB570600Boundary14528 screenB570600Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14496 screenB570600Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14528_14560 : List CellEndpoint := [
  ⟨3556495,3842065⟩,
  ⟨3556457,3842031⟩,
  ⟨3556420,3841997⟩,
  ⟨3556382,3841963⟩,
  ⟨3556344,3841929⟩,
  ⟨3556306,3841896⟩,
  ⟨3556269,3841862⟩,
  ⟨3556231,3841828⟩,
  ⟨3556193,3841794⟩,
  ⟨3556156,3841761⟩,
  ⟨3556118,3841727⟩,
  ⟨3556080,3841693⟩,
  ⟨3556042,3841659⟩,
  ⟨3556005,3841626⟩,
  ⟨3555967,3841592⟩,
  ⟨3555929,3841558⟩,
  ⟨3555891,3841524⟩,
  ⟨3555854,3841491⟩,
  ⟨3555816,3841457⟩,
  ⟨3555778,3841423⟩,
  ⟨3555741,3841389⟩,
  ⟨3555703,3841356⟩,
  ⟨3555665,3841322⟩,
  ⟨3555627,3841288⟩,
  ⟨3555590,3841254⟩,
  ⟨3555552,3841221⟩,
  ⟨3555514,3841187⟩,
  ⟨3555477,3841153⟩,
  ⟨3555439,3841119⟩,
  ⟨3555401,3841086⟩,
  ⟨3555364,3841052⟩,
  ⟨3555326,3841018⟩
]

theorem screenB570600Block14528_14560 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14528 screenB570600Boundary14560 screenB570600Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14528 screenB570600Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14560_14592 : List CellEndpoint := [
  ⟨3555288,3840985⟩,
  ⟨3555251,3840951⟩,
  ⟨3555213,3840917⟩,
  ⟨3555175,3840883⟩,
  ⟨3555137,3840850⟩,
  ⟨3555100,3840816⟩,
  ⟨3555062,3840782⟩,
  ⟨3555024,3840749⟩,
  ⟨3554987,3840715⟩,
  ⟨3554949,3840681⟩,
  ⟨3554911,3840648⟩,
  ⟨3554874,3840614⟩,
  ⟨3554836,3840580⟩,
  ⟨3554798,3840546⟩,
  ⟨3554761,3840513⟩,
  ⟨3554723,3840479⟩,
  ⟨3554686,3840445⟩,
  ⟨3554648,3840412⟩,
  ⟨3554610,3840378⟩,
  ⟨3554573,3840344⟩,
  ⟨3554535,3840311⟩,
  ⟨3554497,3840277⟩,
  ⟨3554460,3840243⟩,
  ⟨3554422,3840210⟩,
  ⟨3554384,3840176⟩,
  ⟨3554347,3840142⟩,
  ⟨3554309,3840109⟩,
  ⟨3554271,3840075⟩,
  ⟨3554234,3840041⟩,
  ⟨3554196,3840008⟩,
  ⟨3554159,3839974⟩,
  ⟨3554121,3839940⟩
]

theorem screenB570600Block14560_14592 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14560 screenB570600Boundary14592 screenB570600Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14560 screenB570600Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14592_14624 : List CellEndpoint := [
  ⟨3554083,3839907⟩,
  ⟨3554046,3839873⟩,
  ⟨3554008,3839839⟩,
  ⟨3553971,3839806⟩,
  ⟨3553933,3839772⟩,
  ⟨3553895,3839739⟩,
  ⟨3553858,3839705⟩,
  ⟨3553820,3839671⟩,
  ⟨3553783,3839638⟩,
  ⟨3553745,3839604⟩,
  ⟨3553707,3839570⟩,
  ⟨3553670,3839537⟩,
  ⟨3553632,3839503⟩,
  ⟨3553595,3839470⟩,
  ⟨3553557,3839436⟩,
  ⟨3553519,3839402⟩,
  ⟨3553482,3839369⟩,
  ⟨3553444,3839335⟩,
  ⟨3553407,3839301⟩,
  ⟨3553369,3839268⟩,
  ⟨3553331,3839234⟩,
  ⟨3553294,3839201⟩,
  ⟨3553256,3839167⟩,
  ⟨3553219,3839133⟩,
  ⟨3553181,3839100⟩,
  ⟨3553144,3839066⟩,
  ⟨3553106,3839033⟩,
  ⟨3553068,3838999⟩,
  ⟨3553031,3838965⟩,
  ⟨3552993,3838932⟩,
  ⟨3552956,3838898⟩,
  ⟨3552918,3838865⟩
]

theorem screenB570600Block14592_14624 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14592 screenB570600Boundary14624 screenB570600Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14592 screenB570600Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14624_14656 : List CellEndpoint := [
  ⟨3552881,3838831⟩,
  ⟨3552843,3838797⟩,
  ⟨3552806,3838764⟩,
  ⟨3552768,3838730⟩,
  ⟨3552730,3838697⟩,
  ⟨3552693,3838663⟩,
  ⟨3552655,3838630⟩,
  ⟨3552618,3838596⟩,
  ⟨3552580,3838562⟩,
  ⟨3552543,3838529⟩,
  ⟨3552505,3838495⟩,
  ⟨3552468,3838462⟩,
  ⟨3552430,3838428⟩,
  ⟨3552393,3838395⟩,
  ⟨3552355,3838361⟩,
  ⟨3552318,3838328⟩,
  ⟨3552280,3838294⟩,
  ⟨3552242,3838260⟩,
  ⟨3552205,3838227⟩,
  ⟨3552167,3838193⟩,
  ⟨3552130,3838160⟩,
  ⟨3552092,3838126⟩,
  ⟨3552055,3838093⟩,
  ⟨3552017,3838059⟩,
  ⟨3551980,3838026⟩,
  ⟨3551942,3837992⟩,
  ⟨3551905,3837959⟩,
  ⟨3551867,3837925⟩,
  ⟨3551830,3837891⟩,
  ⟨3551792,3837858⟩,
  ⟨3551755,3837824⟩,
  ⟨3551717,3837791⟩
]

theorem screenB570600Block14624_14656 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14624 screenB570600Boundary14656 screenB570600Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14624 screenB570600Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14656_14688 : List CellEndpoint := [
  ⟨3551680,3837757⟩,
  ⟨3551642,3837724⟩,
  ⟨3551605,3837690⟩,
  ⟨3551567,3837657⟩,
  ⟨3551530,3837623⟩,
  ⟨3551492,3837590⟩,
  ⟨3551455,3837556⟩,
  ⟨3551418,3837523⟩,
  ⟨3551380,3837489⟩,
  ⟨3551343,3837456⟩,
  ⟨3551305,3837422⟩,
  ⟨3551268,3837389⟩,
  ⟨3551230,3837355⟩,
  ⟨3551193,3837322⟩,
  ⟨3551155,3837288⟩,
  ⟨3551118,3837255⟩,
  ⟨3551080,3837221⟩,
  ⟨3551043,3837188⟩,
  ⟨3551005,3837154⟩,
  ⟨3550968,3837121⟩,
  ⟨3550930,3837087⟩,
  ⟨3550893,3837054⟩,
  ⟨3550856,3837020⟩,
  ⟨3550818,3836987⟩,
  ⟨3550781,3836954⟩,
  ⟨3550743,3836920⟩,
  ⟨3550706,3836887⟩,
  ⟨3550668,3836853⟩,
  ⟨3550631,3836820⟩,
  ⟨3550593,3836786⟩,
  ⟨3550556,3836753⟩,
  ⟨3550519,3836719⟩
]

theorem screenB570600Block14656_14688 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14656 screenB570600Boundary14688 screenB570600Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14656 screenB570600Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14688_14720 : List CellEndpoint := [
  ⟨3550481,3836686⟩,
  ⟨3550444,3836652⟩,
  ⟨3550406,3836619⟩,
  ⟨3550369,3836585⟩,
  ⟨3550331,3836552⟩,
  ⟨3550294,3836519⟩,
  ⟨3550257,3836485⟩,
  ⟨3550219,3836452⟩,
  ⟨3550182,3836418⟩,
  ⟨3550144,3836385⟩,
  ⟨3550107,3836351⟩,
  ⟨3550069,3836318⟩,
  ⟨3550032,3836284⟩,
  ⟨3549995,3836251⟩,
  ⟨3549957,3836218⟩,
  ⟨3549920,3836184⟩,
  ⟨3549882,3836151⟩,
  ⟨3549845,3836117⟩,
  ⟨3549808,3836084⟩,
  ⟨3549770,3836051⟩,
  ⟨3549733,3836017⟩,
  ⟨3549695,3835984⟩,
  ⟨3549658,3835950⟩,
  ⟨3549621,3835917⟩,
  ⟨3549583,3835883⟩,
  ⟨3549546,3835850⟩,
  ⟨3549509,3835817⟩,
  ⟨3549471,3835783⟩,
  ⟨3549434,3835750⟩,
  ⟨3549396,3835716⟩,
  ⟨3549359,3835683⟩,
  ⟨3549322,3835650⟩
]

theorem screenB570600Block14688_14720 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14688 screenB570600Boundary14720 screenB570600Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14688 screenB570600Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14720_14752 : List CellEndpoint := [
  ⟨3549284,3835616⟩,
  ⟨3549247,3835583⟩,
  ⟨3549210,3835550⟩,
  ⟨3549172,3835516⟩,
  ⟨3549135,3835483⟩,
  ⟨3549098,3835449⟩,
  ⟨3549060,3835416⟩,
  ⟨3549023,3835383⟩,
  ⟨3548986,3835349⟩,
  ⟨3548948,3835316⟩,
  ⟨3548911,3835282⟩,
  ⟨3548873,3835249⟩,
  ⟨3548836,3835216⟩,
  ⟨3548799,3835182⟩,
  ⟨3548761,3835149⟩,
  ⟨3548724,3835116⟩,
  ⟨3548687,3835082⟩,
  ⟨3548649,3835049⟩,
  ⟨3548612,3835016⟩,
  ⟨3548575,3834982⟩,
  ⟨3548537,3834949⟩,
  ⟨3548500,3834916⟩,
  ⟨3548463,3834882⟩,
  ⟨3548426,3834849⟩,
  ⟨3548388,3834816⟩,
  ⟨3548351,3834782⟩,
  ⟨3548314,3834749⟩,
  ⟨3548276,3834715⟩,
  ⟨3548239,3834682⟩,
  ⟨3548202,3834649⟩,
  ⟨3548164,3834615⟩,
  ⟨3548127,3834582⟩
]

theorem screenB570600Block14720_14752 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14720 screenB570600Boundary14752 screenB570600Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14720 screenB570600Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14752_14784 : List CellEndpoint := [
  ⟨3548090,3834549⟩,
  ⟨3548052,3834516⟩,
  ⟨3548015,3834482⟩,
  ⟨3547978,3834449⟩,
  ⟨3547941,3834416⟩,
  ⟨3547903,3834382⟩,
  ⟨3547866,3834349⟩,
  ⟨3547829,3834316⟩,
  ⟨3547791,3834282⟩,
  ⟨3547754,3834249⟩,
  ⟨3547717,3834216⟩,
  ⟨3547680,3834182⟩,
  ⟨3547642,3834149⟩,
  ⟨3547605,3834116⟩,
  ⟨3547568,3834082⟩,
  ⟨3547531,3834049⟩,
  ⟨3547493,3834016⟩,
  ⟨3547456,3833983⟩,
  ⟨3547419,3833949⟩,
  ⟨3547381,3833916⟩,
  ⟨3547344,3833883⟩,
  ⟨3547307,3833849⟩,
  ⟨3547270,3833816⟩,
  ⟨3547232,3833783⟩,
  ⟨3547195,3833750⟩,
  ⟨3547158,3833716⟩,
  ⟨3547121,3833683⟩,
  ⟨3547083,3833650⟩,
  ⟨3547046,3833616⟩,
  ⟨3547009,3833583⟩,
  ⟨3546972,3833550⟩,
  ⟨3546934,3833517⟩
]

theorem screenB570600Block14752_14784 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14752 screenB570600Boundary14784 screenB570600Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14752 screenB570600Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14784_14816 : List CellEndpoint := [
  ⟨3546897,3833483⟩,
  ⟨3546860,3833450⟩,
  ⟨3546823,3833417⟩,
  ⟨3546785,3833384⟩,
  ⟨3546748,3833350⟩,
  ⟨3546711,3833317⟩,
  ⟨3546674,3833284⟩,
  ⟨3546637,3833251⟩,
  ⟨3546599,3833217⟩,
  ⟨3546562,3833184⟩,
  ⟨3546525,3833151⟩,
  ⟨3546488,3833118⟩,
  ⟨3546450,3833084⟩,
  ⟨3546413,3833051⟩,
  ⟨3546376,3833018⟩,
  ⟨3546339,3832985⟩,
  ⟨3546302,3832951⟩,
  ⟨3546264,3832918⟩,
  ⟨3546227,3832885⟩,
  ⟨3546190,3832852⟩,
  ⟨3546153,3832819⟩,
  ⟨3546116,3832785⟩,
  ⟨3546078,3832752⟩,
  ⟨3546041,3832719⟩,
  ⟨3546004,3832686⟩,
  ⟨3545967,3832652⟩,
  ⟨3545930,3832619⟩,
  ⟨3545892,3832586⟩,
  ⟨3545855,3832553⟩,
  ⟨3545818,3832520⟩,
  ⟨3545781,3832486⟩,
  ⟨3545744,3832453⟩
]

theorem screenB570600Block14784_14816 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14784 screenB570600Boundary14816 screenB570600Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14784 screenB570600Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14816_14848 : List CellEndpoint := [
  ⟨3545706,3832420⟩,
  ⟨3545669,3832387⟩,
  ⟨3545632,3832354⟩,
  ⟨3545595,3832320⟩,
  ⟨3545558,3832287⟩,
  ⟨3545521,3832254⟩,
  ⟨3545483,3832221⟩,
  ⟨3545446,3832188⟩,
  ⟨3545409,3832155⟩,
  ⟨3545372,3832121⟩,
  ⟨3545335,3832088⟩,
  ⟨3545298,3832055⟩,
  ⟨3545260,3832022⟩,
  ⟨3545223,3831989⟩,
  ⟨3545186,3831955⟩,
  ⟨3545149,3831922⟩,
  ⟨3545112,3831889⟩,
  ⟨3545075,3831856⟩,
  ⟨3545038,3831823⟩,
  ⟨3545000,3831790⟩,
  ⟨3544963,3831756⟩,
  ⟨3544926,3831723⟩,
  ⟨3544889,3831690⟩,
  ⟨3544852,3831657⟩,
  ⟨3544815,3831624⟩,
  ⟨3544778,3831591⟩,
  ⟨3544740,3831558⟩,
  ⟨3544703,3831524⟩,
  ⟨3544666,3831491⟩,
  ⟨3544629,3831458⟩,
  ⟨3544592,3831425⟩,
  ⟨3544555,3831392⟩
]

theorem screenB570600Block14816_14848 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14816 screenB570600Boundary14848 screenB570600Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14816 screenB570600Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14848_14880 : List CellEndpoint := [
  ⟨3544518,3831359⟩,
  ⟨3544481,3831326⟩,
  ⟨3544444,3831292⟩,
  ⟨3544406,3831259⟩,
  ⟨3544369,3831226⟩,
  ⟨3544332,3831193⟩,
  ⟨3544295,3831160⟩,
  ⟨3544258,3831127⟩,
  ⟨3544221,3831094⟩,
  ⟨3544184,3831061⟩,
  ⟨3544147,3831027⟩,
  ⟨3544110,3830994⟩,
  ⟨3544073,3830961⟩,
  ⟨3544035,3830928⟩,
  ⟨3543998,3830895⟩,
  ⟨3543961,3830862⟩,
  ⟨3543924,3830829⟩,
  ⟨3543887,3830796⟩,
  ⟨3543850,3830763⟩,
  ⟨3543813,3830729⟩,
  ⟨3543776,3830696⟩,
  ⟨3543739,3830663⟩,
  ⟨3543702,3830630⟩,
  ⟨3543665,3830597⟩,
  ⟨3543628,3830564⟩,
  ⟨3543591,3830531⟩,
  ⟨3543553,3830498⟩,
  ⟨3543516,3830465⟩,
  ⟨3543479,3830432⟩,
  ⟨3543442,3830399⟩,
  ⟨3543405,3830366⟩,
  ⟨3543368,3830332⟩
]

theorem screenB570600Block14848_14880 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14848 screenB570600Boundary14880 screenB570600Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14848 screenB570600Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14880_14912 : List CellEndpoint := [
  ⟨3543331,3830299⟩,
  ⟨3543294,3830266⟩,
  ⟨3543257,3830233⟩,
  ⟨3543220,3830200⟩,
  ⟨3543183,3830167⟩,
  ⟨3543146,3830134⟩,
  ⟨3543109,3830101⟩,
  ⟨3543072,3830068⟩,
  ⟨3543035,3830035⟩,
  ⟨3542998,3830002⟩,
  ⟨3542961,3829969⟩,
  ⟨3542924,3829936⟩,
  ⟨3542887,3829903⟩,
  ⟨3542850,3829870⟩,
  ⟨3542813,3829837⟩,
  ⟨3542776,3829804⟩,
  ⟨3542739,3829770⟩,
  ⟨3542702,3829737⟩,
  ⟨3542665,3829704⟩,
  ⟨3542628,3829671⟩,
  ⟨3542591,3829638⟩,
  ⟨3542554,3829605⟩,
  ⟨3542517,3829572⟩,
  ⟨3542480,3829539⟩,
  ⟨3542443,3829506⟩,
  ⟨3542406,3829473⟩,
  ⟨3542369,3829440⟩,
  ⟨3542332,3829407⟩,
  ⟨3542295,3829374⟩,
  ⟨3542258,3829341⟩,
  ⟨3542221,3829308⟩,
  ⟨3542184,3829275⟩
]

theorem screenB570600Block14880_14912 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14880 screenB570600Boundary14912 screenB570600Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14880 screenB570600Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14912_14944 : List CellEndpoint := [
  ⟨3542147,3829242⟩,
  ⟨3542110,3829209⟩,
  ⟨3542073,3829176⟩,
  ⟨3542036,3829143⟩,
  ⟨3541999,3829110⟩,
  ⟨3541962,3829077⟩,
  ⟨3541925,3829044⟩,
  ⟨3541888,3829011⟩,
  ⟨3541851,3828978⟩,
  ⟨3541814,3828945⟩,
  ⟨3541777,3828912⟩,
  ⟨3541740,3828879⟩,
  ⟨3541703,3828846⟩,
  ⟨3541666,3828813⟩,
  ⟨3541629,3828780⟩,
  ⟨3541592,3828747⟩,
  ⟨3541555,3828714⟩,
  ⟨3541518,3828681⟩,
  ⟨3541481,3828648⟩,
  ⟨3541444,3828615⟩,
  ⟨3541407,3828582⟩,
  ⟨3541370,3828549⟩,
  ⟨3541333,3828516⟩,
  ⟨3541296,3828483⟩,
  ⟨3541259,3828450⟩,
  ⟨3541222,3828417⟩,
  ⟨3541186,3828384⟩,
  ⟨3541149,3828352⟩,
  ⟨3541112,3828319⟩,
  ⟨3541075,3828286⟩,
  ⟨3541038,3828253⟩,
  ⟨3541001,3828220⟩
]

theorem screenB570600Block14912_14944 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14912 screenB570600Boundary14944 screenB570600Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14912 screenB570600Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14944_14976 : List CellEndpoint := [
  ⟨3540964,3828187⟩,
  ⟨3540927,3828154⟩,
  ⟨3540890,3828121⟩,
  ⟨3540853,3828088⟩,
  ⟨3540816,3828055⟩,
  ⟨3540779,3828022⟩,
  ⟨3540742,3827989⟩,
  ⟨3540705,3827956⟩,
  ⟨3540668,3827923⟩,
  ⟨3540632,3827890⟩,
  ⟨3540595,3827857⟩,
  ⟨3540558,3827824⟩,
  ⟨3540521,3827792⟩,
  ⟨3540484,3827759⟩,
  ⟨3540447,3827726⟩,
  ⟨3540410,3827693⟩,
  ⟨3540373,3827660⟩,
  ⟨3540336,3827627⟩,
  ⟨3540299,3827594⟩,
  ⟨3540262,3827561⟩,
  ⟨3540226,3827528⟩,
  ⟨3540189,3827495⟩,
  ⟨3540152,3827462⟩,
  ⟨3540115,3827430⟩,
  ⟨3540078,3827397⟩,
  ⟨3540041,3827364⟩,
  ⟨3540004,3827331⟩,
  ⟨3539967,3827298⟩,
  ⟨3539931,3827265⟩,
  ⟨3539894,3827232⟩,
  ⟨3539857,3827199⟩,
  ⟨3539820,3827166⟩
]

theorem screenB570600Block14944_14976 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14944 screenB570600Boundary14976 screenB570600Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14944 screenB570600Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14976_15008 : List CellEndpoint := [
  ⟨3539783,3827133⟩,
  ⟨3539746,3827101⟩,
  ⟨3539709,3827068⟩,
  ⟨3539672,3827035⟩,
  ⟨3539636,3827002⟩,
  ⟨3539599,3826969⟩,
  ⟨3539562,3826936⟩,
  ⟨3539525,3826903⟩,
  ⟨3539488,3826870⟩,
  ⟨3539451,3826838⟩,
  ⟨3539414,3826805⟩,
  ⟨3539378,3826772⟩,
  ⟨3539341,3826739⟩,
  ⟨3539304,3826706⟩,
  ⟨3539267,3826673⟩,
  ⟨3539230,3826640⟩,
  ⟨3539193,3826608⟩,
  ⟨3539156,3826575⟩,
  ⟨3539120,3826542⟩,
  ⟨3539083,3826509⟩,
  ⟨3539046,3826476⟩,
  ⟨3539009,3826443⟩,
  ⟨3538972,3826410⟩,
  ⟨3538936,3826378⟩,
  ⟨3538899,3826345⟩,
  ⟨3538862,3826312⟩,
  ⟨3538825,3826279⟩,
  ⟨3538788,3826246⟩,
  ⟨3538751,3826213⟩,
  ⟨3538715,3826181⟩,
  ⟨3538678,3826148⟩,
  ⟨3538641,3826115⟩
]

theorem screenB570600Block14976_15008 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14976 screenB570600Boundary15008 screenB570600Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 14976 screenB570600Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15008_15040 : List CellEndpoint := [
  ⟨3538604,3826082⟩,
  ⟨3538567,3826049⟩,
  ⟨3538531,3826017⟩,
  ⟨3538494,3825984⟩,
  ⟨3538457,3825951⟩,
  ⟨3538420,3825918⟩,
  ⟨3538383,3825885⟩,
  ⟨3538347,3825852⟩,
  ⟨3538310,3825820⟩,
  ⟨3538273,3825787⟩,
  ⟨3538236,3825754⟩,
  ⟨3538199,3825721⟩,
  ⟨3538163,3825688⟩,
  ⟨3538126,3825656⟩,
  ⟨3538089,3825623⟩,
  ⟨3538052,3825590⟩,
  ⟨3538016,3825557⟩,
  ⟨3537979,3825524⟩,
  ⟨3537942,3825492⟩,
  ⟨3537905,3825459⟩,
  ⟨3537868,3825426⟩,
  ⟨3537832,3825393⟩,
  ⟨3537795,3825361⟩,
  ⟨3537758,3825328⟩,
  ⟨3537721,3825295⟩,
  ⟨3537685,3825262⟩,
  ⟨3537648,3825229⟩,
  ⟨3537611,3825197⟩,
  ⟨3537574,3825164⟩,
  ⟨3537538,3825131⟩,
  ⟨3537501,3825098⟩,
  ⟨3537464,3825066⟩
]

theorem screenB570600Block15008_15040 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15008 screenB570600Boundary15040 screenB570600Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15008 screenB570600Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15040_15072 : List CellEndpoint := [
  ⟨3537427,3825033⟩,
  ⟨3537391,3825000⟩,
  ⟨3537354,3824967⟩,
  ⟨3537317,3824935⟩,
  ⟨3537280,3824902⟩,
  ⟨3537244,3824869⟩,
  ⟨3537207,3824836⟩,
  ⟨3537170,3824804⟩,
  ⟨3537133,3824771⟩,
  ⟨3537097,3824738⟩,
  ⟨3537060,3824705⟩,
  ⟨3537023,3824673⟩,
  ⟨3536987,3824640⟩,
  ⟨3536950,3824607⟩,
  ⟨3536913,3824574⟩,
  ⟨3536876,3824542⟩,
  ⟨3536840,3824509⟩,
  ⟨3536803,3824476⟩,
  ⟨3536766,3824443⟩,
  ⟨3536730,3824411⟩,
  ⟨3536693,3824378⟩,
  ⟨3536656,3824345⟩,
  ⟨3536619,3824313⟩,
  ⟨3536583,3824280⟩,
  ⟨3536546,3824247⟩,
  ⟨3536509,3824214⟩,
  ⟨3536473,3824182⟩,
  ⟨3536436,3824149⟩,
  ⟨3536399,3824116⟩,
  ⟨3536363,3824084⟩,
  ⟨3536326,3824051⟩,
  ⟨3536289,3824018⟩
]

theorem screenB570600Block15040_15072 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15040 screenB570600Boundary15072 screenB570600Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15040 screenB570600Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15072_15104 : List CellEndpoint := [
  ⟨3536253,3823985⟩,
  ⟨3536216,3823953⟩,
  ⟨3536179,3823920⟩,
  ⟨3536143,3823887⟩,
  ⟨3536106,3823855⟩,
  ⟨3536069,3823822⟩,
  ⟨3536033,3823789⟩,
  ⟨3535996,3823757⟩,
  ⟨3535959,3823724⟩,
  ⟨3535923,3823691⟩,
  ⟨3535886,3823659⟩,
  ⟨3535849,3823626⟩,
  ⟨3535813,3823593⟩,
  ⟨3535776,3823561⟩,
  ⟨3535739,3823528⟩,
  ⟨3535703,3823495⟩,
  ⟨3535666,3823463⟩,
  ⟨3535629,3823430⟩,
  ⟨3535593,3823397⟩,
  ⟨3535556,3823365⟩,
  ⟨3535519,3823332⟩,
  ⟨3535483,3823299⟩,
  ⟨3535446,3823267⟩,
  ⟨3535409,3823234⟩,
  ⟨3535373,3823201⟩,
  ⟨3535336,3823169⟩,
  ⟨3535300,3823136⟩,
  ⟨3535263,3823103⟩,
  ⟨3535226,3823071⟩,
  ⟨3535190,3823038⟩,
  ⟨3535153,3823005⟩,
  ⟨3535116,3822973⟩
]

theorem screenB570600Block15072_15104 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15072 screenB570600Boundary15104 screenB570600Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15072 screenB570600Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15104_15136 : List CellEndpoint := [
  ⟨3535080,3822940⟩,
  ⟨3535043,3822907⟩,
  ⟨3535006,3822875⟩,
  ⟨3534970,3822842⟩,
  ⟨3534933,3822810⟩,
  ⟨3534897,3822777⟩,
  ⟨3534860,3822744⟩,
  ⟨3534823,3822712⟩,
  ⟨3534787,3822679⟩,
  ⟨3534750,3822646⟩,
  ⟨3534714,3822614⟩,
  ⟨3534677,3822581⟩,
  ⟨3534640,3822549⟩,
  ⟨3534604,3822516⟩,
  ⟨3534567,3822483⟩,
  ⟨3534531,3822451⟩,
  ⟨3534494,3822418⟩,
  ⟨3534457,3822386⟩,
  ⟨3534421,3822353⟩,
  ⟨3534384,3822320⟩,
  ⟨3534348,3822288⟩,
  ⟨3534311,3822255⟩,
  ⟨3534274,3822223⟩,
  ⟨3534238,3822190⟩,
  ⟨3534201,3822157⟩,
  ⟨3534165,3822125⟩,
  ⟨3534128,3822092⟩,
  ⟨3534091,3822060⟩,
  ⟨3534055,3822027⟩,
  ⟨3534018,3821994⟩,
  ⟨3533982,3821962⟩,
  ⟨3533945,3821929⟩
]

theorem screenB570600Block15104_15136 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15104 screenB570600Boundary15136 screenB570600Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15104 screenB570600Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15136_15168 : List CellEndpoint := [
  ⟨3533909,3821897⟩,
  ⟨3533872,3821864⟩,
  ⟨3533835,3821831⟩,
  ⟨3533799,3821799⟩,
  ⟨3533762,3821766⟩,
  ⟨3533726,3821734⟩,
  ⟨3533689,3821701⟩,
  ⟨3533653,3821669⟩,
  ⟨3533616,3821636⟩,
  ⟨3533580,3821604⟩,
  ⟨3533543,3821571⟩,
  ⟨3533506,3821538⟩,
  ⟨3533470,3821506⟩,
  ⟨3533433,3821473⟩,
  ⟨3533397,3821441⟩,
  ⟨3533360,3821408⟩,
  ⟨3533324,3821376⟩,
  ⟨3533287,3821343⟩,
  ⟨3533251,3821311⟩,
  ⟨3533214,3821278⟩,
  ⟨3533178,3821245⟩,
  ⟨3533141,3821213⟩,
  ⟨3533105,3821180⟩,
  ⟨3533068,3821148⟩,
  ⟨3533032,3821115⟩,
  ⟨3532995,3821083⟩,
  ⟨3532959,3821050⟩,
  ⟨3532922,3821018⟩,
  ⟨3532885,3820985⟩,
  ⟨3532849,3820953⟩,
  ⟨3532812,3820920⟩,
  ⟨3532776,3820888⟩
]

theorem screenB570600Block15136_15168 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15136 screenB570600Boundary15168 screenB570600Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15136 screenB570600Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15168_15200 : List CellEndpoint := [
  ⟨3532739,3820855⟩,
  ⟨3532703,3820823⟩,
  ⟨3532666,3820790⟩,
  ⟨3532630,3820758⟩,
  ⟨3532593,3820725⟩,
  ⟨3532557,3820693⟩,
  ⟨3532520,3820660⟩,
  ⟨3532484,3820628⟩,
  ⟨3532447,3820595⟩,
  ⟨3532411,3820563⟩,
  ⟨3532374,3820530⟩,
  ⟨3532338,3820498⟩,
  ⟨3532302,3820465⟩,
  ⟨3532265,3820433⟩,
  ⟨3532229,3820400⟩,
  ⟨3532192,3820368⟩,
  ⟨3532156,3820335⟩,
  ⟨3532119,3820303⟩,
  ⟨3532083,3820270⟩,
  ⟨3532046,3820238⟩,
  ⟨3532010,3820205⟩,
  ⟨3531973,3820173⟩,
  ⟨3531937,3820140⟩,
  ⟨3531900,3820108⟩,
  ⟨3531864,3820075⟩,
  ⟨3531827,3820043⟩,
  ⟨3531791,3820010⟩,
  ⟨3531754,3819978⟩,
  ⟨3531718,3819945⟩,
  ⟨3531682,3819913⟩,
  ⟨3531645,3819881⟩,
  ⟨3531609,3819848⟩
]

theorem screenB570600Block15168_15200 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15168 screenB570600Boundary15200 screenB570600Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15168 screenB570600Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15200_15232 : List CellEndpoint := [
  ⟨3531572,3819816⟩,
  ⟨3531536,3819783⟩,
  ⟨3531499,3819751⟩,
  ⟨3531463,3819718⟩,
  ⟨3531426,3819686⟩,
  ⟨3531390,3819653⟩,
  ⟨3531354,3819621⟩,
  ⟨3531317,3819588⟩,
  ⟨3531281,3819556⟩,
  ⟨3531244,3819524⟩,
  ⟨3531208,3819491⟩,
  ⟨3531171,3819459⟩,
  ⟨3531135,3819426⟩,
  ⟨3531099,3819394⟩,
  ⟨3531062,3819361⟩,
  ⟨3531026,3819329⟩,
  ⟨3530989,3819297⟩,
  ⟨3530953,3819264⟩,
  ⟨3530917,3819232⟩,
  ⟨3530880,3819199⟩,
  ⟨3530844,3819167⟩,
  ⟨3530807,3819134⟩,
  ⟨3530771,3819102⟩,
  ⟨3530735,3819070⟩,
  ⟨3530698,3819037⟩,
  ⟨3530662,3819005⟩,
  ⟨3530625,3818972⟩,
  ⟨3530589,3818940⟩,
  ⟨3530553,3818908⟩,
  ⟨3530516,3818875⟩,
  ⟨3530480,3818843⟩,
  ⟨3530443,3818810⟩
]

theorem screenB570600Block15200_15232 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15200 screenB570600Boundary15232 screenB570600Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15200 screenB570600Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15232_15264 : List CellEndpoint := [
  ⟨3530407,3818778⟩,
  ⟨3530371,3818746⟩,
  ⟨3530334,3818713⟩,
  ⟨3530298,3818681⟩,
  ⟨3530262,3818648⟩,
  ⟨3530225,3818616⟩,
  ⟨3530189,3818584⟩,
  ⟨3530152,3818551⟩,
  ⟨3530116,3818519⟩,
  ⟨3530080,3818487⟩,
  ⟨3530043,3818454⟩,
  ⟨3530007,3818422⟩,
  ⟨3529971,3818389⟩,
  ⟨3529934,3818357⟩,
  ⟨3529898,3818325⟩,
  ⟨3529861,3818292⟩,
  ⟨3529825,3818260⟩,
  ⟨3529789,3818228⟩,
  ⟨3529752,3818195⟩,
  ⟨3529716,3818163⟩,
  ⟨3529680,3818130⟩,
  ⟨3529643,3818098⟩,
  ⟨3529607,3818066⟩,
  ⟨3529571,3818033⟩,
  ⟨3529534,3818001⟩,
  ⟨3529498,3817969⟩,
  ⟨3529462,3817936⟩,
  ⟨3529425,3817904⟩,
  ⟨3529389,3817872⟩,
  ⟨3529353,3817839⟩,
  ⟨3529316,3817807⟩,
  ⟨3529280,3817775⟩
]

theorem screenB570600Block15232_15264 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15232 screenB570600Boundary15264 screenB570600Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15232 screenB570600Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15264_15296 : List CellEndpoint := [
  ⟨3529244,3817742⟩,
  ⟨3529207,3817710⟩,
  ⟨3529171,3817678⟩,
  ⟨3529135,3817645⟩,
  ⟨3529098,3817613⟩,
  ⟨3529062,3817581⟩,
  ⟨3529026,3817548⟩,
  ⟨3528989,3817516⟩,
  ⟨3528953,3817484⟩,
  ⟨3528917,3817451⟩,
  ⟨3528881,3817419⟩,
  ⟨3528844,3817387⟩,
  ⟨3528808,3817354⟩,
  ⟨3528772,3817322⟩,
  ⟨3528735,3817290⟩,
  ⟨3528699,3817257⟩,
  ⟨3528663,3817225⟩,
  ⟨3528626,3817193⟩,
  ⟨3528590,3817161⟩,
  ⟨3528554,3817128⟩,
  ⟨3528518,3817096⟩,
  ⟨3528481,3817064⟩,
  ⟨3528445,3817031⟩,
  ⟨3528409,3816999⟩,
  ⟨3528372,3816967⟩,
  ⟨3528336,3816935⟩,
  ⟨3528300,3816902⟩,
  ⟨3528264,3816870⟩,
  ⟨3528227,3816838⟩,
  ⟨3528191,3816805⟩,
  ⟨3528155,3816773⟩,
  ⟨3528118,3816741⟩
]

theorem screenB570600Block15264_15296 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15264 screenB570600Boundary15296 screenB570600Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15264 screenB570600Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15296_15328 : List CellEndpoint := [
  ⟨3528082,3816709⟩,
  ⟨3528046,3816676⟩,
  ⟨3528010,3816644⟩,
  ⟨3527973,3816612⟩,
  ⟨3527937,3816579⟩,
  ⟨3527901,3816547⟩,
  ⟨3527865,3816515⟩,
  ⟨3527828,3816483⟩,
  ⟨3527792,3816450⟩,
  ⟨3527756,3816418⟩,
  ⟨3527720,3816386⟩,
  ⟨3527683,3816354⟩,
  ⟨3527647,3816321⟩,
  ⟨3527611,3816289⟩,
  ⟨3527575,3816257⟩,
  ⟨3527538,3816225⟩,
  ⟨3527502,3816192⟩,
  ⟨3527466,3816160⟩,
  ⟨3527430,3816128⟩,
  ⟨3527393,3816096⟩,
  ⟨3527357,3816063⟩,
  ⟨3527321,3816031⟩,
  ⟨3527285,3815999⟩,
  ⟨3527248,3815967⟩,
  ⟨3527212,3815934⟩,
  ⟨3527176,3815902⟩,
  ⟨3527140,3815870⟩,
  ⟨3527104,3815838⟩,
  ⟨3527067,3815806⟩,
  ⟨3527031,3815773⟩,
  ⟨3526995,3815741⟩,
  ⟨3526959,3815709⟩
]

theorem screenB570600Block15296_15328 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15296 screenB570600Boundary15328 screenB570600Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15296 screenB570600Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15328_15360 : List CellEndpoint := [
  ⟨3526923,3815677⟩,
  ⟨3526886,3815644⟩,
  ⟨3526850,3815612⟩,
  ⟨3526814,3815580⟩,
  ⟨3526778,3815548⟩,
  ⟨3526742,3815516⟩,
  ⟨3526705,3815483⟩,
  ⟨3526669,3815451⟩,
  ⟨3526633,3815419⟩,
  ⟨3526597,3815387⟩,
  ⟨3526561,3815355⟩,
  ⟨3526524,3815322⟩,
  ⟨3526488,3815290⟩,
  ⟨3526452,3815258⟩,
  ⟨3526416,3815226⟩,
  ⟨3526380,3815194⟩,
  ⟨3526343,3815161⟩,
  ⟨3526307,3815129⟩,
  ⟨3526271,3815097⟩,
  ⟨3526235,3815065⟩,
  ⟨3526199,3815033⟩,
  ⟨3526163,3815001⟩,
  ⟨3526126,3814968⟩,
  ⟨3526090,3814936⟩,
  ⟨3526054,3814904⟩,
  ⟨3526018,3814872⟩,
  ⟨3525982,3814840⟩,
  ⟨3525946,3814808⟩,
  ⟨3525909,3814775⟩,
  ⟨3525873,3814743⟩,
  ⟨3525837,3814711⟩,
  ⟨3525801,3814679⟩
]

theorem screenB570600Block15328_15360 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15328 screenB570600Boundary15360 screenB570600Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15328 screenB570600Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows14336_14400 : List CellEndpoint := screenB570600Rows14336_14368++screenB570600Rows14368_14400
theorem screenB570600Block14336_14400 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14336 screenB570600Boundary14400 screenB570600Rows14336_14400 :=
  screenB570600Block14336_14368.append screenB570600Block14368_14400

def screenB570600Rows14400_14464 : List CellEndpoint := screenB570600Rows14400_14432++screenB570600Rows14432_14464
theorem screenB570600Block14400_14464 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14400 screenB570600Boundary14464 screenB570600Rows14400_14464 :=
  screenB570600Block14400_14432.append screenB570600Block14432_14464

def screenB570600Rows14336_14464 : List CellEndpoint := screenB570600Rows14336_14400++screenB570600Rows14400_14464
theorem screenB570600Block14336_14464 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14336 screenB570600Boundary14464 screenB570600Rows14336_14464 :=
  screenB570600Block14336_14400.append screenB570600Block14400_14464

def screenB570600Rows14464_14528 : List CellEndpoint := screenB570600Rows14464_14496++screenB570600Rows14496_14528
theorem screenB570600Block14464_14528 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14464 screenB570600Boundary14528 screenB570600Rows14464_14528 :=
  screenB570600Block14464_14496.append screenB570600Block14496_14528

def screenB570600Rows14528_14592 : List CellEndpoint := screenB570600Rows14528_14560++screenB570600Rows14560_14592
theorem screenB570600Block14528_14592 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14528 screenB570600Boundary14592 screenB570600Rows14528_14592 :=
  screenB570600Block14528_14560.append screenB570600Block14560_14592

def screenB570600Rows14464_14592 : List CellEndpoint := screenB570600Rows14464_14528++screenB570600Rows14528_14592
theorem screenB570600Block14464_14592 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14464 screenB570600Boundary14592 screenB570600Rows14464_14592 :=
  screenB570600Block14464_14528.append screenB570600Block14528_14592

def screenB570600Rows14336_14592 : List CellEndpoint := screenB570600Rows14336_14464++screenB570600Rows14464_14592
theorem screenB570600Block14336_14592 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14336 screenB570600Boundary14592 screenB570600Rows14336_14592 :=
  screenB570600Block14336_14464.append screenB570600Block14464_14592

def screenB570600Rows14592_14656 : List CellEndpoint := screenB570600Rows14592_14624++screenB570600Rows14624_14656
theorem screenB570600Block14592_14656 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14592 screenB570600Boundary14656 screenB570600Rows14592_14656 :=
  screenB570600Block14592_14624.append screenB570600Block14624_14656

def screenB570600Rows14656_14720 : List CellEndpoint := screenB570600Rows14656_14688++screenB570600Rows14688_14720
theorem screenB570600Block14656_14720 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14656 screenB570600Boundary14720 screenB570600Rows14656_14720 :=
  screenB570600Block14656_14688.append screenB570600Block14688_14720

def screenB570600Rows14592_14720 : List CellEndpoint := screenB570600Rows14592_14656++screenB570600Rows14656_14720
theorem screenB570600Block14592_14720 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14592 screenB570600Boundary14720 screenB570600Rows14592_14720 :=
  screenB570600Block14592_14656.append screenB570600Block14656_14720

def screenB570600Rows14720_14784 : List CellEndpoint := screenB570600Rows14720_14752++screenB570600Rows14752_14784
theorem screenB570600Block14720_14784 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14720 screenB570600Boundary14784 screenB570600Rows14720_14784 :=
  screenB570600Block14720_14752.append screenB570600Block14752_14784

def screenB570600Rows14784_14848 : List CellEndpoint := screenB570600Rows14784_14816++screenB570600Rows14816_14848
theorem screenB570600Block14784_14848 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14784 screenB570600Boundary14848 screenB570600Rows14784_14848 :=
  screenB570600Block14784_14816.append screenB570600Block14816_14848

def screenB570600Rows14720_14848 : List CellEndpoint := screenB570600Rows14720_14784++screenB570600Rows14784_14848
theorem screenB570600Block14720_14848 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14720 screenB570600Boundary14848 screenB570600Rows14720_14848 :=
  screenB570600Block14720_14784.append screenB570600Block14784_14848

def screenB570600Rows14592_14848 : List CellEndpoint := screenB570600Rows14592_14720++screenB570600Rows14720_14848
theorem screenB570600Block14592_14848 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14592 screenB570600Boundary14848 screenB570600Rows14592_14848 :=
  screenB570600Block14592_14720.append screenB570600Block14720_14848

def screenB570600Rows14336_14848 : List CellEndpoint := screenB570600Rows14336_14592++screenB570600Rows14592_14848
theorem screenB570600Block14336_14848 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14336 screenB570600Boundary14848 screenB570600Rows14336_14848 :=
  screenB570600Block14336_14592.append screenB570600Block14592_14848

def screenB570600Rows14848_14912 : List CellEndpoint := screenB570600Rows14848_14880++screenB570600Rows14880_14912
theorem screenB570600Block14848_14912 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14848 screenB570600Boundary14912 screenB570600Rows14848_14912 :=
  screenB570600Block14848_14880.append screenB570600Block14880_14912

def screenB570600Rows14912_14976 : List CellEndpoint := screenB570600Rows14912_14944++screenB570600Rows14944_14976
theorem screenB570600Block14912_14976 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14912 screenB570600Boundary14976 screenB570600Rows14912_14976 :=
  screenB570600Block14912_14944.append screenB570600Block14944_14976

def screenB570600Rows14848_14976 : List CellEndpoint := screenB570600Rows14848_14912++screenB570600Rows14912_14976
theorem screenB570600Block14848_14976 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14848 screenB570600Boundary14976 screenB570600Rows14848_14976 :=
  screenB570600Block14848_14912.append screenB570600Block14912_14976

def screenB570600Rows14976_15040 : List CellEndpoint := screenB570600Rows14976_15008++screenB570600Rows15008_15040
theorem screenB570600Block14976_15040 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14976 screenB570600Boundary15040 screenB570600Rows14976_15040 :=
  screenB570600Block14976_15008.append screenB570600Block15008_15040

def screenB570600Rows15040_15104 : List CellEndpoint := screenB570600Rows15040_15072++screenB570600Rows15072_15104
theorem screenB570600Block15040_15104 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15040 screenB570600Boundary15104 screenB570600Rows15040_15104 :=
  screenB570600Block15040_15072.append screenB570600Block15072_15104

def screenB570600Rows14976_15104 : List CellEndpoint := screenB570600Rows14976_15040++screenB570600Rows15040_15104
theorem screenB570600Block14976_15104 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14976 screenB570600Boundary15104 screenB570600Rows14976_15104 :=
  screenB570600Block14976_15040.append screenB570600Block15040_15104

def screenB570600Rows14848_15104 : List CellEndpoint := screenB570600Rows14848_14976++screenB570600Rows14976_15104
theorem screenB570600Block14848_15104 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14848 screenB570600Boundary15104 screenB570600Rows14848_15104 :=
  screenB570600Block14848_14976.append screenB570600Block14976_15104

def screenB570600Rows15104_15168 : List CellEndpoint := screenB570600Rows15104_15136++screenB570600Rows15136_15168
theorem screenB570600Block15104_15168 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15104 screenB570600Boundary15168 screenB570600Rows15104_15168 :=
  screenB570600Block15104_15136.append screenB570600Block15136_15168

def screenB570600Rows15168_15232 : List CellEndpoint := screenB570600Rows15168_15200++screenB570600Rows15200_15232
theorem screenB570600Block15168_15232 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15168 screenB570600Boundary15232 screenB570600Rows15168_15232 :=
  screenB570600Block15168_15200.append screenB570600Block15200_15232

def screenB570600Rows15104_15232 : List CellEndpoint := screenB570600Rows15104_15168++screenB570600Rows15168_15232
theorem screenB570600Block15104_15232 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15104 screenB570600Boundary15232 screenB570600Rows15104_15232 :=
  screenB570600Block15104_15168.append screenB570600Block15168_15232

def screenB570600Rows15232_15296 : List CellEndpoint := screenB570600Rows15232_15264++screenB570600Rows15264_15296
theorem screenB570600Block15232_15296 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15232 screenB570600Boundary15296 screenB570600Rows15232_15296 :=
  screenB570600Block15232_15264.append screenB570600Block15264_15296

def screenB570600Rows15296_15360 : List CellEndpoint := screenB570600Rows15296_15328++screenB570600Rows15328_15360
theorem screenB570600Block15296_15360 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15296 screenB570600Boundary15360 screenB570600Rows15296_15360 :=
  screenB570600Block15296_15328.append screenB570600Block15328_15360

def screenB570600Rows15232_15360 : List CellEndpoint := screenB570600Rows15232_15296++screenB570600Rows15296_15360
theorem screenB570600Block15232_15360 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15232 screenB570600Boundary15360 screenB570600Rows15232_15360 :=
  screenB570600Block15232_15296.append screenB570600Block15296_15360

def screenB570600Rows15104_15360 : List CellEndpoint := screenB570600Rows15104_15232++screenB570600Rows15232_15360
theorem screenB570600Block15104_15360 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15104 screenB570600Boundary15360 screenB570600Rows15104_15360 :=
  screenB570600Block15104_15232.append screenB570600Block15232_15360

def screenB570600Rows14848_15360 : List CellEndpoint := screenB570600Rows14848_15104++screenB570600Rows15104_15360
theorem screenB570600Block14848_15360 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14848 screenB570600Boundary15360 screenB570600Rows14848_15360 :=
  screenB570600Block14848_15104.append screenB570600Block15104_15360

def screenB570600Rows14336_15360 : List CellEndpoint := screenB570600Rows14336_14848++screenB570600Rows14848_15360
theorem screenB570600Block14336_15360 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14336 screenB570600Boundary15360 screenB570600Rows14336_15360 :=
  screenB570600Block14336_14848.append screenB570600Block14848_15360

end V8.RealModel.ScreenGrid
