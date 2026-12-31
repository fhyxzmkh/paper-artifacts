import V8Math.ScreenB558500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB558500Rows14336_14368 : List CellEndpoint := [
  ⟨3557855,3843282⟩,
  ⟨3557817,3843248⟩,
  ⟨3557779,3843214⟩,
  ⟨3557740,3843179⟩,
  ⟨3557702,3843145⟩,
  ⟨3557664,3843111⟩,
  ⟨3557626,3843077⟩,
  ⟨3557587,3843042⟩,
  ⟨3557549,3843008⟩,
  ⟨3557511,3842974⟩,
  ⟨3557473,3842940⟩,
  ⟨3557435,3842906⟩,
  ⟨3557396,3842871⟩,
  ⟨3557358,3842837⟩,
  ⟨3557320,3842803⟩,
  ⟨3557282,3842769⟩,
  ⟨3557244,3842735⟩,
  ⟨3557205,3842700⟩,
  ⟨3557167,3842666⟩,
  ⟨3557129,3842632⟩,
  ⟨3557091,3842598⟩,
  ⟨3557053,3842564⟩,
  ⟨3557014,3842530⟩,
  ⟨3556976,3842495⟩,
  ⟨3556938,3842461⟩,
  ⟨3556900,3842427⟩,
  ⟨3556862,3842393⟩,
  ⟨3556824,3842359⟩,
  ⟨3556785,3842325⟩,
  ⟨3556747,3842290⟩,
  ⟨3556709,3842256⟩,
  ⟨3556671,3842222⟩
]

theorem screenB558500Block14336_14368 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14336 screenB558500Boundary14368 screenB558500Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14336 screenB558500Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14368_14400 : List CellEndpoint := [
  ⟨3556633,3842188⟩,
  ⟨3556595,3842154⟩,
  ⟨3556556,3842120⟩,
  ⟨3556518,3842085⟩,
  ⟨3556480,3842051⟩,
  ⟨3556442,3842017⟩,
  ⟨3556404,3841983⟩,
  ⟨3556366,3841949⟩,
  ⟨3556327,3841915⟩,
  ⟨3556289,3841881⟩,
  ⟨3556251,3841846⟩,
  ⟨3556213,3841812⟩,
  ⟨3556175,3841778⟩,
  ⟨3556137,3841744⟩,
  ⟨3556098,3841710⟩,
  ⟨3556060,3841676⟩,
  ⟨3556022,3841642⟩,
  ⟨3555984,3841608⟩,
  ⟨3555946,3841573⟩,
  ⟨3555908,3841539⟩,
  ⟨3555870,3841505⟩,
  ⟨3555832,3841471⟩,
  ⟨3555793,3841437⟩,
  ⟨3555755,3841403⟩,
  ⟨3555717,3841369⟩,
  ⟨3555679,3841335⟩,
  ⟨3555641,3841301⟩,
  ⟨3555603,3841266⟩,
  ⟨3555565,3841232⟩,
  ⟨3555527,3841198⟩,
  ⟨3555489,3841164⟩,
  ⟨3555450,3841130⟩
]

theorem screenB558500Block14368_14400 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14368 screenB558500Boundary14400 screenB558500Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14368 screenB558500Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14400_14432 : List CellEndpoint := [
  ⟨3555412,3841096⟩,
  ⟨3555374,3841062⟩,
  ⟨3555336,3841028⟩,
  ⟨3555298,3840994⟩,
  ⟨3555260,3840960⟩,
  ⟨3555222,3840926⟩,
  ⟨3555184,3840891⟩,
  ⟨3555146,3840857⟩,
  ⟨3555108,3840823⟩,
  ⟨3555069,3840789⟩,
  ⟨3555031,3840755⟩,
  ⟨3554993,3840721⟩,
  ⟨3554955,3840687⟩,
  ⟨3554917,3840653⟩,
  ⟨3554879,3840619⟩,
  ⟨3554841,3840585⟩,
  ⟨3554803,3840551⟩,
  ⟨3554765,3840517⟩,
  ⟨3554727,3840483⟩,
  ⟨3554689,3840449⟩,
  ⟨3554651,3840415⟩,
  ⟨3554613,3840381⟩,
  ⟨3554575,3840347⟩,
  ⟨3554537,3840313⟩,
  ⟨3554498,3840278⟩,
  ⟨3554460,3840244⟩,
  ⟨3554422,3840210⟩,
  ⟨3554384,3840176⟩,
  ⟨3554346,3840142⟩,
  ⟨3554308,3840108⟩,
  ⟨3554270,3840074⟩,
  ⟨3554232,3840040⟩
]

theorem screenB558500Block14400_14432 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14400 screenB558500Boundary14432 screenB558500Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14400 screenB558500Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14432_14464 : List CellEndpoint := [
  ⟨3554194,3840006⟩,
  ⟨3554156,3839972⟩,
  ⟨3554118,3839938⟩,
  ⟨3554080,3839904⟩,
  ⟨3554042,3839870⟩,
  ⟨3554004,3839836⟩,
  ⟨3553966,3839802⟩,
  ⟨3553928,3839768⟩,
  ⟨3553890,3839734⟩,
  ⟨3553852,3839700⟩,
  ⟨3553814,3839666⟩,
  ⟨3553776,3839632⟩,
  ⟨3553738,3839598⟩,
  ⟨3553700,3839564⟩,
  ⟨3553662,3839530⟩,
  ⟨3553624,3839496⟩,
  ⟨3553586,3839462⟩,
  ⟨3553548,3839428⟩,
  ⟨3553510,3839394⟩,
  ⟨3553472,3839360⟩,
  ⟨3553434,3839326⟩,
  ⟨3553396,3839292⟩,
  ⟨3553358,3839258⟩,
  ⟨3553320,3839224⟩,
  ⟨3553282,3839190⟩,
  ⟨3553244,3839156⟩,
  ⟨3553206,3839122⟩,
  ⟨3553168,3839088⟩,
  ⟨3553130,3839054⟩,
  ⟨3553092,3839020⟩,
  ⟨3553054,3838987⟩,
  ⟨3553016,3838953⟩
]

theorem screenB558500Block14432_14464 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14432 screenB558500Boundary14464 screenB558500Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14432 screenB558500Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14464_14496 : List CellEndpoint := [
  ⟨3552978,3838919⟩,
  ⟨3552940,3838885⟩,
  ⟨3552902,3838851⟩,
  ⟨3552864,3838817⟩,
  ⟨3552826,3838783⟩,
  ⟨3552788,3838749⟩,
  ⟨3552750,3838715⟩,
  ⟨3552712,3838681⟩,
  ⟨3552674,3838647⟩,
  ⟨3552636,3838613⟩,
  ⟨3552599,3838579⟩,
  ⟨3552561,3838545⟩,
  ⟨3552523,3838511⟩,
  ⟨3552485,3838477⟩,
  ⟨3552447,3838443⟩,
  ⟨3552409,3838410⟩,
  ⟨3552371,3838376⟩,
  ⟨3552333,3838342⟩,
  ⟨3552295,3838308⟩,
  ⟨3552257,3838274⟩,
  ⟨3552219,3838240⟩,
  ⟨3552181,3838206⟩,
  ⟨3552143,3838172⟩,
  ⟨3552105,3838138⟩,
  ⟨3552067,3838104⟩,
  ⟨3552030,3838070⟩,
  ⟨3551992,3838036⟩,
  ⟨3551954,3838003⟩,
  ⟨3551916,3837969⟩,
  ⟨3551878,3837935⟩,
  ⟨3551840,3837901⟩,
  ⟨3551802,3837867⟩
]

theorem screenB558500Block14464_14496 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14464 screenB558500Boundary14496 screenB558500Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14464 screenB558500Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14496_14528 : List CellEndpoint := [
  ⟨3551764,3837833⟩,
  ⟨3551726,3837799⟩,
  ⟨3551688,3837765⟩,
  ⟨3551650,3837731⟩,
  ⟨3551613,3837698⟩,
  ⟨3551575,3837664⟩,
  ⟨3551537,3837630⟩,
  ⟨3551499,3837596⟩,
  ⟨3551461,3837562⟩,
  ⟨3551423,3837528⟩,
  ⟨3551385,3837494⟩,
  ⟨3551347,3837460⟩,
  ⟨3551309,3837427⟩,
  ⟨3551272,3837393⟩,
  ⟨3551234,3837359⟩,
  ⟨3551196,3837325⟩,
  ⟨3551158,3837291⟩,
  ⟨3551120,3837257⟩,
  ⟨3551082,3837223⟩,
  ⟨3551044,3837190⟩,
  ⟨3551006,3837156⟩,
  ⟨3550969,3837122⟩,
  ⟨3550931,3837088⟩,
  ⟨3550893,3837054⟩,
  ⟨3550855,3837020⟩,
  ⟨3550817,3836987⟩,
  ⟨3550779,3836953⟩,
  ⟨3550741,3836919⟩,
  ⟨3550704,3836885⟩,
  ⟨3550666,3836851⟩,
  ⟨3550628,3836817⟩,
  ⟨3550590,3836784⟩
]

theorem screenB558500Block14496_14528 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14496 screenB558500Boundary14528 screenB558500Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14496 screenB558500Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14528_14560 : List CellEndpoint := [
  ⟨3550552,3836750⟩,
  ⟨3550514,3836716⟩,
  ⟨3550477,3836682⟩,
  ⟨3550439,3836648⟩,
  ⟨3550401,3836614⟩,
  ⟨3550363,3836581⟩,
  ⟨3550325,3836547⟩,
  ⟨3550287,3836513⟩,
  ⟨3550250,3836479⟩,
  ⟨3550212,3836445⟩,
  ⟨3550174,3836412⟩,
  ⟨3550136,3836378⟩,
  ⟨3550098,3836344⟩,
  ⟨3550060,3836310⟩,
  ⟨3550023,3836276⟩,
  ⟨3549985,3836243⟩,
  ⟨3549947,3836209⟩,
  ⟨3549909,3836175⟩,
  ⟨3549871,3836141⟩,
  ⟨3549834,3836107⟩,
  ⟨3549796,3836074⟩,
  ⟨3549758,3836040⟩,
  ⟨3549720,3836006⟩,
  ⟨3549682,3835972⟩,
  ⟨3549645,3835939⟩,
  ⟨3549607,3835905⟩,
  ⟨3549569,3835871⟩,
  ⟨3549531,3835837⟩,
  ⟨3549493,3835804⟩,
  ⟨3549456,3835770⟩,
  ⟨3549418,3835736⟩,
  ⟨3549380,3835702⟩
]

theorem screenB558500Block14528_14560 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14528 screenB558500Boundary14560 screenB558500Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14528 screenB558500Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14560_14592 : List CellEndpoint := [
  ⟨3549342,3835668⟩,
  ⟨3549305,3835635⟩,
  ⟨3549267,3835601⟩,
  ⟨3549229,3835567⟩,
  ⟨3549191,3835533⟩,
  ⟨3549153,3835500⟩,
  ⟨3549116,3835466⟩,
  ⟨3549078,3835432⟩,
  ⟨3549040,3835398⟩,
  ⟨3549002,3835365⟩,
  ⟨3548965,3835331⟩,
  ⟨3548927,3835297⟩,
  ⟨3548889,3835264⟩,
  ⟨3548851,3835230⟩,
  ⟨3548814,3835196⟩,
  ⟨3548776,3835162⟩,
  ⟨3548738,3835129⟩,
  ⟨3548700,3835095⟩,
  ⟨3548663,3835061⟩,
  ⟨3548625,3835027⟩,
  ⟨3548587,3834994⟩,
  ⟨3548550,3834960⟩,
  ⟨3548512,3834926⟩,
  ⟨3548474,3834893⟩,
  ⟨3548436,3834859⟩,
  ⟨3548399,3834825⟩,
  ⟨3548361,3834791⟩,
  ⟨3548323,3834758⟩,
  ⟨3548285,3834724⟩,
  ⟨3548248,3834690⟩,
  ⟨3548210,3834657⟩,
  ⟨3548172,3834623⟩
]

theorem screenB558500Block14560_14592 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14560 screenB558500Boundary14592 screenB558500Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14560 screenB558500Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14592_14624 : List CellEndpoint := [
  ⟨3548135,3834589⟩,
  ⟨3548097,3834556⟩,
  ⟨3548059,3834522⟩,
  ⟨3548022,3834488⟩,
  ⟨3547984,3834455⟩,
  ⟨3547946,3834421⟩,
  ⟨3547908,3834387⟩,
  ⟨3547871,3834354⟩,
  ⟨3547833,3834320⟩,
  ⟨3547795,3834286⟩,
  ⟨3547758,3834252⟩,
  ⟨3547720,3834219⟩,
  ⟨3547682,3834185⟩,
  ⟨3547645,3834151⟩,
  ⟨3547607,3834118⟩,
  ⟨3547569,3834084⟩,
  ⟨3547532,3834050⟩,
  ⟨3547494,3834017⟩,
  ⟨3547456,3833983⟩,
  ⟨3547419,3833950⟩,
  ⟨3547381,3833916⟩,
  ⟨3547343,3833882⟩,
  ⟨3547306,3833849⟩,
  ⟨3547268,3833815⟩,
  ⟨3547230,3833781⟩,
  ⟨3547193,3833748⟩,
  ⟨3547155,3833714⟩,
  ⟨3547117,3833680⟩,
  ⟨3547080,3833647⟩,
  ⟨3547042,3833613⟩,
  ⟨3547004,3833579⟩,
  ⟨3546967,3833546⟩
]

theorem screenB558500Block14592_14624 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14592 screenB558500Boundary14624 screenB558500Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14592 screenB558500Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14624_14656 : List CellEndpoint := [
  ⟨3546929,3833512⟩,
  ⟨3546891,3833479⟩,
  ⟨3546854,3833445⟩,
  ⟨3546816,3833411⟩,
  ⟨3546778,3833378⟩,
  ⟨3546741,3833344⟩,
  ⟨3546703,3833311⟩,
  ⟨3546666,3833277⟩,
  ⟨3546628,3833243⟩,
  ⟨3546590,3833210⟩,
  ⟨3546553,3833176⟩,
  ⟨3546515,3833142⟩,
  ⟨3546477,3833109⟩,
  ⟨3546440,3833075⟩,
  ⟨3546402,3833042⟩,
  ⟨3546365,3833008⟩,
  ⟨3546327,3832974⟩,
  ⟨3546289,3832941⟩,
  ⟨3546252,3832907⟩,
  ⟨3546214,3832874⟩,
  ⟨3546176,3832840⟩,
  ⟨3546139,3832807⟩,
  ⟨3546101,3832773⟩,
  ⟨3546064,3832739⟩,
  ⟨3546026,3832706⟩,
  ⟨3545988,3832672⟩,
  ⟨3545951,3832639⟩,
  ⟨3545913,3832605⟩,
  ⟨3545876,3832571⟩,
  ⟨3545838,3832538⟩,
  ⟨3545800,3832504⟩,
  ⟨3545763,3832471⟩
]

theorem screenB558500Block14624_14656 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14624 screenB558500Boundary14656 screenB558500Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14624 screenB558500Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14656_14688 : List CellEndpoint := [
  ⟨3545725,3832437⟩,
  ⟨3545688,3832404⟩,
  ⟨3545650,3832370⟩,
  ⟨3545613,3832337⟩,
  ⟨3545575,3832303⟩,
  ⟨3545537,3832269⟩,
  ⟨3545500,3832236⟩,
  ⟨3545462,3832202⟩,
  ⟨3545425,3832169⟩,
  ⟨3545387,3832135⟩,
  ⟨3545350,3832102⟩,
  ⟨3545312,3832068⟩,
  ⟨3545274,3832035⟩,
  ⟨3545237,3832001⟩,
  ⟨3545199,3831968⟩,
  ⟨3545162,3831934⟩,
  ⟨3545124,3831901⟩,
  ⟨3545087,3831867⟩,
  ⟨3545049,3831833⟩,
  ⟨3545012,3831800⟩,
  ⟨3544974,3831766⟩,
  ⟨3544936,3831733⟩,
  ⟨3544899,3831699⟩,
  ⟨3544861,3831666⟩,
  ⟨3544824,3831632⟩,
  ⟨3544786,3831599⟩,
  ⟨3544749,3831565⟩,
  ⟨3544711,3831532⟩,
  ⟨3544674,3831498⟩,
  ⟨3544636,3831465⟩,
  ⟨3544599,3831431⟩,
  ⟨3544561,3831398⟩
]

theorem screenB558500Block14656_14688 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14656 screenB558500Boundary14688 screenB558500Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14656 screenB558500Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14688_14720 : List CellEndpoint := [
  ⟨3544524,3831364⟩,
  ⟨3544486,3831331⟩,
  ⟨3544449,3831297⟩,
  ⟨3544411,3831264⟩,
  ⟨3544374,3831230⟩,
  ⟨3544336,3831197⟩,
  ⟨3544299,3831163⟩,
  ⟨3544261,3831130⟩,
  ⟨3544224,3831096⟩,
  ⟨3544186,3831063⟩,
  ⟨3544149,3831029⟩,
  ⟨3544111,3830996⟩,
  ⟨3544074,3830963⟩,
  ⟨3544036,3830929⟩,
  ⟨3543999,3830896⟩,
  ⟨3543961,3830862⟩,
  ⟨3543924,3830829⟩,
  ⟨3543886,3830795⟩,
  ⟨3543849,3830762⟩,
  ⟨3543811,3830728⟩,
  ⟨3543774,3830695⟩,
  ⟨3543736,3830661⟩,
  ⟨3543699,3830628⟩,
  ⟨3543661,3830594⟩,
  ⟨3543624,3830561⟩,
  ⟨3543586,3830528⟩,
  ⟨3543549,3830494⟩,
  ⟨3543511,3830461⟩,
  ⟨3543474,3830427⟩,
  ⟨3543436,3830394⟩,
  ⟨3543399,3830360⟩,
  ⟨3543362,3830327⟩
]

theorem screenB558500Block14688_14720 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14688 screenB558500Boundary14720 screenB558500Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14688 screenB558500Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14720_14752 : List CellEndpoint := [
  ⟨3543324,3830293⟩,
  ⟨3543287,3830260⟩,
  ⟨3543249,3830227⟩,
  ⟨3543212,3830193⟩,
  ⟨3543174,3830160⟩,
  ⟨3543137,3830126⟩,
  ⟨3543099,3830093⟩,
  ⟨3543062,3830059⟩,
  ⟨3543025,3830026⟩,
  ⟨3542987,3829993⟩,
  ⟨3542950,3829959⟩,
  ⟨3542912,3829926⟩,
  ⟨3542875,3829892⟩,
  ⟨3542837,3829859⟩,
  ⟨3542800,3829826⟩,
  ⟨3542763,3829792⟩,
  ⟨3542725,3829759⟩,
  ⟨3542688,3829725⟩,
  ⟨3542650,3829692⟩,
  ⟨3542613,3829659⟩,
  ⟨3542575,3829625⟩,
  ⟨3542538,3829592⟩,
  ⟨3542501,3829558⟩,
  ⟨3542463,3829525⟩,
  ⟨3542426,3829492⟩,
  ⟨3542388,3829458⟩,
  ⟨3542351,3829425⟩,
  ⟨3542314,3829392⟩,
  ⟨3542276,3829358⟩,
  ⟨3542239,3829325⟩,
  ⟨3542201,3829291⟩,
  ⟨3542164,3829258⟩
]

theorem screenB558500Block14720_14752 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14720 screenB558500Boundary14752 screenB558500Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14720 screenB558500Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14752_14784 : List CellEndpoint := [
  ⟨3542127,3829225⟩,
  ⟨3542089,3829191⟩,
  ⟨3542052,3829158⟩,
  ⟨3542014,3829125⟩,
  ⟨3541977,3829091⟩,
  ⟨3541940,3829058⟩,
  ⟨3541902,3829025⟩,
  ⟨3541865,3828991⟩,
  ⟨3541828,3828958⟩,
  ⟨3541790,3828924⟩,
  ⟨3541753,3828891⟩,
  ⟨3541715,3828858⟩,
  ⟨3541678,3828824⟩,
  ⟨3541641,3828791⟩,
  ⟨3541603,3828758⟩,
  ⟨3541566,3828724⟩,
  ⟨3541529,3828691⟩,
  ⟨3541491,3828658⟩,
  ⟨3541454,3828624⟩,
  ⟨3541417,3828591⟩,
  ⟨3541379,3828558⟩,
  ⟨3541342,3828524⟩,
  ⟨3541305,3828491⟩,
  ⟨3541267,3828458⟩,
  ⟨3541230,3828424⟩,
  ⟨3541193,3828391⟩,
  ⟨3541155,3828358⟩,
  ⟨3541118,3828324⟩,
  ⟨3541081,3828291⟩,
  ⟨3541043,3828258⟩,
  ⟨3541006,3828225⟩,
  ⟨3540968,3828191⟩
]

theorem screenB558500Block14752_14784 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14752 screenB558500Boundary14784 screenB558500Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14752 screenB558500Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14784_14816 : List CellEndpoint := [
  ⟨3540931,3828158⟩,
  ⟨3540894,3828125⟩,
  ⟨3540856,3828091⟩,
  ⟨3540819,3828058⟩,
  ⟨3540782,3828025⟩,
  ⟨3540745,3827991⟩,
  ⟨3540707,3827958⟩,
  ⟨3540670,3827925⟩,
  ⟨3540633,3827892⟩,
  ⟨3540595,3827858⟩,
  ⟨3540558,3827825⟩,
  ⟨3540521,3827792⟩,
  ⟨3540483,3827758⟩,
  ⟨3540446,3827725⟩,
  ⟨3540409,3827692⟩,
  ⟨3540371,3827659⟩,
  ⟨3540334,3827625⟩,
  ⟨3540297,3827592⟩,
  ⟨3540259,3827559⟩,
  ⟨3540222,3827526⟩,
  ⟨3540185,3827492⟩,
  ⟨3540148,3827459⟩,
  ⟨3540110,3827426⟩,
  ⟨3540073,3827392⟩,
  ⟨3540036,3827359⟩,
  ⟨3539998,3827326⟩,
  ⟨3539961,3827293⟩,
  ⟨3539924,3827259⟩,
  ⟨3539887,3827226⟩,
  ⟨3539849,3827193⟩,
  ⟨3539812,3827160⟩,
  ⟨3539775,3827126⟩
]

theorem screenB558500Block14784_14816 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14784 screenB558500Boundary14816 screenB558500Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14784 screenB558500Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14816_14848 : List CellEndpoint := [
  ⟨3539737,3827093⟩,
  ⟨3539700,3827060⟩,
  ⟨3539663,3827027⟩,
  ⟨3539626,3826994⟩,
  ⟨3539588,3826960⟩,
  ⟨3539551,3826927⟩,
  ⟨3539514,3826894⟩,
  ⟨3539477,3826861⟩,
  ⟨3539439,3826827⟩,
  ⟨3539402,3826794⟩,
  ⟨3539365,3826761⟩,
  ⟨3539328,3826728⟩,
  ⟨3539290,3826695⟩,
  ⟨3539253,3826661⟩,
  ⟨3539216,3826628⟩,
  ⟨3539179,3826595⟩,
  ⟨3539141,3826562⟩,
  ⟨3539104,3826528⟩,
  ⟨3539067,3826495⟩,
  ⟨3539030,3826462⟩,
  ⟨3538993,3826429⟩,
  ⟨3538955,3826396⟩,
  ⟨3538918,3826362⟩,
  ⟨3538881,3826329⟩,
  ⟨3538844,3826296⟩,
  ⟨3538806,3826263⟩,
  ⟨3538769,3826230⟩,
  ⟨3538732,3826196⟩,
  ⟨3538695,3826163⟩,
  ⟨3538658,3826130⟩,
  ⟨3538620,3826097⟩,
  ⟨3538583,3826064⟩
]

theorem screenB558500Block14816_14848 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14816 screenB558500Boundary14848 screenB558500Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14816 screenB558500Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14848_14880 : List CellEndpoint := [
  ⟨3538546,3826031⟩,
  ⟨3538509,3825997⟩,
  ⟨3538472,3825964⟩,
  ⟨3538434,3825931⟩,
  ⟨3538397,3825898⟩,
  ⟨3538360,3825865⟩,
  ⟨3538323,3825832⟩,
  ⟨3538286,3825798⟩,
  ⟨3538248,3825765⟩,
  ⟨3538211,3825732⟩,
  ⟨3538174,3825699⟩,
  ⟨3538137,3825666⟩,
  ⟨3538100,3825633⟩,
  ⟨3538062,3825599⟩,
  ⟨3538025,3825566⟩,
  ⟨3537988,3825533⟩,
  ⟨3537951,3825500⟩,
  ⟨3537914,3825467⟩,
  ⟨3537877,3825434⟩,
  ⟨3537839,3825401⟩,
  ⟨3537802,3825367⟩,
  ⟨3537765,3825334⟩,
  ⟨3537728,3825301⟩,
  ⟨3537691,3825268⟩,
  ⟨3537654,3825235⟩,
  ⟨3537616,3825202⟩,
  ⟨3537579,3825169⟩,
  ⟨3537542,3825136⟩,
  ⟨3537505,3825102⟩,
  ⟨3537468,3825069⟩,
  ⟨3537431,3825036⟩,
  ⟨3537394,3825003⟩
]

theorem screenB558500Block14848_14880 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14848 screenB558500Boundary14880 screenB558500Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14848 screenB558500Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14880_14912 : List CellEndpoint := [
  ⟨3537356,3824970⟩,
  ⟨3537319,3824937⟩,
  ⟨3537282,3824904⟩,
  ⟨3537245,3824871⟩,
  ⟨3537208,3824837⟩,
  ⟨3537171,3824804⟩,
  ⟨3537134,3824771⟩,
  ⟨3537097,3824738⟩,
  ⟨3537059,3824705⟩,
  ⟨3537022,3824672⟩,
  ⟨3536985,3824639⟩,
  ⟨3536948,3824606⟩,
  ⟨3536911,3824573⟩,
  ⟨3536874,3824540⟩,
  ⟨3536837,3824507⟩,
  ⟨3536800,3824473⟩,
  ⟨3536762,3824440⟩,
  ⟨3536725,3824407⟩,
  ⟨3536688,3824374⟩,
  ⟨3536651,3824341⟩,
  ⟨3536614,3824308⟩,
  ⟨3536577,3824275⟩,
  ⟨3536540,3824242⟩,
  ⟨3536503,3824209⟩,
  ⟨3536466,3824176⟩,
  ⟨3536429,3824143⟩,
  ⟨3536391,3824110⟩,
  ⟨3536354,3824077⟩,
  ⟨3536317,3824044⟩,
  ⟨3536280,3824010⟩,
  ⟨3536243,3823977⟩,
  ⟨3536206,3823944⟩
]

theorem screenB558500Block14880_14912 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14880 screenB558500Boundary14912 screenB558500Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14880 screenB558500Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14912_14944 : List CellEndpoint := [
  ⟨3536169,3823911⟩,
  ⟨3536132,3823878⟩,
  ⟨3536095,3823845⟩,
  ⟨3536058,3823812⟩,
  ⟨3536021,3823779⟩,
  ⟨3535984,3823746⟩,
  ⟨3535947,3823713⟩,
  ⟨3535910,3823680⟩,
  ⟨3535872,3823647⟩,
  ⟨3535835,3823614⟩,
  ⟨3535798,3823581⟩,
  ⟨3535761,3823548⟩,
  ⟨3535724,3823515⟩,
  ⟨3535687,3823482⟩,
  ⟨3535650,3823449⟩,
  ⟨3535613,3823416⟩,
  ⟨3535576,3823383⟩,
  ⟨3535539,3823350⟩,
  ⟨3535502,3823317⟩,
  ⟨3535465,3823284⟩,
  ⟨3535428,3823251⟩,
  ⟨3535391,3823218⟩,
  ⟨3535354,3823185⟩,
  ⟨3535317,3823152⟩,
  ⟨3535280,3823119⟩,
  ⟨3535243,3823086⟩,
  ⟨3535206,3823053⟩,
  ⟨3535169,3823020⟩,
  ⟨3535132,3822987⟩,
  ⟨3535095,3822954⟩,
  ⟨3535058,3822921⟩,
  ⟨3535021,3822888⟩
]

theorem screenB558500Block14912_14944 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14912 screenB558500Boundary14944 screenB558500Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14912 screenB558500Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14944_14976 : List CellEndpoint := [
  ⟨3534984,3822855⟩,
  ⟨3534946,3822822⟩,
  ⟨3534909,3822789⟩,
  ⟨3534872,3822756⟩,
  ⟨3534835,3822723⟩,
  ⟨3534798,3822690⟩,
  ⟨3534761,3822657⟩,
  ⟨3534724,3822624⟩,
  ⟨3534687,3822591⟩,
  ⟨3534650,3822558⟩,
  ⟨3534613,3822525⟩,
  ⟨3534576,3822492⟩,
  ⟨3534539,3822459⟩,
  ⟨3534502,3822426⟩,
  ⟨3534465,3822393⟩,
  ⟨3534428,3822360⟩,
  ⟨3534391,3822327⟩,
  ⟨3534354,3822294⟩,
  ⟨3534317,3822261⟩,
  ⟨3534280,3822228⟩,
  ⟨3534243,3822195⟩,
  ⟨3534207,3822162⟩,
  ⟨3534170,3822129⟩,
  ⟨3534133,3822096⟩,
  ⟨3534096,3822064⟩,
  ⟨3534059,3822031⟩,
  ⟨3534022,3821998⟩,
  ⟨3533985,3821965⟩,
  ⟨3533948,3821932⟩,
  ⟨3533911,3821899⟩,
  ⟨3533874,3821866⟩,
  ⟨3533837,3821833⟩
]

theorem screenB558500Block14944_14976 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14944 screenB558500Boundary14976 screenB558500Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14944 screenB558500Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14976_15008 : List CellEndpoint := [
  ⟨3533800,3821800⟩,
  ⟨3533763,3821767⟩,
  ⟨3533726,3821734⟩,
  ⟨3533689,3821701⟩,
  ⟨3533652,3821668⟩,
  ⟨3533615,3821635⟩,
  ⟨3533578,3821603⟩,
  ⟨3533541,3821570⟩,
  ⟨3533504,3821537⟩,
  ⟨3533467,3821504⟩,
  ⟨3533430,3821471⟩,
  ⟨3533393,3821438⟩,
  ⟨3533356,3821405⟩,
  ⟨3533320,3821372⟩,
  ⟨3533283,3821339⟩,
  ⟨3533246,3821306⟩,
  ⟨3533209,3821274⟩,
  ⟨3533172,3821241⟩,
  ⟨3533135,3821208⟩,
  ⟨3533098,3821175⟩,
  ⟨3533061,3821142⟩,
  ⟨3533024,3821109⟩,
  ⟨3532987,3821076⟩,
  ⟨3532950,3821043⟩,
  ⟨3532913,3821010⟩,
  ⟨3532876,3820978⟩,
  ⟨3532840,3820945⟩,
  ⟨3532803,3820912⟩,
  ⟨3532766,3820879⟩,
  ⟨3532729,3820846⟩,
  ⟨3532692,3820813⟩,
  ⟨3532655,3820780⟩
]

theorem screenB558500Block14976_15008 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14976 screenB558500Boundary15008 screenB558500Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 14976 screenB558500Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15008_15040 : List CellEndpoint := [
  ⟨3532618,3820747⟩,
  ⟨3532581,3820715⟩,
  ⟨3532544,3820682⟩,
  ⟨3532507,3820649⟩,
  ⟨3532471,3820616⟩,
  ⟨3532434,3820583⟩,
  ⟨3532397,3820550⟩,
  ⟨3532360,3820517⟩,
  ⟨3532323,3820485⟩,
  ⟨3532286,3820452⟩,
  ⟨3532249,3820419⟩,
  ⟨3532212,3820386⟩,
  ⟨3532176,3820353⟩,
  ⟨3532139,3820320⟩,
  ⟨3532102,3820288⟩,
  ⟨3532065,3820255⟩,
  ⟨3532028,3820222⟩,
  ⟨3531991,3820189⟩,
  ⟨3531954,3820156⟩,
  ⟨3531917,3820123⟩,
  ⟨3531881,3820091⟩,
  ⟨3531844,3820058⟩,
  ⟨3531807,3820025⟩,
  ⟨3531770,3819992⟩,
  ⟨3531733,3819959⟩,
  ⟨3531696,3819926⟩,
  ⟨3531659,3819894⟩,
  ⟨3531623,3819861⟩,
  ⟨3531586,3819828⟩,
  ⟨3531549,3819795⟩,
  ⟨3531512,3819762⟩,
  ⟨3531475,3819730⟩
]

theorem screenB558500Block15008_15040 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15008 screenB558500Boundary15040 screenB558500Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15008 screenB558500Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15040_15072 : List CellEndpoint := [
  ⟨3531438,3819697⟩,
  ⟨3531402,3819664⟩,
  ⟨3531365,3819631⟩,
  ⟨3531328,3819598⟩,
  ⟨3531291,3819566⟩,
  ⟨3531254,3819533⟩,
  ⟨3531217,3819500⟩,
  ⟨3531181,3819467⟩,
  ⟨3531144,3819434⟩,
  ⟨3531107,3819402⟩,
  ⟨3531070,3819369⟩,
  ⟨3531033,3819336⟩,
  ⟨3530997,3819303⟩,
  ⟨3530960,3819271⟩,
  ⟨3530923,3819238⟩,
  ⟨3530886,3819205⟩,
  ⟨3530849,3819172⟩,
  ⟨3530813,3819139⟩,
  ⟨3530776,3819107⟩,
  ⟨3530739,3819074⟩,
  ⟨3530702,3819041⟩,
  ⟨3530665,3819008⟩,
  ⟨3530629,3818976⟩,
  ⟨3530592,3818943⟩,
  ⟨3530555,3818910⟩,
  ⟨3530518,3818877⟩,
  ⟨3530481,3818845⟩,
  ⟨3530445,3818812⟩,
  ⟨3530408,3818779⟩,
  ⟨3530371,3818746⟩,
  ⟨3530334,3818714⟩,
  ⟨3530298,3818681⟩
]

theorem screenB558500Block15040_15072 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15040 screenB558500Boundary15072 screenB558500Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15040 screenB558500Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15072_15104 : List CellEndpoint := [
  ⟨3530261,3818648⟩,
  ⟨3530224,3818615⟩,
  ⟨3530187,3818583⟩,
  ⟨3530150,3818550⟩,
  ⟨3530114,3818517⟩,
  ⟨3530077,3818484⟩,
  ⟨3530040,3818452⟩,
  ⟨3530003,3818419⟩,
  ⟨3529967,3818386⟩,
  ⟨3529930,3818354⟩,
  ⟨3529893,3818321⟩,
  ⟨3529856,3818288⟩,
  ⟨3529820,3818255⟩,
  ⟨3529783,3818223⟩,
  ⟨3529746,3818190⟩,
  ⟨3529709,3818157⟩,
  ⟨3529673,3818125⟩,
  ⟨3529636,3818092⟩,
  ⟨3529599,3818059⟩,
  ⟨3529562,3818026⟩,
  ⟨3529526,3817994⟩,
  ⟨3529489,3817961⟩,
  ⟨3529452,3817928⟩,
  ⟨3529416,3817896⟩,
  ⟨3529379,3817863⟩,
  ⟨3529342,3817830⟩,
  ⟨3529305,3817798⟩,
  ⟨3529269,3817765⟩,
  ⟨3529232,3817732⟩,
  ⟨3529195,3817699⟩,
  ⟨3529158,3817667⟩,
  ⟨3529122,3817634⟩
]

theorem screenB558500Block15072_15104 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15072 screenB558500Boundary15104 screenB558500Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15072 screenB558500Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15104_15136 : List CellEndpoint := [
  ⟨3529085,3817601⟩,
  ⟨3529048,3817569⟩,
  ⟨3529012,3817536⟩,
  ⟨3528975,3817503⟩,
  ⟨3528938,3817471⟩,
  ⟨3528901,3817438⟩,
  ⟨3528865,3817405⟩,
  ⟨3528828,3817373⟩,
  ⟨3528791,3817340⟩,
  ⟨3528755,3817307⟩,
  ⟨3528718,3817275⟩,
  ⟨3528681,3817242⟩,
  ⟨3528645,3817209⟩,
  ⟨3528608,3817177⟩,
  ⟨3528571,3817144⟩,
  ⟨3528535,3817111⟩,
  ⟨3528498,3817079⟩,
  ⟨3528461,3817046⟩,
  ⟨3528424,3817014⟩,
  ⟨3528388,3816981⟩,
  ⟨3528351,3816948⟩,
  ⟨3528314,3816916⟩,
  ⟨3528278,3816883⟩,
  ⟨3528241,3816850⟩,
  ⟨3528204,3816818⟩,
  ⟨3528168,3816785⟩,
  ⟨3528131,3816752⟩,
  ⟨3528094,3816720⟩,
  ⟨3528058,3816687⟩,
  ⟨3528021,3816655⟩,
  ⟨3527984,3816622⟩,
  ⟨3527948,3816589⟩
]

theorem screenB558500Block15104_15136 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15104 screenB558500Boundary15136 screenB558500Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15104 screenB558500Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15136_15168 : List CellEndpoint := [
  ⟨3527911,3816557⟩,
  ⟨3527874,3816524⟩,
  ⟨3527838,3816491⟩,
  ⟨3527801,3816459⟩,
  ⟨3527764,3816426⟩,
  ⟨3527728,3816394⟩,
  ⟨3527691,3816361⟩,
  ⟨3527655,3816328⟩,
  ⟨3527618,3816296⟩,
  ⟨3527581,3816263⟩,
  ⟨3527545,3816231⟩,
  ⟨3527508,3816198⟩,
  ⟨3527471,3816165⟩,
  ⟨3527435,3816133⟩,
  ⟨3527398,3816100⟩,
  ⟨3527362,3816068⟩,
  ⟨3527325,3816035⟩,
  ⟨3527288,3816002⟩,
  ⟨3527252,3815970⟩,
  ⟨3527215,3815937⟩,
  ⟨3527178,3815905⟩,
  ⟨3527142,3815872⟩,
  ⟨3527105,3815840⟩,
  ⟨3527069,3815807⟩,
  ⟨3527032,3815774⟩,
  ⟨3526995,3815742⟩,
  ⟨3526959,3815709⟩,
  ⟨3526922,3815677⟩,
  ⟨3526886,3815644⟩,
  ⟨3526849,3815612⟩,
  ⟨3526812,3815579⟩,
  ⟨3526776,3815546⟩
]

theorem screenB558500Block15136_15168 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15136 screenB558500Boundary15168 screenB558500Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15136 screenB558500Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15168_15200 : List CellEndpoint := [
  ⟨3526739,3815514⟩,
  ⟨3526703,3815481⟩,
  ⟨3526666,3815449⟩,
  ⟨3526629,3815416⟩,
  ⟨3526593,3815384⟩,
  ⟨3526556,3815351⟩,
  ⟨3526520,3815319⟩,
  ⟨3526483,3815286⟩,
  ⟨3526447,3815254⟩,
  ⟨3526410,3815221⟩,
  ⟨3526373,3815188⟩,
  ⟨3526337,3815156⟩,
  ⟨3526300,3815123⟩,
  ⟨3526264,3815091⟩,
  ⟨3526227,3815058⟩,
  ⟨3526191,3815026⟩,
  ⟨3526154,3814993⟩,
  ⟨3526117,3814961⟩,
  ⟨3526081,3814928⟩,
  ⟨3526044,3814896⟩,
  ⟨3526008,3814863⟩,
  ⟨3525971,3814831⟩,
  ⟨3525935,3814798⟩,
  ⟨3525898,3814766⟩,
  ⟨3525862,3814733⟩,
  ⟨3525825,3814701⟩,
  ⟨3525788,3814668⟩,
  ⟨3525752,3814636⟩,
  ⟨3525715,3814603⟩,
  ⟨3525679,3814571⟩,
  ⟨3525642,3814538⟩,
  ⟨3525606,3814506⟩
]

theorem screenB558500Block15168_15200 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15168 screenB558500Boundary15200 screenB558500Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15168 screenB558500Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15200_15232 : List CellEndpoint := [
  ⟨3525569,3814473⟩,
  ⟨3525533,3814441⟩,
  ⟨3525496,3814408⟩,
  ⟨3525460,3814376⟩,
  ⟨3525423,3814343⟩,
  ⟨3525387,3814311⟩,
  ⟨3525350,3814278⟩,
  ⟨3525313,3814246⟩,
  ⟨3525277,3814213⟩,
  ⟨3525240,3814181⟩,
  ⟨3525204,3814148⟩,
  ⟨3525167,3814116⟩,
  ⟨3525131,3814083⟩,
  ⟨3525094,3814051⟩,
  ⟨3525058,3814018⟩,
  ⟨3525021,3813986⟩,
  ⟨3524985,3813953⟩,
  ⟨3524948,3813921⟩,
  ⟨3524912,3813888⟩,
  ⟨3524875,3813856⟩,
  ⟨3524839,3813824⟩,
  ⟨3524802,3813791⟩,
  ⟨3524766,3813759⟩,
  ⟨3524729,3813726⟩,
  ⟨3524693,3813694⟩,
  ⟨3524656,3813661⟩,
  ⟨3524620,3813629⟩,
  ⟨3524583,3813596⟩,
  ⟨3524547,3813564⟩,
  ⟨3524510,3813531⟩,
  ⟨3524474,3813499⟩,
  ⟨3524438,3813467⟩
]

theorem screenB558500Block15200_15232 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15200 screenB558500Boundary15232 screenB558500Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15200 screenB558500Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15232_15264 : List CellEndpoint := [
  ⟨3524401,3813434⟩,
  ⟨3524365,3813402⟩,
  ⟨3524328,3813369⟩,
  ⟨3524292,3813337⟩,
  ⟨3524255,3813304⟩,
  ⟨3524219,3813272⟩,
  ⟨3524182,3813240⟩,
  ⟨3524146,3813207⟩,
  ⟨3524109,3813175⟩,
  ⟨3524073,3813142⟩,
  ⟨3524036,3813110⟩,
  ⟨3524000,3813077⟩,
  ⟨3523963,3813045⟩,
  ⟨3523927,3813013⟩,
  ⟨3523891,3812980⟩,
  ⟨3523854,3812948⟩,
  ⟨3523818,3812915⟩,
  ⟨3523781,3812883⟩,
  ⟨3523745,3812851⟩,
  ⟨3523708,3812818⟩,
  ⟨3523672,3812786⟩,
  ⟨3523636,3812753⟩,
  ⟨3523599,3812721⟩,
  ⟨3523563,3812689⟩,
  ⟨3523526,3812656⟩,
  ⟨3523490,3812624⟩,
  ⟨3523453,3812591⟩,
  ⟨3523417,3812559⟩,
  ⟨3523381,3812527⟩,
  ⟨3523344,3812494⟩,
  ⟨3523308,3812462⟩,
  ⟨3523271,3812430⟩
]

theorem screenB558500Block15232_15264 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15232 screenB558500Boundary15264 screenB558500Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15232 screenB558500Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15264_15296 : List CellEndpoint := [
  ⟨3523235,3812397⟩,
  ⟨3523198,3812365⟩,
  ⟨3523162,3812332⟩,
  ⟨3523126,3812300⟩,
  ⟨3523089,3812268⟩,
  ⟨3523053,3812235⟩,
  ⟨3523016,3812203⟩,
  ⟨3522980,3812171⟩,
  ⟨3522944,3812138⟩,
  ⟨3522907,3812106⟩,
  ⟨3522871,3812073⟩,
  ⟨3522834,3812041⟩,
  ⟨3522798,3812009⟩,
  ⟨3522762,3811976⟩,
  ⟨3522725,3811944⟩,
  ⟨3522689,3811912⟩,
  ⟨3522652,3811879⟩,
  ⟨3522616,3811847⟩,
  ⟨3522580,3811815⟩,
  ⟨3522543,3811782⟩,
  ⟨3522507,3811750⟩,
  ⟨3522470,3811718⟩,
  ⟨3522434,3811685⟩,
  ⟨3522398,3811653⟩,
  ⟨3522361,3811621⟩,
  ⟨3522325,3811588⟩,
  ⟨3522289,3811556⟩,
  ⟨3522252,3811524⟩,
  ⟨3522216,3811491⟩,
  ⟨3522180,3811459⟩,
  ⟨3522143,3811427⟩,
  ⟨3522107,3811394⟩
]

theorem screenB558500Block15264_15296 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15264 screenB558500Boundary15296 screenB558500Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15264 screenB558500Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15296_15328 : List CellEndpoint := [
  ⟨3522070,3811362⟩,
  ⟨3522034,3811330⟩,
  ⟨3521998,3811297⟩,
  ⟨3521961,3811265⟩,
  ⟨3521925,3811233⟩,
  ⟨3521889,3811201⟩,
  ⟨3521852,3811168⟩,
  ⟨3521816,3811136⟩,
  ⟨3521780,3811104⟩,
  ⟨3521743,3811071⟩,
  ⟨3521707,3811039⟩,
  ⟨3521671,3811007⟩,
  ⟨3521634,3810974⟩,
  ⟨3521598,3810942⟩,
  ⟨3521562,3810910⟩,
  ⟨3521525,3810878⟩,
  ⟨3521489,3810845⟩,
  ⟨3521453,3810813⟩,
  ⟨3521416,3810781⟩,
  ⟨3521380,3810748⟩,
  ⟨3521344,3810716⟩,
  ⟨3521307,3810684⟩,
  ⟨3521271,3810652⟩,
  ⟨3521235,3810619⟩,
  ⟨3521198,3810587⟩,
  ⟨3521162,3810555⟩,
  ⟨3521126,3810523⟩,
  ⟨3521090,3810490⟩,
  ⟨3521053,3810458⟩,
  ⟨3521017,3810426⟩,
  ⟨3520981,3810393⟩,
  ⟨3520944,3810361⟩
]

theorem screenB558500Block15296_15328 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15296 screenB558500Boundary15328 screenB558500Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15296 screenB558500Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows15328_15360 : List CellEndpoint := [
  ⟨3520908,3810329⟩,
  ⟨3520872,3810297⟩,
  ⟨3520835,3810264⟩,
  ⟨3520799,3810232⟩,
  ⟨3520763,3810200⟩,
  ⟨3520727,3810168⟩,
  ⟨3520690,3810135⟩,
  ⟨3520654,3810103⟩,
  ⟨3520618,3810071⟩,
  ⟨3520581,3810039⟩,
  ⟨3520545,3810006⟩,
  ⟨3520509,3809974⟩,
  ⟨3520473,3809942⟩,
  ⟨3520436,3809910⟩,
  ⟨3520400,3809878⟩,
  ⟨3520364,3809845⟩,
  ⟨3520327,3809813⟩,
  ⟨3520291,3809781⟩,
  ⟨3520255,3809749⟩,
  ⟨3520219,3809716⟩,
  ⟨3520182,3809684⟩,
  ⟨3520146,3809652⟩,
  ⟨3520110,3809620⟩,
  ⟨3520074,3809588⟩,
  ⟨3520037,3809555⟩,
  ⟨3520001,3809523⟩,
  ⟨3519965,3809491⟩,
  ⟨3519929,3809459⟩,
  ⟨3519892,3809426⟩,
  ⟨3519856,3809394⟩,
  ⟨3519820,3809362⟩,
  ⟨3519784,3809330⟩
]

theorem screenB558500Block15328_15360 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15328 screenB558500Boundary15360 screenB558500Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 15328 screenB558500Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows14336_14400 : List CellEndpoint := screenB558500Rows14336_14368++screenB558500Rows14368_14400
theorem screenB558500Block14336_14400 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14336 screenB558500Boundary14400 screenB558500Rows14336_14400 :=
  screenB558500Block14336_14368.append screenB558500Block14368_14400

def screenB558500Rows14400_14464 : List CellEndpoint := screenB558500Rows14400_14432++screenB558500Rows14432_14464
theorem screenB558500Block14400_14464 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14400 screenB558500Boundary14464 screenB558500Rows14400_14464 :=
  screenB558500Block14400_14432.append screenB558500Block14432_14464

def screenB558500Rows14336_14464 : List CellEndpoint := screenB558500Rows14336_14400++screenB558500Rows14400_14464
theorem screenB558500Block14336_14464 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14336 screenB558500Boundary14464 screenB558500Rows14336_14464 :=
  screenB558500Block14336_14400.append screenB558500Block14400_14464

def screenB558500Rows14464_14528 : List CellEndpoint := screenB558500Rows14464_14496++screenB558500Rows14496_14528
theorem screenB558500Block14464_14528 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14464 screenB558500Boundary14528 screenB558500Rows14464_14528 :=
  screenB558500Block14464_14496.append screenB558500Block14496_14528

def screenB558500Rows14528_14592 : List CellEndpoint := screenB558500Rows14528_14560++screenB558500Rows14560_14592
theorem screenB558500Block14528_14592 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14528 screenB558500Boundary14592 screenB558500Rows14528_14592 :=
  screenB558500Block14528_14560.append screenB558500Block14560_14592

def screenB558500Rows14464_14592 : List CellEndpoint := screenB558500Rows14464_14528++screenB558500Rows14528_14592
theorem screenB558500Block14464_14592 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14464 screenB558500Boundary14592 screenB558500Rows14464_14592 :=
  screenB558500Block14464_14528.append screenB558500Block14528_14592

def screenB558500Rows14336_14592 : List CellEndpoint := screenB558500Rows14336_14464++screenB558500Rows14464_14592
theorem screenB558500Block14336_14592 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14336 screenB558500Boundary14592 screenB558500Rows14336_14592 :=
  screenB558500Block14336_14464.append screenB558500Block14464_14592

def screenB558500Rows14592_14656 : List CellEndpoint := screenB558500Rows14592_14624++screenB558500Rows14624_14656
theorem screenB558500Block14592_14656 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14592 screenB558500Boundary14656 screenB558500Rows14592_14656 :=
  screenB558500Block14592_14624.append screenB558500Block14624_14656

def screenB558500Rows14656_14720 : List CellEndpoint := screenB558500Rows14656_14688++screenB558500Rows14688_14720
theorem screenB558500Block14656_14720 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14656 screenB558500Boundary14720 screenB558500Rows14656_14720 :=
  screenB558500Block14656_14688.append screenB558500Block14688_14720

def screenB558500Rows14592_14720 : List CellEndpoint := screenB558500Rows14592_14656++screenB558500Rows14656_14720
theorem screenB558500Block14592_14720 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14592 screenB558500Boundary14720 screenB558500Rows14592_14720 :=
  screenB558500Block14592_14656.append screenB558500Block14656_14720

def screenB558500Rows14720_14784 : List CellEndpoint := screenB558500Rows14720_14752++screenB558500Rows14752_14784
theorem screenB558500Block14720_14784 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14720 screenB558500Boundary14784 screenB558500Rows14720_14784 :=
  screenB558500Block14720_14752.append screenB558500Block14752_14784

def screenB558500Rows14784_14848 : List CellEndpoint := screenB558500Rows14784_14816++screenB558500Rows14816_14848
theorem screenB558500Block14784_14848 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14784 screenB558500Boundary14848 screenB558500Rows14784_14848 :=
  screenB558500Block14784_14816.append screenB558500Block14816_14848

def screenB558500Rows14720_14848 : List CellEndpoint := screenB558500Rows14720_14784++screenB558500Rows14784_14848
theorem screenB558500Block14720_14848 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14720 screenB558500Boundary14848 screenB558500Rows14720_14848 :=
  screenB558500Block14720_14784.append screenB558500Block14784_14848

def screenB558500Rows14592_14848 : List CellEndpoint := screenB558500Rows14592_14720++screenB558500Rows14720_14848
theorem screenB558500Block14592_14848 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14592 screenB558500Boundary14848 screenB558500Rows14592_14848 :=
  screenB558500Block14592_14720.append screenB558500Block14720_14848

def screenB558500Rows14336_14848 : List CellEndpoint := screenB558500Rows14336_14592++screenB558500Rows14592_14848
theorem screenB558500Block14336_14848 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14336 screenB558500Boundary14848 screenB558500Rows14336_14848 :=
  screenB558500Block14336_14592.append screenB558500Block14592_14848

def screenB558500Rows14848_14912 : List CellEndpoint := screenB558500Rows14848_14880++screenB558500Rows14880_14912
theorem screenB558500Block14848_14912 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14848 screenB558500Boundary14912 screenB558500Rows14848_14912 :=
  screenB558500Block14848_14880.append screenB558500Block14880_14912

def screenB558500Rows14912_14976 : List CellEndpoint := screenB558500Rows14912_14944++screenB558500Rows14944_14976
theorem screenB558500Block14912_14976 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14912 screenB558500Boundary14976 screenB558500Rows14912_14976 :=
  screenB558500Block14912_14944.append screenB558500Block14944_14976

def screenB558500Rows14848_14976 : List CellEndpoint := screenB558500Rows14848_14912++screenB558500Rows14912_14976
theorem screenB558500Block14848_14976 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14848 screenB558500Boundary14976 screenB558500Rows14848_14976 :=
  screenB558500Block14848_14912.append screenB558500Block14912_14976

def screenB558500Rows14976_15040 : List CellEndpoint := screenB558500Rows14976_15008++screenB558500Rows15008_15040
theorem screenB558500Block14976_15040 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14976 screenB558500Boundary15040 screenB558500Rows14976_15040 :=
  screenB558500Block14976_15008.append screenB558500Block15008_15040

def screenB558500Rows15040_15104 : List CellEndpoint := screenB558500Rows15040_15072++screenB558500Rows15072_15104
theorem screenB558500Block15040_15104 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15040 screenB558500Boundary15104 screenB558500Rows15040_15104 :=
  screenB558500Block15040_15072.append screenB558500Block15072_15104

def screenB558500Rows14976_15104 : List CellEndpoint := screenB558500Rows14976_15040++screenB558500Rows15040_15104
theorem screenB558500Block14976_15104 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14976 screenB558500Boundary15104 screenB558500Rows14976_15104 :=
  screenB558500Block14976_15040.append screenB558500Block15040_15104

def screenB558500Rows14848_15104 : List CellEndpoint := screenB558500Rows14848_14976++screenB558500Rows14976_15104
theorem screenB558500Block14848_15104 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14848 screenB558500Boundary15104 screenB558500Rows14848_15104 :=
  screenB558500Block14848_14976.append screenB558500Block14976_15104

def screenB558500Rows15104_15168 : List CellEndpoint := screenB558500Rows15104_15136++screenB558500Rows15136_15168
theorem screenB558500Block15104_15168 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15104 screenB558500Boundary15168 screenB558500Rows15104_15168 :=
  screenB558500Block15104_15136.append screenB558500Block15136_15168

def screenB558500Rows15168_15232 : List CellEndpoint := screenB558500Rows15168_15200++screenB558500Rows15200_15232
theorem screenB558500Block15168_15232 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15168 screenB558500Boundary15232 screenB558500Rows15168_15232 :=
  screenB558500Block15168_15200.append screenB558500Block15200_15232

def screenB558500Rows15104_15232 : List CellEndpoint := screenB558500Rows15104_15168++screenB558500Rows15168_15232
theorem screenB558500Block15104_15232 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15104 screenB558500Boundary15232 screenB558500Rows15104_15232 :=
  screenB558500Block15104_15168.append screenB558500Block15168_15232

def screenB558500Rows15232_15296 : List CellEndpoint := screenB558500Rows15232_15264++screenB558500Rows15264_15296
theorem screenB558500Block15232_15296 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15232 screenB558500Boundary15296 screenB558500Rows15232_15296 :=
  screenB558500Block15232_15264.append screenB558500Block15264_15296

def screenB558500Rows15296_15360 : List CellEndpoint := screenB558500Rows15296_15328++screenB558500Rows15328_15360
theorem screenB558500Block15296_15360 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15296 screenB558500Boundary15360 screenB558500Rows15296_15360 :=
  screenB558500Block15296_15328.append screenB558500Block15328_15360

def screenB558500Rows15232_15360 : List CellEndpoint := screenB558500Rows15232_15296++screenB558500Rows15296_15360
theorem screenB558500Block15232_15360 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15232 screenB558500Boundary15360 screenB558500Rows15232_15360 :=
  screenB558500Block15232_15296.append screenB558500Block15296_15360

def screenB558500Rows15104_15360 : List CellEndpoint := screenB558500Rows15104_15232++screenB558500Rows15232_15360
theorem screenB558500Block15104_15360 : GridCertificateBlock screenB558500Parameters screenB558500Boundary15104 screenB558500Boundary15360 screenB558500Rows15104_15360 :=
  screenB558500Block15104_15232.append screenB558500Block15232_15360

def screenB558500Rows14848_15360 : List CellEndpoint := screenB558500Rows14848_15104++screenB558500Rows15104_15360
theorem screenB558500Block14848_15360 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14848 screenB558500Boundary15360 screenB558500Rows14848_15360 :=
  screenB558500Block14848_15104.append screenB558500Block15104_15360

def screenB558500Rows14336_15360 : List CellEndpoint := screenB558500Rows14336_14848++screenB558500Rows14848_15360
theorem screenB558500Block14336_15360 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14336 screenB558500Boundary15360 screenB558500Rows14336_15360 :=
  screenB558500Block14336_14848.append screenB558500Block14848_15360

end V8.RealModel.ScreenGrid
