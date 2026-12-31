import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows05120_05152 : List CellEndpoint := [
  ⟨3633546,3907874⟩,
  ⟨3633446,3907780⟩,
  ⟨3633345,3907685⟩,
  ⟨3633244,3907591⟩,
  ⟨3633143,3907497⟩,
  ⟨3633042,3907402⟩,
  ⟨3632942,3907308⟩,
  ⟨3632841,3907214⟩,
  ⟨3632740,3907119⟩,
  ⟨3632639,3907025⟩,
  ⟨3632539,3906931⟩,
  ⟨3632438,3906837⟩,
  ⟨3632337,3906742⟩,
  ⟨3632237,3906648⟩,
  ⟨3632136,3906554⟩,
  ⟨3632036,3906460⟩,
  ⟨3631935,3906366⟩,
  ⟨3631834,3906272⟩,
  ⟨3631734,3906178⟩,
  ⟨3631633,3906083⟩,
  ⟨3631533,3905989⟩,
  ⟨3631432,3905895⟩,
  ⟨3631332,3905801⟩,
  ⟨3631231,3905707⟩,
  ⟨3631131,3905613⟩,
  ⟨3631031,3905519⟩,
  ⟨3630930,3905425⟩,
  ⟨3630830,3905331⟩,
  ⟨3630729,3905237⟩,
  ⟨3630629,3905143⟩,
  ⟨3630529,3905049⟩,
  ⟨3630428,3904955⟩
]

theorem screenA102700Block05120_05152 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05120 screenA102700Boundary05152 screenA102700Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5120 screenA102700Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05152_05184 : List CellEndpoint := [
  ⟨3630328,3904862⟩,
  ⟨3630228,3904768⟩,
  ⟨3630127,3904674⟩,
  ⟨3630027,3904580⟩,
  ⟨3629927,3904486⟩,
  ⟨3629827,3904392⟩,
  ⟨3629726,3904299⟩,
  ⟨3629626,3904205⟩,
  ⟨3629526,3904111⟩,
  ⟨3629426,3904017⟩,
  ⟨3629326,3903924⟩,
  ⟨3629226,3903830⟩,
  ⟨3629126,3903736⟩,
  ⟨3629025,3903643⟩,
  ⟨3628925,3903549⟩,
  ⟨3628825,3903455⟩,
  ⟨3628725,3903362⟩,
  ⟨3628625,3903268⟩,
  ⟨3628525,3903174⟩,
  ⟨3628425,3903081⟩,
  ⟨3628325,3902987⟩,
  ⟨3628225,3902894⟩,
  ⟨3628125,3902800⟩,
  ⟨3628025,3902707⟩,
  ⟨3627925,3902613⟩,
  ⟨3627826,3902520⟩,
  ⟨3627726,3902426⟩,
  ⟨3627626,3902333⟩,
  ⟨3627526,3902239⟩,
  ⟨3627426,3902146⟩,
  ⟨3627326,3902052⟩,
  ⟨3627227,3901959⟩
]

theorem screenA102700Block05152_05184 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05152 screenA102700Boundary05184 screenA102700Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5152 screenA102700Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05184_05216 : List CellEndpoint := [
  ⟨3627127,3901866⟩,
  ⟨3627027,3901772⟩,
  ⟨3626927,3901679⟩,
  ⟨3626828,3901586⟩,
  ⟨3626728,3901492⟩,
  ⟨3626628,3901399⟩,
  ⟨3626529,3901306⟩,
  ⟨3626429,3901212⟩,
  ⟨3626329,3901119⟩,
  ⟨3626230,3901026⟩,
  ⟨3626130,3900933⟩,
  ⟨3626030,3900840⟩,
  ⟨3625931,3900746⟩,
  ⟨3625831,3900653⟩,
  ⟨3625732,3900560⟩,
  ⟨3625632,3900467⟩,
  ⟨3625533,3900374⟩,
  ⟨3625433,3900281⟩,
  ⟨3625334,3900188⟩,
  ⟨3625234,3900095⟩,
  ⟨3625135,3900002⟩,
  ⟨3625035,3899908⟩,
  ⟨3624936,3899815⟩,
  ⟨3624837,3899722⟩,
  ⟨3624737,3899629⟩,
  ⟨3624638,3899536⟩,
  ⟨3624538,3899444⟩,
  ⟨3624439,3899351⟩,
  ⟨3624340,3899258⟩,
  ⟨3624241,3899165⟩,
  ⟨3624141,3899072⟩,
  ⟨3624042,3898979⟩
]

theorem screenA102700Block05184_05216 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05184 screenA102700Boundary05216 screenA102700Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5184 screenA102700Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05216_05248 : List CellEndpoint := [
  ⟨3623943,3898886⟩,
  ⟨3623844,3898793⟩,
  ⟨3623744,3898700⟩,
  ⟨3623645,3898608⟩,
  ⟨3623546,3898515⟩,
  ⟨3623447,3898422⟩,
  ⟨3623348,3898329⟩,
  ⟨3623249,3898236⟩,
  ⟨3623149,3898144⟩,
  ⟨3623050,3898051⟩,
  ⟨3622951,3897958⟩,
  ⟨3622852,3897866⟩,
  ⟨3622753,3897773⟩,
  ⟨3622654,3897680⟩,
  ⟨3622555,3897588⟩,
  ⟨3622456,3897495⟩,
  ⟨3622357,3897402⟩,
  ⟨3622258,3897310⟩,
  ⟨3622159,3897217⟩,
  ⟨3622060,3897125⟩,
  ⟨3621961,3897032⟩,
  ⟨3621862,3896940⟩,
  ⟨3621764,3896847⟩,
  ⟨3621665,3896755⟩,
  ⟨3621566,3896662⟩,
  ⟨3621467,3896570⟩,
  ⟨3621368,3896477⟩,
  ⟨3621269,3896385⟩,
  ⟨3621171,3896292⟩,
  ⟨3621072,3896200⟩,
  ⟨3620973,3896107⟩,
  ⟨3620874,3896015⟩
]

theorem screenA102700Block05216_05248 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05216 screenA102700Boundary05248 screenA102700Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5216 screenA102700Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05248_05280 : List CellEndpoint := [
  ⟨3620776,3895923⟩,
  ⟨3620677,3895830⟩,
  ⟨3620578,3895738⟩,
  ⟨3620479,3895646⟩,
  ⟨3620381,3895553⟩,
  ⟨3620282,3895461⟩,
  ⟨3620184,3895369⟩,
  ⟨3620085,3895277⟩,
  ⟨3619986,3895184⟩,
  ⟨3619888,3895092⟩,
  ⟨3619789,3895000⟩,
  ⟨3619691,3894908⟩,
  ⟨3619592,3894816⟩,
  ⟨3619494,3894723⟩,
  ⟨3619395,3894631⟩,
  ⟨3619297,3894539⟩,
  ⟨3619198,3894447⟩,
  ⟨3619100,3894355⟩,
  ⟨3619001,3894263⟩,
  ⟨3618903,3894171⟩,
  ⟨3618804,3894079⟩,
  ⟨3618706,3893987⟩,
  ⟨3618608,3893895⟩,
  ⟨3618509,3893803⟩,
  ⟨3618411,3893711⟩,
  ⟨3618313,3893619⟩,
  ⟨3618214,3893527⟩,
  ⟨3618116,3893435⟩,
  ⟨3618018,3893343⟩,
  ⟨3617920,3893251⟩,
  ⟨3617821,3893159⟩,
  ⟨3617723,3893067⟩
]

theorem screenA102700Block05248_05280 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05248 screenA102700Boundary05280 screenA102700Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5248 screenA102700Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05280_05312 : List CellEndpoint := [
  ⟨3617625,3892975⟩,
  ⟨3617527,3892884⟩,
  ⟨3617429,3892792⟩,
  ⟨3617330,3892700⟩,
  ⟨3617232,3892608⟩,
  ⟨3617134,3892516⟩,
  ⟨3617036,3892425⟩,
  ⟨3616938,3892333⟩,
  ⟨3616840,3892241⟩,
  ⟨3616742,3892149⟩,
  ⟨3616644,3892058⟩,
  ⟨3616546,3891966⟩,
  ⟨3616448,3891874⟩,
  ⟨3616350,3891783⟩,
  ⟨3616252,3891691⟩,
  ⟨3616154,3891599⟩,
  ⟨3616056,3891508⟩,
  ⟨3615958,3891416⟩,
  ⟨3615860,3891324⟩,
  ⟨3615762,3891233⟩,
  ⟨3615664,3891141⟩,
  ⟨3615566,3891050⟩,
  ⟨3615468,3890958⟩,
  ⟨3615371,3890867⟩,
  ⟨3615273,3890775⟩,
  ⟨3615175,3890684⟩,
  ⟨3615077,3890592⟩,
  ⟨3614979,3890501⟩,
  ⟨3614882,3890409⟩,
  ⟨3614784,3890318⟩,
  ⟨3614686,3890227⟩,
  ⟨3614588,3890135⟩
]

theorem screenA102700Block05280_05312 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05280 screenA102700Boundary05312 screenA102700Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5280 screenA102700Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05312_05344 : List CellEndpoint := [
  ⟨3614491,3890044⟩,
  ⟨3614393,3889952⟩,
  ⟨3614295,3889861⟩,
  ⟨3614198,3889770⟩,
  ⟨3614100,3889679⟩,
  ⟨3614003,3889587⟩,
  ⟨3613905,3889496⟩,
  ⟨3613807,3889405⟩,
  ⟨3613710,3889313⟩,
  ⟨3613612,3889222⟩,
  ⟨3613515,3889131⟩,
  ⟨3613417,3889040⟩,
  ⟨3613320,3888949⟩,
  ⟨3613222,3888857⟩,
  ⟨3613125,3888766⟩,
  ⟨3613027,3888675⟩,
  ⟨3612930,3888584⟩,
  ⟨3612832,3888493⟩,
  ⟨3612735,3888402⟩,
  ⟨3612638,3888311⟩,
  ⟨3612540,3888220⟩,
  ⟨3612443,3888129⟩,
  ⟨3612346,3888037⟩,
  ⟨3612248,3887946⟩,
  ⟨3612151,3887855⟩,
  ⟨3612054,3887764⟩,
  ⟨3611956,3887673⟩,
  ⟨3611859,3887583⟩,
  ⟨3611762,3887492⟩,
  ⟨3611665,3887401⟩,
  ⟨3611567,3887310⟩,
  ⟨3611470,3887219⟩
]

theorem screenA102700Block05312_05344 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05312 screenA102700Boundary05344 screenA102700Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5312 screenA102700Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05344_05376 : List CellEndpoint := [
  ⟨3611373,3887128⟩,
  ⟨3611276,3887037⟩,
  ⟨3611179,3886946⟩,
  ⟨3611081,3886855⟩,
  ⟨3610984,3886765⟩,
  ⟨3610887,3886674⟩,
  ⟨3610790,3886583⟩,
  ⟨3610693,3886492⟩,
  ⟨3610596,3886401⟩,
  ⟨3610499,3886311⟩,
  ⟨3610402,3886220⟩,
  ⟨3610305,3886129⟩,
  ⟨3610208,3886038⟩,
  ⟨3610111,3885948⟩,
  ⟨3610014,3885857⟩,
  ⟨3609917,3885766⟩,
  ⟨3609820,3885676⟩,
  ⟨3609723,3885585⟩,
  ⟨3609626,3885495⟩,
  ⟨3609529,3885404⟩,
  ⟨3609432,3885313⟩,
  ⟨3609336,3885223⟩,
  ⟨3609239,3885132⟩,
  ⟨3609142,3885042⟩,
  ⟨3609045,3884951⟩,
  ⟨3608948,3884861⟩,
  ⟨3608851,3884770⟩,
  ⟨3608755,3884680⟩,
  ⟨3608658,3884589⟩,
  ⟨3608561,3884499⟩,
  ⟨3608465,3884408⟩,
  ⟨3608368,3884318⟩
]

theorem screenA102700Block05344_05376 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05344 screenA102700Boundary05376 screenA102700Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5344 screenA102700Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05376_05408 : List CellEndpoint := [
  ⟨3608271,3884228⟩,
  ⟨3608174,3884137⟩,
  ⟨3608078,3884047⟩,
  ⟨3607981,3883956⟩,
  ⟨3607885,3883866⟩,
  ⟨3607788,3883776⟩,
  ⟨3607691,3883685⟩,
  ⟨3607595,3883595⟩,
  ⟨3607498,3883505⟩,
  ⟨3607402,3883415⟩,
  ⟨3607305,3883324⟩,
  ⟨3607209,3883234⟩,
  ⟨3607112,3883144⟩,
  ⟨3607016,3883054⟩,
  ⟨3606919,3882963⟩,
  ⟨3606823,3882873⟩,
  ⟨3606726,3882783⟩,
  ⟨3606630,3882693⟩,
  ⟨3606533,3882603⟩,
  ⟨3606437,3882513⟩,
  ⟨3606341,3882423⟩,
  ⟨3606244,3882332⟩,
  ⟨3606148,3882242⟩,
  ⟨3606051,3882152⟩,
  ⟨3605955,3882062⟩,
  ⟨3605859,3881972⟩,
  ⟨3605763,3881882⟩,
  ⟨3605666,3881792⟩,
  ⟨3605570,3881702⟩,
  ⟨3605474,3881612⟩,
  ⟨3605378,3881522⟩,
  ⟨3605281,3881432⟩
]

theorem screenA102700Block05376_05408 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05376 screenA102700Boundary05408 screenA102700Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5376 screenA102700Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05408_05440 : List CellEndpoint := [
  ⟨3605185,3881342⟩,
  ⟨3605089,3881252⟩,
  ⟨3604993,3881163⟩,
  ⟨3604897,3881073⟩,
  ⟨3604801,3880983⟩,
  ⟨3604704,3880893⟩,
  ⟨3604608,3880803⟩,
  ⟨3604512,3880713⟩,
  ⟨3604416,3880623⟩,
  ⟨3604320,3880534⟩,
  ⟨3604224,3880444⟩,
  ⟨3604128,3880354⟩,
  ⟨3604032,3880264⟩,
  ⟨3603936,3880175⟩,
  ⟨3603840,3880085⟩,
  ⟨3603744,3879995⟩,
  ⟨3603648,3879905⟩,
  ⟨3603552,3879816⟩,
  ⟨3603456,3879726⟩,
  ⟨3603360,3879636⟩,
  ⟨3603264,3879547⟩,
  ⟨3603169,3879457⟩,
  ⟨3603073,3879368⟩,
  ⟨3602977,3879278⟩,
  ⟨3602881,3879188⟩,
  ⟨3602785,3879099⟩,
  ⟨3602689,3879009⟩,
  ⟨3602594,3878920⟩,
  ⟨3602498,3878830⟩,
  ⟨3602402,3878741⟩,
  ⟨3602306,3878651⟩,
  ⟨3602211,3878562⟩
]

theorem screenA102700Block05408_05440 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05408 screenA102700Boundary05440 screenA102700Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5408 screenA102700Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05440_05472 : List CellEndpoint := [
  ⟨3602115,3878472⟩,
  ⟨3602019,3878383⟩,
  ⟨3601924,3878293⟩,
  ⟨3601828,3878204⟩,
  ⟨3601732,3878115⟩,
  ⟨3601637,3878025⟩,
  ⟨3601541,3877936⟩,
  ⟨3601445,3877846⟩,
  ⟨3601350,3877757⟩,
  ⟨3601254,3877668⟩,
  ⟨3601159,3877579⟩,
  ⟨3601063,3877489⟩,
  ⟨3600968,3877400⟩,
  ⟨3600872,3877311⟩,
  ⟨3600777,3877221⟩,
  ⟨3600681,3877132⟩,
  ⟨3600586,3877043⟩,
  ⟨3600490,3876954⟩,
  ⟨3600395,3876864⟩,
  ⟨3600299,3876775⟩,
  ⟨3600204,3876686⟩,
  ⟨3600109,3876597⟩,
  ⟨3600013,3876508⟩,
  ⟨3599918,3876419⟩,
  ⟨3599822,3876330⟩,
  ⟨3599727,3876241⟩,
  ⟨3599632,3876151⟩,
  ⟨3599537,3876062⟩,
  ⟨3599441,3875973⟩,
  ⟨3599346,3875884⟩,
  ⟨3599251,3875795⟩,
  ⟨3599155,3875706⟩
]

theorem screenA102700Block05440_05472 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05440 screenA102700Boundary05472 screenA102700Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5440 screenA102700Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05472_05504 : List CellEndpoint := [
  ⟨3599060,3875617⟩,
  ⟨3598965,3875528⟩,
  ⟨3598870,3875439⟩,
  ⟨3598775,3875350⟩,
  ⟨3598679,3875261⟩,
  ⟨3598584,3875172⟩,
  ⟨3598489,3875084⟩,
  ⟨3598394,3874995⟩,
  ⟨3598299,3874906⟩,
  ⟨3598204,3874817⟩,
  ⟨3598109,3874728⟩,
  ⟨3598014,3874639⟩,
  ⟨3597919,3874550⟩,
  ⟨3597824,3874462⟩,
  ⟨3597729,3874373⟩,
  ⟨3597634,3874284⟩,
  ⟨3597539,3874195⟩,
  ⟨3597444,3874106⟩,
  ⟨3597349,3874018⟩,
  ⟨3597254,3873929⟩,
  ⟨3597159,3873840⟩,
  ⟨3597064,3873752⟩,
  ⟨3596969,3873663⟩,
  ⟨3596874,3873574⟩,
  ⟨3596779,3873486⟩,
  ⟨3596684,3873397⟩,
  ⟨3596590,3873308⟩,
  ⟨3596495,3873220⟩,
  ⟨3596400,3873131⟩,
  ⟨3596305,3873043⟩,
  ⟨3596210,3872954⟩,
  ⟨3596116,3872865⟩
]

theorem screenA102700Block05472_05504 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05472 screenA102700Boundary05504 screenA102700Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5472 screenA102700Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05504_05536 : List CellEndpoint := [
  ⟨3596021,3872777⟩,
  ⟨3595926,3872688⟩,
  ⟨3595831,3872600⟩,
  ⟨3595737,3872511⟩,
  ⟨3595642,3872423⟩,
  ⟨3595547,3872334⟩,
  ⟨3595453,3872246⟩,
  ⟨3595358,3872158⟩,
  ⟨3595263,3872069⟩,
  ⟨3595169,3871981⟩,
  ⟨3595074,3871892⟩,
  ⟨3594980,3871804⟩,
  ⟨3594885,3871716⟩,
  ⟨3594790,3871627⟩,
  ⟨3594696,3871539⟩,
  ⟨3594601,3871451⟩,
  ⟨3594507,3871362⟩,
  ⟨3594412,3871274⟩,
  ⟨3594318,3871186⟩,
  ⟨3594223,3871097⟩,
  ⟨3594129,3871009⟩,
  ⟨3594035,3870921⟩,
  ⟨3593940,3870833⟩,
  ⟨3593846,3870744⟩,
  ⟨3593751,3870656⟩,
  ⟨3593657,3870568⟩,
  ⟨3593563,3870480⟩,
  ⟨3593468,3870392⟩,
  ⟨3593374,3870304⟩,
  ⟨3593280,3870215⟩,
  ⟨3593185,3870127⟩,
  ⟨3593091,3870039⟩
]

theorem screenA102700Block05504_05536 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05504 screenA102700Boundary05536 screenA102700Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5504 screenA102700Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05536_05568 : List CellEndpoint := [
  ⟨3592997,3869951⟩,
  ⟨3592902,3869863⟩,
  ⟨3592808,3869775⟩,
  ⟨3592714,3869687⟩,
  ⟨3592620,3869599⟩,
  ⟨3592525,3869511⟩,
  ⟨3592431,3869423⟩,
  ⟨3592337,3869335⟩,
  ⟨3592243,3869247⟩,
  ⟨3592149,3869159⟩,
  ⟨3592055,3869071⟩,
  ⟨3591961,3868983⟩,
  ⟨3591866,3868895⟩,
  ⟨3591772,3868807⟩,
  ⟨3591678,3868719⟩,
  ⟨3591584,3868632⟩,
  ⟨3591490,3868544⟩,
  ⟨3591396,3868456⟩,
  ⟨3591302,3868368⟩,
  ⟨3591208,3868280⟩,
  ⟨3591114,3868192⟩,
  ⟨3591020,3868105⟩,
  ⟨3590926,3868017⟩,
  ⟨3590832,3867929⟩,
  ⟨3590738,3867841⟩,
  ⟨3590644,3867754⟩,
  ⟨3590551,3867666⟩,
  ⟨3590457,3867578⟩,
  ⟨3590363,3867491⟩,
  ⟨3590269,3867403⟩,
  ⟨3590175,3867315⟩,
  ⟨3590081,3867228⟩
]

theorem screenA102700Block05536_05568 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05536 screenA102700Boundary05568 screenA102700Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5536 screenA102700Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05568_05600 : List CellEndpoint := [
  ⟨3589987,3867140⟩,
  ⟨3589894,3867052⟩,
  ⟨3589800,3866965⟩,
  ⟨3589706,3866877⟩,
  ⟨3589612,3866790⟩,
  ⟨3589519,3866702⟩,
  ⟨3589425,3866614⟩,
  ⟨3589331,3866527⟩,
  ⟨3589237,3866439⟩,
  ⟨3589144,3866352⟩,
  ⟨3589050,3866264⟩,
  ⟨3588956,3866177⟩,
  ⟨3588863,3866089⟩,
  ⟨3588769,3866002⟩,
  ⟨3588675,3865915⟩,
  ⟨3588582,3865827⟩,
  ⟨3588488,3865740⟩,
  ⟨3588395,3865652⟩,
  ⟨3588301,3865565⟩,
  ⟨3588208,3865478⟩,
  ⟨3588114,3865390⟩,
  ⟨3588021,3865303⟩,
  ⟨3587927,3865215⟩,
  ⟨3587834,3865128⟩,
  ⟨3587740,3865041⟩,
  ⟨3587647,3864954⟩,
  ⟨3587553,3864866⟩,
  ⟨3587460,3864779⟩,
  ⟨3587366,3864692⟩,
  ⟨3587273,3864605⟩,
  ⟨3587180,3864517⟩,
  ⟨3587086,3864430⟩
]

theorem screenA102700Block05568_05600 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05568 screenA102700Boundary05600 screenA102700Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5568 screenA102700Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05600_05632 : List CellEndpoint := [
  ⟨3586993,3864343⟩,
  ⟨3586900,3864256⟩,
  ⟨3586806,3864169⟩,
  ⟨3586713,3864081⟩,
  ⟨3586620,3863994⟩,
  ⟨3586526,3863907⟩,
  ⟨3586433,3863820⟩,
  ⟨3586340,3863733⟩,
  ⟨3586247,3863646⟩,
  ⟨3586153,3863559⟩,
  ⟨3586060,3863472⟩,
  ⟨3585967,3863385⟩,
  ⟨3585874,3863298⟩,
  ⟨3585781,3863211⟩,
  ⟨3585688,3863124⟩,
  ⟨3585594,3863037⟩,
  ⟨3585501,3862950⟩,
  ⟨3585408,3862863⟩,
  ⟨3585315,3862776⟩,
  ⟨3585222,3862689⟩,
  ⟨3585129,3862602⟩,
  ⟨3585036,3862515⟩,
  ⟨3584943,3862428⟩,
  ⟨3584850,3862341⟩,
  ⟨3584757,3862255⟩,
  ⟨3584664,3862168⟩,
  ⟨3584571,3862081⟩,
  ⟨3584478,3861994⟩,
  ⟨3584385,3861907⟩,
  ⟨3584292,3861820⟩,
  ⟨3584199,3861734⟩,
  ⟨3584106,3861647⟩
]

theorem screenA102700Block05600_05632 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05600 screenA102700Boundary05632 screenA102700Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 5600 screenA102700Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows05120_05184 : List CellEndpoint := screenA102700Rows05120_05152++screenA102700Rows05152_05184
theorem screenA102700Block05120_05184 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05120 screenA102700Boundary05184 screenA102700Rows05120_05184 :=
  screenA102700Block05120_05152.append screenA102700Block05152_05184

def screenA102700Rows05184_05248 : List CellEndpoint := screenA102700Rows05184_05216++screenA102700Rows05216_05248
theorem screenA102700Block05184_05248 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05184 screenA102700Boundary05248 screenA102700Rows05184_05248 :=
  screenA102700Block05184_05216.append screenA102700Block05216_05248

def screenA102700Rows05120_05248 : List CellEndpoint := screenA102700Rows05120_05184++screenA102700Rows05184_05248
theorem screenA102700Block05120_05248 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05120 screenA102700Boundary05248 screenA102700Rows05120_05248 :=
  screenA102700Block05120_05184.append screenA102700Block05184_05248

def screenA102700Rows05248_05312 : List CellEndpoint := screenA102700Rows05248_05280++screenA102700Rows05280_05312
theorem screenA102700Block05248_05312 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05248 screenA102700Boundary05312 screenA102700Rows05248_05312 :=
  screenA102700Block05248_05280.append screenA102700Block05280_05312

def screenA102700Rows05312_05376 : List CellEndpoint := screenA102700Rows05312_05344++screenA102700Rows05344_05376
theorem screenA102700Block05312_05376 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05312 screenA102700Boundary05376 screenA102700Rows05312_05376 :=
  screenA102700Block05312_05344.append screenA102700Block05344_05376

def screenA102700Rows05248_05376 : List CellEndpoint := screenA102700Rows05248_05312++screenA102700Rows05312_05376
theorem screenA102700Block05248_05376 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05248 screenA102700Boundary05376 screenA102700Rows05248_05376 :=
  screenA102700Block05248_05312.append screenA102700Block05312_05376

def screenA102700Rows05120_05376 : List CellEndpoint := screenA102700Rows05120_05248++screenA102700Rows05248_05376
theorem screenA102700Block05120_05376 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05120 screenA102700Boundary05376 screenA102700Rows05120_05376 :=
  screenA102700Block05120_05248.append screenA102700Block05248_05376

def screenA102700Rows05376_05440 : List CellEndpoint := screenA102700Rows05376_05408++screenA102700Rows05408_05440
theorem screenA102700Block05376_05440 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05376 screenA102700Boundary05440 screenA102700Rows05376_05440 :=
  screenA102700Block05376_05408.append screenA102700Block05408_05440

def screenA102700Rows05440_05504 : List CellEndpoint := screenA102700Rows05440_05472++screenA102700Rows05472_05504
theorem screenA102700Block05440_05504 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05440 screenA102700Boundary05504 screenA102700Rows05440_05504 :=
  screenA102700Block05440_05472.append screenA102700Block05472_05504

def screenA102700Rows05376_05504 : List CellEndpoint := screenA102700Rows05376_05440++screenA102700Rows05440_05504
theorem screenA102700Block05376_05504 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05376 screenA102700Boundary05504 screenA102700Rows05376_05504 :=
  screenA102700Block05376_05440.append screenA102700Block05440_05504

def screenA102700Rows05504_05568 : List CellEndpoint := screenA102700Rows05504_05536++screenA102700Rows05536_05568
theorem screenA102700Block05504_05568 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05504 screenA102700Boundary05568 screenA102700Rows05504_05568 :=
  screenA102700Block05504_05536.append screenA102700Block05536_05568

def screenA102700Rows05568_05632 : List CellEndpoint := screenA102700Rows05568_05600++screenA102700Rows05600_05632
theorem screenA102700Block05568_05632 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05568 screenA102700Boundary05632 screenA102700Rows05568_05632 :=
  screenA102700Block05568_05600.append screenA102700Block05600_05632

def screenA102700Rows05504_05632 : List CellEndpoint := screenA102700Rows05504_05568++screenA102700Rows05568_05632
theorem screenA102700Block05504_05632 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05504 screenA102700Boundary05632 screenA102700Rows05504_05632 :=
  screenA102700Block05504_05568.append screenA102700Block05568_05632

def screenA102700Rows05376_05632 : List CellEndpoint := screenA102700Rows05376_05504++screenA102700Rows05504_05632
theorem screenA102700Block05376_05632 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05376 screenA102700Boundary05632 screenA102700Rows05376_05632 :=
  screenA102700Block05376_05504.append screenA102700Block05504_05632

def screenA102700Rows05120_05632 : List CellEndpoint := screenA102700Rows05120_05376++screenA102700Rows05376_05632
theorem screenA102700Block05120_05632 : GridCertificateBlock screenA102700Parameters screenA102700Boundary05120 screenA102700Boundary05632 screenA102700Rows05120_05632 :=
  screenA102700Block05120_05376.append screenA102700Block05376_05632

end V8.RealModel.ScreenGrid
