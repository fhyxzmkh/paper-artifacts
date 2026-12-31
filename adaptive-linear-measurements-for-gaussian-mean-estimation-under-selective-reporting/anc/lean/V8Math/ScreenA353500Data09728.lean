import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows09728_09760 : List CellEndpoint := [
  ⟨3637835,3912789⟩,
  ⟨3637781,3912739⟩,
  ⟨3637728,3912690⟩,
  ⟨3637674,3912640⟩,
  ⟨3637620,3912591⟩,
  ⟨3637567,3912541⟩,
  ⟨3637513,3912491⟩,
  ⟨3637460,3912442⟩,
  ⟨3637406,3912392⟩,
  ⟨3637353,3912343⟩,
  ⟨3637299,3912293⟩,
  ⟨3637246,3912243⟩,
  ⟨3637192,3912194⟩,
  ⟨3637139,3912144⟩,
  ⟨3637085,3912095⟩,
  ⟨3637032,3912045⟩,
  ⟨3636978,3911996⟩,
  ⟨3636925,3911946⟩,
  ⟨3636871,3911896⟩,
  ⟨3636818,3911847⟩,
  ⟨3636764,3911797⟩,
  ⟨3636711,3911748⟩,
  ⟨3636657,3911698⟩,
  ⟨3636604,3911649⟩,
  ⟨3636550,3911599⟩,
  ⟨3636497,3911550⟩,
  ⟨3636443,3911500⟩,
  ⟨3636390,3911451⟩,
  ⟨3636336,3911401⟩,
  ⟨3636283,3911352⟩,
  ⟨3636230,3911302⟩,
  ⟨3636176,3911253⟩
]

theorem screenA353500Block09728_09760 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09728 screenA353500Boundary09760 screenA353500Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9728 screenA353500Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09760_09792 : List CellEndpoint := [
  ⟨3636123,3911203⟩,
  ⟨3636069,3911154⟩,
  ⟨3636016,3911104⟩,
  ⟨3635962,3911055⟩,
  ⟨3635909,3911005⟩,
  ⟨3635856,3910956⟩,
  ⟨3635802,3910906⟩,
  ⟨3635749,3910857⟩,
  ⟨3635695,3910807⟩,
  ⟨3635642,3910758⟩,
  ⟨3635589,3910709⟩,
  ⟨3635535,3910659⟩,
  ⟨3635482,3910610⟩,
  ⟨3635428,3910560⟩,
  ⟨3635375,3910511⟩,
  ⟨3635322,3910461⟩,
  ⟨3635268,3910412⟩,
  ⟨3635215,3910363⟩,
  ⟨3635162,3910313⟩,
  ⟨3635108,3910264⟩,
  ⟨3635055,3910214⟩,
  ⟨3635002,3910165⟩,
  ⟨3634948,3910116⟩,
  ⟨3634895,3910066⟩,
  ⟨3634842,3910017⟩,
  ⟨3634788,3909967⟩,
  ⟨3634735,3909918⟩,
  ⟨3634682,3909869⟩,
  ⟨3634628,3909819⟩,
  ⟨3634575,3909770⟩,
  ⟨3634522,3909721⟩,
  ⟨3634469,3909671⟩
]

theorem screenA353500Block09760_09792 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09760 screenA353500Boundary09792 screenA353500Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9760 screenA353500Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09792_09824 : List CellEndpoint := [
  ⟨3634415,3909622⟩,
  ⟨3634362,3909573⟩,
  ⟨3634309,3909523⟩,
  ⟨3634255,3909474⟩,
  ⟨3634202,3909425⟩,
  ⟨3634149,3909375⟩,
  ⟨3634096,3909326⟩,
  ⟨3634042,3909277⟩,
  ⟨3633989,3909227⟩,
  ⟨3633936,3909178⟩,
  ⟨3633883,3909129⟩,
  ⟨3633829,3909079⟩,
  ⟨3633776,3909030⟩,
  ⟨3633723,3908981⟩,
  ⟨3633670,3908932⟩,
  ⟨3633617,3908882⟩,
  ⟨3633563,3908833⟩,
  ⟨3633510,3908784⟩,
  ⟨3633457,3908735⟩,
  ⟨3633404,3908685⟩,
  ⟨3633351,3908636⟩,
  ⟨3633297,3908587⟩,
  ⟨3633244,3908538⟩,
  ⟨3633191,3908488⟩,
  ⟨3633138,3908439⟩,
  ⟨3633085,3908390⟩,
  ⟨3633031,3908341⟩,
  ⟨3632978,3908291⟩,
  ⟨3632925,3908242⟩,
  ⟨3632872,3908193⟩,
  ⟨3632819,3908144⟩,
  ⟨3632766,3908095⟩
]

theorem screenA353500Block09792_09824 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09792 screenA353500Boundary09824 screenA353500Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9792 screenA353500Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09824_09856 : List CellEndpoint := [
  ⟨3632713,3908045⟩,
  ⟨3632659,3907996⟩,
  ⟨3632606,3907947⟩,
  ⟨3632553,3907898⟩,
  ⟨3632500,3907849⟩,
  ⟨3632447,3907799⟩,
  ⟨3632394,3907750⟩,
  ⟨3632341,3907701⟩,
  ⟨3632288,3907652⟩,
  ⟨3632234,3907603⟩,
  ⟨3632181,3907554⟩,
  ⟨3632128,3907504⟩,
  ⟨3632075,3907455⟩,
  ⟨3632022,3907406⟩,
  ⟨3631969,3907357⟩,
  ⟨3631916,3907308⟩,
  ⟨3631863,3907259⟩,
  ⟨3631810,3907210⟩,
  ⟨3631757,3907160⟩,
  ⟨3631704,3907111⟩,
  ⟨3631651,3907062⟩,
  ⟨3631597,3907013⟩,
  ⟨3631544,3906964⟩,
  ⟨3631491,3906915⟩,
  ⟨3631438,3906866⟩,
  ⟨3631385,3906817⟩,
  ⟨3631332,3906768⟩,
  ⟨3631279,3906719⟩,
  ⟨3631226,3906670⟩,
  ⟨3631173,3906620⟩,
  ⟨3631120,3906571⟩,
  ⟨3631067,3906522⟩
]

theorem screenA353500Block09824_09856 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09824 screenA353500Boundary09856 screenA353500Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9824 screenA353500Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09856_09888 : List CellEndpoint := [
  ⟨3631014,3906473⟩,
  ⟨3630961,3906424⟩,
  ⟨3630908,3906375⟩,
  ⟨3630855,3906326⟩,
  ⟨3630802,3906277⟩,
  ⟨3630749,3906228⟩,
  ⟨3630696,3906179⟩,
  ⟨3630643,3906130⟩,
  ⟨3630590,3906081⟩,
  ⟨3630537,3906032⟩,
  ⟨3630484,3905983⟩,
  ⟨3630431,3905934⟩,
  ⟨3630378,3905885⟩,
  ⟨3630326,3905836⟩,
  ⟨3630273,3905787⟩,
  ⟨3630220,3905738⟩,
  ⟨3630167,3905689⟩,
  ⟨3630114,3905640⟩,
  ⟨3630061,3905591⟩,
  ⟨3630008,3905542⟩,
  ⟨3629955,3905493⟩,
  ⟨3629902,3905444⟩,
  ⟨3629849,3905395⟩,
  ⟨3629796,3905346⟩,
  ⟨3629743,3905297⟩,
  ⟨3629691,3905248⟩,
  ⟨3629638,3905199⟩,
  ⟨3629585,3905150⟩,
  ⟨3629532,3905101⟩,
  ⟨3629479,3905052⟩,
  ⟨3629426,3905004⟩,
  ⟨3629373,3904955⟩
]

theorem screenA353500Block09856_09888 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09856 screenA353500Boundary09888 screenA353500Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9856 screenA353500Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09888_09920 : List CellEndpoint := [
  ⟨3629320,3904906⟩,
  ⟨3629268,3904857⟩,
  ⟨3629215,3904808⟩,
  ⟨3629162,3904759⟩,
  ⟨3629109,3904710⟩,
  ⟨3629056,3904661⟩,
  ⟨3629003,3904612⟩,
  ⟨3628950,3904563⟩,
  ⟨3628898,3904515⟩,
  ⟨3628845,3904466⟩,
  ⟨3628792,3904417⟩,
  ⟨3628739,3904368⟩,
  ⟨3628686,3904319⟩,
  ⟨3628634,3904270⟩,
  ⟨3628581,3904221⟩,
  ⟨3628528,3904172⟩,
  ⟨3628475,3904124⟩,
  ⟨3628422,3904075⟩,
  ⟨3628370,3904026⟩,
  ⟨3628317,3903977⟩,
  ⟨3628264,3903928⟩,
  ⟨3628211,3903879⟩,
  ⟨3628159,3903831⟩,
  ⟨3628106,3903782⟩,
  ⟨3628053,3903733⟩,
  ⟨3628000,3903684⟩,
  ⟨3627948,3903635⟩,
  ⟨3627895,3903587⟩,
  ⟨3627842,3903538⟩,
  ⟨3627789,3903489⟩,
  ⟨3627737,3903440⟩,
  ⟨3627684,3903391⟩
]

theorem screenA353500Block09888_09920 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09888 screenA353500Boundary09920 screenA353500Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9888 screenA353500Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09920_09952 : List CellEndpoint := [
  ⟨3627631,3903343⟩,
  ⟨3627578,3903294⟩,
  ⟨3627526,3903245⟩,
  ⟨3627473,3903196⟩,
  ⟨3627420,3903148⟩,
  ⟨3627368,3903099⟩,
  ⟨3627315,3903050⟩,
  ⟨3627262,3903001⟩,
  ⟨3627210,3902953⟩,
  ⟨3627157,3902904⟩,
  ⟨3627104,3902855⟩,
  ⟨3627051,3902806⟩,
  ⟨3626999,3902758⟩,
  ⟨3626946,3902709⟩,
  ⟨3626893,3902660⟩,
  ⟨3626841,3902612⟩,
  ⟨3626788,3902563⟩,
  ⟨3626736,3902514⟩,
  ⟨3626683,3902465⟩,
  ⟨3626630,3902417⟩,
  ⟨3626578,3902368⟩,
  ⟨3626525,3902319⟩,
  ⟨3626472,3902271⟩,
  ⟨3626420,3902222⟩,
  ⟨3626367,3902173⟩,
  ⟨3626315,3902125⟩,
  ⟨3626262,3902076⟩,
  ⟨3626209,3902027⟩,
  ⟨3626157,3901979⟩,
  ⟨3626104,3901930⟩,
  ⟨3626052,3901881⟩,
  ⟨3625999,3901833⟩
]

theorem screenA353500Block09920_09952 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09920 screenA353500Boundary09952 screenA353500Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9920 screenA353500Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09952_09984 : List CellEndpoint := [
  ⟨3625946,3901784⟩,
  ⟨3625894,3901735⟩,
  ⟨3625841,3901687⟩,
  ⟨3625789,3901638⟩,
  ⟨3625736,3901590⟩,
  ⟨3625684,3901541⟩,
  ⟨3625631,3901492⟩,
  ⟨3625578,3901444⟩,
  ⟨3625526,3901395⟩,
  ⟨3625473,3901347⟩,
  ⟨3625421,3901298⟩,
  ⟨3625368,3901249⟩,
  ⟨3625316,3901201⟩,
  ⟨3625263,3901152⟩,
  ⟨3625211,3901104⟩,
  ⟨3625158,3901055⟩,
  ⟨3625106,3901007⟩,
  ⟨3625053,3900958⟩,
  ⟨3625001,3900909⟩,
  ⟨3624948,3900861⟩,
  ⟨3624896,3900812⟩,
  ⟨3624843,3900764⟩,
  ⟨3624791,3900715⟩,
  ⟨3624738,3900667⟩,
  ⟨3624686,3900618⟩,
  ⟨3624633,3900570⟩,
  ⟨3624581,3900521⟩,
  ⟨3624528,3900473⟩,
  ⟨3624476,3900424⟩,
  ⟨3624423,3900376⟩,
  ⟨3624371,3900327⟩,
  ⟨3624319,3900279⟩
]

theorem screenA353500Block09952_09984 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09952 screenA353500Boundary09984 screenA353500Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9952 screenA353500Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09984_10016 : List CellEndpoint := [
  ⟨3624266,3900230⟩,
  ⟨3624214,3900182⟩,
  ⟨3624161,3900133⟩,
  ⟨3624109,3900085⟩,
  ⟨3624056,3900036⟩,
  ⟨3624004,3899988⟩,
  ⟨3623952,3899939⟩,
  ⟨3623899,3899891⟩,
  ⟨3623847,3899842⟩,
  ⟨3623794,3899794⟩,
  ⟨3623742,3899745⟩,
  ⟨3623689,3899697⟩,
  ⟨3623637,3899648⟩,
  ⟨3623585,3899600⟩,
  ⟨3623532,3899551⟩,
  ⟨3623480,3899503⟩,
  ⟨3623428,3899455⟩,
  ⟨3623375,3899406⟩,
  ⟨3623323,3899358⟩,
  ⟨3623270,3899309⟩,
  ⟨3623218,3899261⟩,
  ⟨3623166,3899213⟩,
  ⟨3623113,3899164⟩,
  ⟨3623061,3899116⟩,
  ⟨3623009,3899067⟩,
  ⟨3622956,3899019⟩,
  ⟨3622904,3898971⟩,
  ⟨3622852,3898922⟩,
  ⟨3622799,3898874⟩,
  ⟨3622747,3898825⟩,
  ⟨3622695,3898777⟩,
  ⟨3622642,3898729⟩
]

theorem screenA353500Block09984_10016 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09984 screenA353500Boundary10016 screenA353500Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9984 screenA353500Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10016_10048 : List CellEndpoint := [
  ⟨3622590,3898680⟩,
  ⟨3622538,3898632⟩,
  ⟨3622485,3898584⟩,
  ⟨3622433,3898535⟩,
  ⟨3622381,3898487⟩,
  ⟨3622329,3898439⟩,
  ⟨3622276,3898390⟩,
  ⟨3622224,3898342⟩,
  ⟨3622172,3898294⟩,
  ⟨3622119,3898245⟩,
  ⟨3622067,3898197⟩,
  ⟨3622015,3898149⟩,
  ⟨3621963,3898100⟩,
  ⟨3621910,3898052⟩,
  ⟨3621858,3898004⟩,
  ⟨3621806,3897955⟩,
  ⟨3621754,3897907⟩,
  ⟨3621701,3897859⟩,
  ⟨3621649,3897811⟩,
  ⟨3621597,3897762⟩,
  ⟨3621545,3897714⟩,
  ⟨3621493,3897666⟩,
  ⟨3621440,3897617⟩,
  ⟨3621388,3897569⟩,
  ⟨3621336,3897521⟩,
  ⟨3621284,3897473⟩,
  ⟨3621231,3897424⟩,
  ⟨3621179,3897376⟩,
  ⟨3621127,3897328⟩,
  ⟨3621075,3897280⟩,
  ⟨3621023,3897231⟩,
  ⟨3620971,3897183⟩
]

theorem screenA353500Block10016_10048 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10016 screenA353500Boundary10048 screenA353500Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10016 screenA353500Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10048_10080 : List CellEndpoint := [
  ⟨3620918,3897135⟩,
  ⟨3620866,3897087⟩,
  ⟨3620814,3897039⟩,
  ⟨3620762,3896990⟩,
  ⟨3620710,3896942⟩,
  ⟨3620658,3896894⟩,
  ⟨3620605,3896846⟩,
  ⟨3620553,3896798⟩,
  ⟨3620501,3896749⟩,
  ⟨3620449,3896701⟩,
  ⟨3620397,3896653⟩,
  ⟨3620345,3896605⟩,
  ⟨3620293,3896557⟩,
  ⟨3620241,3896508⟩,
  ⟨3620188,3896460⟩,
  ⟨3620136,3896412⟩,
  ⟨3620084,3896364⟩,
  ⟨3620032,3896316⟩,
  ⟨3619980,3896268⟩,
  ⟨3619928,3896220⟩,
  ⟨3619876,3896171⟩,
  ⟨3619824,3896123⟩,
  ⟨3619772,3896075⟩,
  ⟨3619720,3896027⟩,
  ⟨3619668,3895979⟩,
  ⟨3619615,3895931⟩,
  ⟨3619563,3895883⟩,
  ⟨3619511,3895835⟩,
  ⟨3619459,3895786⟩,
  ⟨3619407,3895738⟩,
  ⟨3619355,3895690⟩,
  ⟨3619303,3895642⟩
]

theorem screenA353500Block10048_10080 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10048 screenA353500Boundary10080 screenA353500Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10048 screenA353500Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10080_10112 : List CellEndpoint := [
  ⟨3619251,3895594⟩,
  ⟨3619199,3895546⟩,
  ⟨3619147,3895498⟩,
  ⟨3619095,3895450⟩,
  ⟨3619043,3895402⟩,
  ⟨3618991,3895354⟩,
  ⟨3618939,3895306⟩,
  ⟨3618887,3895258⟩,
  ⟨3618835,3895210⟩,
  ⟨3618783,3895161⟩,
  ⟨3618731,3895113⟩,
  ⟨3618679,3895065⟩,
  ⟨3618627,3895017⟩,
  ⟨3618575,3894969⟩,
  ⟨3618523,3894921⟩,
  ⟨3618471,3894873⟩,
  ⟨3618419,3894825⟩,
  ⟨3618367,3894777⟩,
  ⟨3618315,3894729⟩,
  ⟨3618263,3894681⟩,
  ⟨3618211,3894633⟩,
  ⟨3618160,3894585⟩,
  ⟨3618108,3894537⟩,
  ⟨3618056,3894489⟩,
  ⟨3618004,3894441⟩,
  ⟨3617952,3894393⟩,
  ⟨3617900,3894345⟩,
  ⟨3617848,3894297⟩,
  ⟨3617796,3894249⟩,
  ⟨3617744,3894201⟩,
  ⟨3617692,3894153⟩,
  ⟨3617640,3894105⟩
]

theorem screenA353500Block10080_10112 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10080 screenA353500Boundary10112 screenA353500Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10080 screenA353500Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10112_10144 : List CellEndpoint := [
  ⟨3617588,3894057⟩,
  ⟨3617537,3894010⟩,
  ⟨3617485,3893962⟩,
  ⟨3617433,3893914⟩,
  ⟨3617381,3893866⟩,
  ⟨3617329,3893818⟩,
  ⟨3617277,3893770⟩,
  ⟨3617225,3893722⟩,
  ⟨3617173,3893674⟩,
  ⟨3617122,3893626⟩,
  ⟨3617070,3893578⟩,
  ⟨3617018,3893530⟩,
  ⟨3616966,3893482⟩,
  ⟨3616914,3893434⟩,
  ⟨3616862,3893387⟩,
  ⟨3616810,3893339⟩,
  ⟨3616759,3893291⟩,
  ⟨3616707,3893243⟩,
  ⟨3616655,3893195⟩,
  ⟨3616603,3893147⟩,
  ⟨3616551,3893099⟩,
  ⟨3616499,3893051⟩,
  ⟨3616448,3893004⟩,
  ⟨3616396,3892956⟩,
  ⟨3616344,3892908⟩,
  ⟨3616292,3892860⟩,
  ⟨3616240,3892812⟩,
  ⟨3616189,3892764⟩,
  ⟨3616137,3892716⟩,
  ⟨3616085,3892669⟩,
  ⟨3616033,3892621⟩,
  ⟨3615981,3892573⟩
]

theorem screenA353500Block10112_10144 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10112 screenA353500Boundary10144 screenA353500Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10112 screenA353500Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10144_10176 : List CellEndpoint := [
  ⟨3615930,3892525⟩,
  ⟨3615878,3892477⟩,
  ⟨3615826,3892430⟩,
  ⟨3615774,3892382⟩,
  ⟨3615723,3892334⟩,
  ⟨3615671,3892286⟩,
  ⟨3615619,3892238⟩,
  ⟨3615567,3892191⟩,
  ⟨3615516,3892143⟩,
  ⟨3615464,3892095⟩,
  ⟨3615412,3892047⟩,
  ⟨3615360,3891999⟩,
  ⟨3615309,3891952⟩,
  ⟨3615257,3891904⟩,
  ⟨3615205,3891856⟩,
  ⟨3615154,3891808⟩,
  ⟨3615102,3891761⟩,
  ⟨3615050,3891713⟩,
  ⟨3614999,3891665⟩,
  ⟨3614947,3891617⟩,
  ⟨3614895,3891570⟩,
  ⟨3614843,3891522⟩,
  ⟨3614792,3891474⟩,
  ⟨3614740,3891427⟩,
  ⟨3614688,3891379⟩,
  ⟨3614637,3891331⟩,
  ⟨3614585,3891283⟩,
  ⟨3614533,3891236⟩,
  ⟨3614482,3891188⟩,
  ⟨3614430,3891140⟩,
  ⟨3614379,3891093⟩,
  ⟨3614327,3891045⟩
]

theorem screenA353500Block10144_10176 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10144 screenA353500Boundary10176 screenA353500Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10144 screenA353500Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10176_10208 : List CellEndpoint := [
  ⟨3614275,3890997⟩,
  ⟨3614224,3890950⟩,
  ⟨3614172,3890902⟩,
  ⟨3614120,3890854⟩,
  ⟨3614069,3890806⟩,
  ⟨3614017,3890759⟩,
  ⟨3613966,3890711⟩,
  ⟨3613914,3890664⟩,
  ⟨3613862,3890616⟩,
  ⟨3613811,3890568⟩,
  ⟨3613759,3890521⟩,
  ⟨3613708,3890473⟩,
  ⟨3613656,3890425⟩,
  ⟨3613604,3890378⟩,
  ⟨3613553,3890330⟩,
  ⟨3613501,3890282⟩,
  ⟨3613450,3890235⟩,
  ⟨3613398,3890187⟩,
  ⟨3613347,3890140⟩,
  ⟨3613295,3890092⟩,
  ⟨3613243,3890044⟩,
  ⟨3613192,3889997⟩,
  ⟨3613140,3889949⟩,
  ⟨3613089,3889902⟩,
  ⟨3613037,3889854⟩,
  ⟨3612986,3889806⟩,
  ⟨3612934,3889759⟩,
  ⟨3612883,3889711⟩,
  ⟨3612831,3889664⟩,
  ⟨3612780,3889616⟩,
  ⟨3612728,3889569⟩,
  ⟨3612677,3889521⟩
]

theorem screenA353500Block10176_10208 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10176 screenA353500Boundary10208 screenA353500Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10176 screenA353500Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows10208_10240 : List CellEndpoint := [
  ⟨3612625,3889473⟩,
  ⟨3612574,3889426⟩,
  ⟨3612522,3889378⟩,
  ⟨3612471,3889331⟩,
  ⟨3612419,3889283⟩,
  ⟨3612368,3889236⟩,
  ⟨3612316,3889188⟩,
  ⟨3612265,3889141⟩,
  ⟨3612213,3889093⟩,
  ⟨3612162,3889046⟩,
  ⟨3612110,3888998⟩,
  ⟨3612059,3888951⟩,
  ⟨3612008,3888903⟩,
  ⟨3611956,3888856⟩,
  ⟨3611905,3888808⟩,
  ⟨3611853,3888761⟩,
  ⟨3611802,3888713⟩,
  ⟨3611750,3888666⟩,
  ⟨3611699,3888618⟩,
  ⟨3611648,3888571⟩,
  ⟨3611596,3888523⟩,
  ⟨3611545,3888476⟩,
  ⟨3611493,3888428⟩,
  ⟨3611442,3888381⟩,
  ⟨3611391,3888333⟩,
  ⟨3611339,3888286⟩,
  ⟨3611288,3888239⟩,
  ⟨3611236,3888191⟩,
  ⟨3611185,3888144⟩,
  ⟨3611134,3888096⟩,
  ⟨3611082,3888049⟩,
  ⟨3611031,3888001⟩
]

theorem screenA353500Block10208_10240 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10208 screenA353500Boundary10240 screenA353500Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 10208 screenA353500Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09728_09792 : List CellEndpoint := screenA353500Rows09728_09760++screenA353500Rows09760_09792
theorem screenA353500Block09728_09792 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09728 screenA353500Boundary09792 screenA353500Rows09728_09792 :=
  screenA353500Block09728_09760.append screenA353500Block09760_09792

def screenA353500Rows09792_09856 : List CellEndpoint := screenA353500Rows09792_09824++screenA353500Rows09824_09856
theorem screenA353500Block09792_09856 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09792 screenA353500Boundary09856 screenA353500Rows09792_09856 :=
  screenA353500Block09792_09824.append screenA353500Block09824_09856

def screenA353500Rows09728_09856 : List CellEndpoint := screenA353500Rows09728_09792++screenA353500Rows09792_09856
theorem screenA353500Block09728_09856 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09728 screenA353500Boundary09856 screenA353500Rows09728_09856 :=
  screenA353500Block09728_09792.append screenA353500Block09792_09856

def screenA353500Rows09856_09920 : List CellEndpoint := screenA353500Rows09856_09888++screenA353500Rows09888_09920
theorem screenA353500Block09856_09920 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09856 screenA353500Boundary09920 screenA353500Rows09856_09920 :=
  screenA353500Block09856_09888.append screenA353500Block09888_09920

def screenA353500Rows09920_09984 : List CellEndpoint := screenA353500Rows09920_09952++screenA353500Rows09952_09984
theorem screenA353500Block09920_09984 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09920 screenA353500Boundary09984 screenA353500Rows09920_09984 :=
  screenA353500Block09920_09952.append screenA353500Block09952_09984

def screenA353500Rows09856_09984 : List CellEndpoint := screenA353500Rows09856_09920++screenA353500Rows09920_09984
theorem screenA353500Block09856_09984 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09856 screenA353500Boundary09984 screenA353500Rows09856_09984 :=
  screenA353500Block09856_09920.append screenA353500Block09920_09984

def screenA353500Rows09728_09984 : List CellEndpoint := screenA353500Rows09728_09856++screenA353500Rows09856_09984
theorem screenA353500Block09728_09984 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09728 screenA353500Boundary09984 screenA353500Rows09728_09984 :=
  screenA353500Block09728_09856.append screenA353500Block09856_09984

def screenA353500Rows09984_10048 : List CellEndpoint := screenA353500Rows09984_10016++screenA353500Rows10016_10048
theorem screenA353500Block09984_10048 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09984 screenA353500Boundary10048 screenA353500Rows09984_10048 :=
  screenA353500Block09984_10016.append screenA353500Block10016_10048

def screenA353500Rows10048_10112 : List CellEndpoint := screenA353500Rows10048_10080++screenA353500Rows10080_10112
theorem screenA353500Block10048_10112 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10048 screenA353500Boundary10112 screenA353500Rows10048_10112 :=
  screenA353500Block10048_10080.append screenA353500Block10080_10112

def screenA353500Rows09984_10112 : List CellEndpoint := screenA353500Rows09984_10048++screenA353500Rows10048_10112
theorem screenA353500Block09984_10112 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09984 screenA353500Boundary10112 screenA353500Rows09984_10112 :=
  screenA353500Block09984_10048.append screenA353500Block10048_10112

def screenA353500Rows10112_10176 : List CellEndpoint := screenA353500Rows10112_10144++screenA353500Rows10144_10176
theorem screenA353500Block10112_10176 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10112 screenA353500Boundary10176 screenA353500Rows10112_10176 :=
  screenA353500Block10112_10144.append screenA353500Block10144_10176

def screenA353500Rows10176_10240 : List CellEndpoint := screenA353500Rows10176_10208++screenA353500Rows10208_10240
theorem screenA353500Block10176_10240 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10176 screenA353500Boundary10240 screenA353500Rows10176_10240 :=
  screenA353500Block10176_10208.append screenA353500Block10208_10240

def screenA353500Rows10112_10240 : List CellEndpoint := screenA353500Rows10112_10176++screenA353500Rows10176_10240
theorem screenA353500Block10112_10240 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10112 screenA353500Boundary10240 screenA353500Rows10112_10240 :=
  screenA353500Block10112_10176.append screenA353500Block10176_10240

def screenA353500Rows09984_10240 : List CellEndpoint := screenA353500Rows09984_10112++screenA353500Rows10112_10240
theorem screenA353500Block09984_10240 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09984 screenA353500Boundary10240 screenA353500Rows09984_10240 :=
  screenA353500Block09984_10112.append screenA353500Block10112_10240

def screenA353500Rows09728_10240 : List CellEndpoint := screenA353500Rows09728_09984++screenA353500Rows09984_10240
theorem screenA353500Block09728_10240 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09728 screenA353500Boundary10240 screenA353500Rows09728_10240 :=
  screenA353500Block09728_09984.append screenA353500Block09984_10240

end V8.RealModel.ScreenGrid
