import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows07168_07200 : List CellEndpoint := [
  ⟨3546947,3827169⟩,
  ⟨3546873,3827100⟩,
  ⟨3546799,3827032⟩,
  ⟨3546725,3826963⟩,
  ⟨3546651,3826894⟩,
  ⟨3546577,3826826⟩,
  ⟨3546503,3826757⟩,
  ⟨3546430,3826688⟩,
  ⟨3546356,3826620⟩,
  ⟨3546282,3826551⟩,
  ⟨3546208,3826482⟩,
  ⟨3546134,3826414⟩,
  ⟨3546061,3826345⟩,
  ⟨3545987,3826277⟩,
  ⟨3545913,3826208⟩,
  ⟨3545839,3826139⟩,
  ⟨3545766,3826071⟩,
  ⟨3545692,3826002⟩,
  ⟨3545618,3825934⟩,
  ⟨3545544,3825865⟩,
  ⟨3545471,3825797⟩,
  ⟨3545397,3825728⟩,
  ⟨3545323,3825659⟩,
  ⟨3545250,3825591⟩,
  ⟨3545176,3825522⟩,
  ⟨3545102,3825454⟩,
  ⟨3545028,3825385⟩,
  ⟨3544955,3825317⟩,
  ⟨3544881,3825249⟩,
  ⟨3544808,3825180⟩,
  ⟨3544734,3825112⟩,
  ⟨3544660,3825043⟩
]

theorem screenA142000Block07168_07200 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07168 screenA142000Boundary07200 screenA142000Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7168 screenA142000Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07200_07232 : List CellEndpoint := [
  ⟨3544587,3824975⟩,
  ⟨3544513,3824906⟩,
  ⟨3544439,3824838⟩,
  ⟨3544366,3824769⟩,
  ⟨3544292,3824701⟩,
  ⟨3544219,3824633⟩,
  ⟨3544145,3824564⟩,
  ⟨3544072,3824496⟩,
  ⟨3543998,3824428⟩,
  ⟨3543925,3824359⟩,
  ⟨3543851,3824291⟩,
  ⟨3543778,3824222⟩,
  ⟨3543704,3824154⟩,
  ⟨3543630,3824086⟩,
  ⟨3543557,3824017⟩,
  ⟨3543484,3823949⟩,
  ⟨3543410,3823881⟩,
  ⟨3543337,3823813⟩,
  ⟨3543263,3823744⟩,
  ⟨3543190,3823676⟩,
  ⟨3543116,3823608⟩,
  ⟨3543043,3823539⟩,
  ⟨3542969,3823471⟩,
  ⟨3542896,3823403⟩,
  ⟨3542823,3823335⟩,
  ⟨3542749,3823266⟩,
  ⟨3542676,3823198⟩,
  ⟨3542602,3823130⟩,
  ⟨3542529,3823062⟩,
  ⟨3542456,3822994⟩,
  ⟨3542382,3822925⟩,
  ⟨3542309,3822857⟩
]

theorem screenA142000Block07200_07232 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07200 screenA142000Boundary07232 screenA142000Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7200 screenA142000Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07232_07264 : List CellEndpoint := [
  ⟨3542236,3822789⟩,
  ⟨3542162,3822721⟩,
  ⟨3542089,3822653⟩,
  ⟨3542016,3822585⟩,
  ⟨3541942,3822517⟩,
  ⟨3541869,3822448⟩,
  ⟨3541796,3822380⟩,
  ⟨3541722,3822312⟩,
  ⟨3541649,3822244⟩,
  ⟨3541576,3822176⟩,
  ⟨3541503,3822108⟩,
  ⟨3541429,3822040⟩,
  ⟨3541356,3821972⟩,
  ⟨3541283,3821904⟩,
  ⟨3541210,3821836⟩,
  ⟨3541136,3821768⟩,
  ⟨3541063,3821700⟩,
  ⟨3540990,3821631⟩,
  ⟨3540917,3821563⟩,
  ⟨3540844,3821495⟩,
  ⟨3540771,3821427⟩,
  ⟨3540697,3821359⟩,
  ⟨3540624,3821291⟩,
  ⟨3540551,3821223⟩,
  ⟨3540478,3821156⟩,
  ⟨3540405,3821088⟩,
  ⟨3540332,3821020⟩,
  ⟨3540259,3820952⟩,
  ⟨3540185,3820884⟩,
  ⟨3540112,3820816⟩,
  ⟨3540039,3820748⟩,
  ⟨3539966,3820680⟩
]

theorem screenA142000Block07232_07264 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07232 screenA142000Boundary07264 screenA142000Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7232 screenA142000Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07264_07296 : List CellEndpoint := [
  ⟨3539893,3820612⟩,
  ⟨3539820,3820544⟩,
  ⟨3539747,3820476⟩,
  ⟨3539674,3820408⟩,
  ⟨3539601,3820341⟩,
  ⟨3539528,3820273⟩,
  ⟨3539455,3820205⟩,
  ⟨3539382,3820137⟩,
  ⟨3539309,3820069⟩,
  ⟨3539236,3820001⟩,
  ⟨3539163,3819933⟩,
  ⟨3539090,3819866⟩,
  ⟨3539017,3819798⟩,
  ⟨3538944,3819730⟩,
  ⟨3538871,3819662⟩,
  ⟨3538798,3819594⟩,
  ⟨3538725,3819527⟩,
  ⟨3538652,3819459⟩,
  ⟨3538579,3819391⟩,
  ⟨3538506,3819323⟩,
  ⟨3538433,3819256⟩,
  ⟨3538361,3819188⟩,
  ⟨3538288,3819120⟩,
  ⟨3538215,3819053⟩,
  ⟨3538142,3818985⟩,
  ⟨3538069,3818917⟩,
  ⟨3537996,3818849⟩,
  ⟨3537923,3818782⟩,
  ⟨3537851,3818714⟩,
  ⟨3537778,3818646⟩,
  ⟨3537705,3818579⟩,
  ⟨3537632,3818511⟩
]

theorem screenA142000Block07264_07296 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07264 screenA142000Boundary07296 screenA142000Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7264 screenA142000Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07296_07328 : List CellEndpoint := [
  ⟨3537559,3818443⟩,
  ⟨3537487,3818376⟩,
  ⟨3537414,3818308⟩,
  ⟨3537341,3818241⟩,
  ⟨3537268,3818173⟩,
  ⟨3537195,3818105⟩,
  ⟨3537123,3818038⟩,
  ⟨3537050,3817970⟩,
  ⟨3536977,3817903⟩,
  ⟨3536905,3817835⟩,
  ⟨3536832,3817767⟩,
  ⟨3536759,3817700⟩,
  ⟨3536686,3817632⟩,
  ⟨3536614,3817565⟩,
  ⟨3536541,3817497⟩,
  ⟨3536468,3817430⟩,
  ⟨3536396,3817362⟩,
  ⟨3536323,3817295⟩,
  ⟨3536250,3817227⟩,
  ⟨3536178,3817160⟩,
  ⟨3536105,3817092⟩,
  ⟨3536033,3817025⟩,
  ⟨3535960,3816957⟩,
  ⟨3535887,3816890⟩,
  ⟨3535815,3816822⟩,
  ⟨3535742,3816755⟩,
  ⟨3535670,3816688⟩,
  ⟨3535597,3816620⟩,
  ⟨3535524,3816553⟩,
  ⟨3535452,3816485⟩,
  ⟨3535379,3816418⟩,
  ⟨3535307,3816351⟩
]

theorem screenA142000Block07296_07328 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07296 screenA142000Boundary07328 screenA142000Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7296 screenA142000Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07328_07360 : List CellEndpoint := [
  ⟨3535234,3816283⟩,
  ⟨3535162,3816216⟩,
  ⟨3535089,3816148⟩,
  ⟨3535017,3816081⟩,
  ⟨3534944,3816014⟩,
  ⟨3534872,3815946⟩,
  ⟨3534799,3815879⟩,
  ⟨3534727,3815812⟩,
  ⟨3534654,3815744⟩,
  ⟨3534582,3815677⟩,
  ⟨3534509,3815610⟩,
  ⟨3534437,3815543⟩,
  ⟨3534365,3815475⟩,
  ⟨3534292,3815408⟩,
  ⟨3534220,3815341⟩,
  ⟨3534147,3815273⟩,
  ⟨3534075,3815206⟩,
  ⟨3534003,3815139⟩,
  ⟨3533930,3815072⟩,
  ⟨3533858,3815005⟩,
  ⟨3533785,3814937⟩,
  ⟨3533713,3814870⟩,
  ⟨3533641,3814803⟩,
  ⟨3533568,3814736⟩,
  ⟨3533496,3814669⟩,
  ⟨3533424,3814601⟩,
  ⟨3533351,3814534⟩,
  ⟨3533279,3814467⟩,
  ⟨3533207,3814400⟩,
  ⟨3533134,3814333⟩,
  ⟨3533062,3814266⟩,
  ⟨3532990,3814198⟩
]

theorem screenA142000Block07328_07360 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07328 screenA142000Boundary07360 screenA142000Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7328 screenA142000Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07360_07392 : List CellEndpoint := [
  ⟨3532918,3814131⟩,
  ⟨3532845,3814064⟩,
  ⟨3532773,3813997⟩,
  ⟨3532701,3813930⟩,
  ⟨3532629,3813863⟩,
  ⟨3532556,3813796⟩,
  ⟨3532484,3813729⟩,
  ⟨3532412,3813662⟩,
  ⟨3532340,3813595⟩,
  ⟨3532268,3813528⟩,
  ⟨3532195,3813461⟩,
  ⟨3532123,3813394⟩,
  ⟨3532051,3813327⟩,
  ⟨3531979,3813259⟩,
  ⟨3531907,3813192⟩,
  ⟨3531835,3813125⟩,
  ⟨3531762,3813058⟩,
  ⟨3531690,3812992⟩,
  ⟨3531618,3812925⟩,
  ⟨3531546,3812858⟩,
  ⟨3531474,3812791⟩,
  ⟨3531402,3812724⟩,
  ⟨3531330,3812657⟩,
  ⟨3531258,3812590⟩,
  ⟨3531186,3812523⟩,
  ⟨3531114,3812456⟩,
  ⟨3531042,3812389⟩,
  ⟨3530969,3812322⟩,
  ⟨3530897,3812255⟩,
  ⟨3530825,3812188⟩,
  ⟨3530753,3812121⟩,
  ⟨3530681,3812055⟩
]

theorem screenA142000Block07360_07392 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07360 screenA142000Boundary07392 screenA142000Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7360 screenA142000Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07392_07424 : List CellEndpoint := [
  ⟨3530609,3811988⟩,
  ⟨3530537,3811921⟩,
  ⟨3530465,3811854⟩,
  ⟨3530393,3811787⟩,
  ⟨3530321,3811720⟩,
  ⟨3530249,3811654⟩,
  ⟨3530177,3811587⟩,
  ⟨3530106,3811520⟩,
  ⟨3530034,3811453⟩,
  ⟨3529962,3811386⟩,
  ⟨3529890,3811320⟩,
  ⟨3529818,3811253⟩,
  ⟨3529746,3811186⟩,
  ⟨3529674,3811119⟩,
  ⟨3529602,3811052⟩,
  ⟨3529530,3810986⟩,
  ⟨3529458,3810919⟩,
  ⟨3529386,3810852⟩,
  ⟨3529315,3810786⟩,
  ⟨3529243,3810719⟩,
  ⟨3529171,3810652⟩,
  ⟨3529099,3810585⟩,
  ⟨3529027,3810519⟩,
  ⟨3528955,3810452⟩,
  ⟨3528884,3810385⟩,
  ⟨3528812,3810319⟩,
  ⟨3528740,3810252⟩,
  ⟨3528668,3810185⟩,
  ⟨3528597,3810119⟩,
  ⟨3528525,3810052⟩,
  ⟨3528453,3809985⟩,
  ⟨3528381,3809919⟩
]

theorem screenA142000Block07392_07424 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07392 screenA142000Boundary07424 screenA142000Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7392 screenA142000Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07424_07456 : List CellEndpoint := [
  ⟨3528310,3809852⟩,
  ⟨3528238,3809786⟩,
  ⟨3528166,3809719⟩,
  ⟨3528094,3809652⟩,
  ⟨3528023,3809586⟩,
  ⟨3527951,3809519⟩,
  ⟨3527879,3809453⟩,
  ⟨3527808,3809386⟩,
  ⟨3527736,3809320⟩,
  ⟨3527664,3809253⟩,
  ⟨3527593,3809187⟩,
  ⟨3527521,3809120⟩,
  ⟨3527449,3809054⟩,
  ⟨3527378,3808987⟩,
  ⟨3527306,3808921⟩,
  ⟨3527234,3808854⟩,
  ⟨3527163,3808788⟩,
  ⟨3527091,3808721⟩,
  ⟨3527019,3808655⟩,
  ⟨3526948,3808588⟩,
  ⟨3526876,3808522⟩,
  ⟨3526805,3808455⟩,
  ⟨3526733,3808389⟩,
  ⟨3526662,3808322⟩,
  ⟨3526590,3808256⟩,
  ⟨3526519,3808190⟩,
  ⟨3526447,3808123⟩,
  ⟨3526375,3808057⟩,
  ⟨3526304,3807990⟩,
  ⟨3526232,3807924⟩,
  ⟨3526161,3807858⟩,
  ⟨3526089,3807791⟩
]

theorem screenA142000Block07424_07456 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07424 screenA142000Boundary07456 screenA142000Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7424 screenA142000Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07456_07488 : List CellEndpoint := [
  ⟨3526018,3807725⟩,
  ⟨3525946,3807659⟩,
  ⟨3525875,3807592⟩,
  ⟨3525804,3807526⟩,
  ⟨3525732,3807460⟩,
  ⟨3525661,3807393⟩,
  ⟨3525589,3807327⟩,
  ⟨3525518,3807261⟩,
  ⟨3525446,3807194⟩,
  ⟨3525375,3807128⟩,
  ⟨3525304,3807062⟩,
  ⟨3525232,3806996⟩,
  ⟨3525161,3806929⟩,
  ⟨3525089,3806863⟩,
  ⟨3525018,3806797⟩,
  ⟨3524947,3806731⟩,
  ⟨3524875,3806664⟩,
  ⟨3524804,3806598⟩,
  ⟨3524733,3806532⟩,
  ⟨3524661,3806466⟩,
  ⟨3524590,3806399⟩,
  ⟨3524519,3806333⟩,
  ⟨3524447,3806267⟩,
  ⟨3524376,3806201⟩,
  ⟨3524305,3806135⟩,
  ⟨3524233,3806069⟩,
  ⟨3524162,3806002⟩,
  ⟨3524091,3805936⟩,
  ⟨3524020,3805870⟩,
  ⟨3523948,3805804⟩,
  ⟨3523877,3805738⟩,
  ⟨3523806,3805672⟩
]

theorem screenA142000Block07456_07488 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07456 screenA142000Boundary07488 screenA142000Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7456 screenA142000Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07488_07520 : List CellEndpoint := [
  ⟨3523735,3805606⟩,
  ⟨3523663,3805540⟩,
  ⟨3523592,3805473⟩,
  ⟨3523521,3805407⟩,
  ⟨3523450,3805341⟩,
  ⟨3523379,3805275⟩,
  ⟨3523307,3805209⟩,
  ⟨3523236,3805143⟩,
  ⟨3523165,3805077⟩,
  ⟨3523094,3805011⟩,
  ⟨3523023,3804945⟩,
  ⟨3522952,3804879⟩,
  ⟨3522880,3804813⟩,
  ⟨3522809,3804747⟩,
  ⟨3522738,3804681⟩,
  ⟨3522667,3804615⟩,
  ⟨3522596,3804549⟩,
  ⟨3522525,3804483⟩,
  ⟨3522454,3804417⟩,
  ⟨3522383,3804351⟩,
  ⟨3522312,3804285⟩,
  ⟨3522241,3804219⟩,
  ⟨3522170,3804153⟩,
  ⟨3522099,3804087⟩,
  ⟨3522027,3804021⟩,
  ⟨3521956,3803956⟩,
  ⟨3521885,3803890⟩,
  ⟨3521814,3803824⟩,
  ⟨3521743,3803758⟩,
  ⟨3521672,3803692⟩,
  ⟨3521601,3803626⟩,
  ⟨3521530,3803560⟩
]

theorem screenA142000Block07488_07520 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07488 screenA142000Boundary07520 screenA142000Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7488 screenA142000Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07520_07552 : List CellEndpoint := [
  ⟨3521459,3803494⟩,
  ⟨3521388,3803429⟩,
  ⟨3521317,3803363⟩,
  ⟨3521247,3803297⟩,
  ⟨3521176,3803231⟩,
  ⟨3521105,3803165⟩,
  ⟨3521034,3803099⟩,
  ⟨3520963,3803034⟩,
  ⟨3520892,3802968⟩,
  ⟨3520821,3802902⟩,
  ⟨3520750,3802836⟩,
  ⟨3520679,3802770⟩,
  ⟨3520608,3802705⟩,
  ⟨3520537,3802639⟩,
  ⟨3520467,3802573⟩,
  ⟨3520396,3802507⟩,
  ⟨3520325,3802442⟩,
  ⟨3520254,3802376⟩,
  ⟨3520183,3802310⟩,
  ⟨3520112,3802245⟩,
  ⟨3520041,3802179⟩,
  ⟨3519971,3802113⟩,
  ⟨3519900,3802047⟩,
  ⟨3519829,3801982⟩,
  ⟨3519758,3801916⟩,
  ⟨3519687,3801850⟩,
  ⟨3519617,3801785⟩,
  ⟨3519546,3801719⟩,
  ⟨3519475,3801654⟩,
  ⟨3519404,3801588⟩,
  ⟨3519334,3801522⟩,
  ⟨3519263,3801457⟩
]

theorem screenA142000Block07520_07552 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07520 screenA142000Boundary07552 screenA142000Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7520 screenA142000Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07552_07584 : List CellEndpoint := [
  ⟨3519192,3801391⟩,
  ⟨3519122,3801325⟩,
  ⟨3519051,3801260⟩,
  ⟨3518980,3801194⟩,
  ⟨3518909,3801129⟩,
  ⟨3518839,3801063⟩,
  ⟨3518768,3800998⟩,
  ⟨3518697,3800932⟩,
  ⟨3518627,3800866⟩,
  ⟨3518556,3800801⟩,
  ⟨3518485,3800735⟩,
  ⟨3518415,3800670⟩,
  ⟨3518344,3800604⟩,
  ⟨3518274,3800539⟩,
  ⟨3518203,3800473⟩,
  ⟨3518132,3800408⟩,
  ⟨3518062,3800342⟩,
  ⟨3517991,3800277⟩,
  ⟨3517921,3800211⟩,
  ⟨3517850,3800146⟩,
  ⟨3517779,3800080⟩,
  ⟨3517709,3800015⟩,
  ⟨3517638,3799950⟩,
  ⟨3517568,3799884⟩,
  ⟨3517497,3799819⟩,
  ⟨3517427,3799753⟩,
  ⟨3517356,3799688⟩,
  ⟨3517286,3799622⟩,
  ⟨3517215,3799557⟩,
  ⟨3517145,3799492⟩,
  ⟨3517074,3799426⟩,
  ⟨3517004,3799361⟩
]

theorem screenA142000Block07552_07584 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07552 screenA142000Boundary07584 screenA142000Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7552 screenA142000Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07584_07616 : List CellEndpoint := [
  ⟨3516933,3799296⟩,
  ⟨3516863,3799230⟩,
  ⟨3516792,3799165⟩,
  ⟨3516722,3799099⟩,
  ⟨3516651,3799034⟩,
  ⟨3516581,3798969⟩,
  ⟨3516510,3798903⟩,
  ⟨3516440,3798838⟩,
  ⟨3516370,3798773⟩,
  ⟨3516299,3798708⟩,
  ⟨3516229,3798642⟩,
  ⟨3516158,3798577⟩,
  ⟨3516088,3798512⟩,
  ⟨3516018,3798446⟩,
  ⟨3515947,3798381⟩,
  ⟨3515877,3798316⟩,
  ⟨3515807,3798251⟩,
  ⟨3515736,3798185⟩,
  ⟨3515666,3798120⟩,
  ⟨3515596,3798055⟩,
  ⟨3515525,3797990⟩,
  ⟨3515455,3797925⟩,
  ⟨3515385,3797859⟩,
  ⟨3515314,3797794⟩,
  ⟨3515244,3797729⟩,
  ⟨3515174,3797664⟩,
  ⟨3515104,3797599⟩,
  ⟨3515033,3797534⟩,
  ⟨3514963,3797468⟩,
  ⟨3514893,3797403⟩,
  ⟨3514822,3797338⟩,
  ⟨3514752,3797273⟩
]

theorem screenA142000Block07584_07616 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07584 screenA142000Boundary07616 screenA142000Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7584 screenA142000Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07616_07648 : List CellEndpoint := [
  ⟨3514682,3797208⟩,
  ⟨3514612,3797143⟩,
  ⟨3514542,3797078⟩,
  ⟨3514471,3797013⟩,
  ⟨3514401,3796947⟩,
  ⟨3514331,3796882⟩,
  ⟨3514261,3796817⟩,
  ⟨3514191,3796752⟩,
  ⟨3514120,3796687⟩,
  ⟨3514050,3796622⟩,
  ⟨3513980,3796557⟩,
  ⟨3513910,3796492⟩,
  ⟨3513840,3796427⟩,
  ⟨3513770,3796362⟩,
  ⟨3513700,3796297⟩,
  ⟨3513629,3796232⟩,
  ⟨3513559,3796167⟩,
  ⟨3513489,3796102⟩,
  ⟨3513419,3796037⟩,
  ⟨3513349,3795972⟩,
  ⟨3513279,3795907⟩,
  ⟨3513209,3795842⟩,
  ⟨3513139,3795777⟩,
  ⟨3513069,3795712⟩,
  ⟨3512999,3795647⟩,
  ⟨3512929,3795582⟩,
  ⟨3512859,3795517⟩,
  ⟨3512789,3795452⟩,
  ⟨3512719,3795387⟩,
  ⟨3512649,3795323⟩,
  ⟨3512579,3795258⟩,
  ⟨3512509,3795193⟩
]

theorem screenA142000Block07616_07648 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07616 screenA142000Boundary07648 screenA142000Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7616 screenA142000Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07648_07680 : List CellEndpoint := [
  ⟨3512439,3795128⟩,
  ⟨3512369,3795063⟩,
  ⟨3512299,3794998⟩,
  ⟨3512229,3794933⟩,
  ⟨3512159,3794868⟩,
  ⟨3512089,3794804⟩,
  ⟨3512019,3794739⟩,
  ⟨3511949,3794674⟩,
  ⟨3511879,3794609⟩,
  ⟨3511809,3794544⟩,
  ⟨3511739,3794479⟩,
  ⟨3511669,3794415⟩,
  ⟨3511599,3794350⟩,
  ⟨3511530,3794285⟩,
  ⟨3511460,3794220⟩,
  ⟨3511390,3794156⟩,
  ⟨3511320,3794091⟩,
  ⟨3511250,3794026⟩,
  ⟨3511180,3793961⟩,
  ⟨3511110,3793897⟩,
  ⟨3511041,3793832⟩,
  ⟨3510971,3793767⟩,
  ⟨3510901,3793702⟩,
  ⟨3510831,3793638⟩,
  ⟨3510761,3793573⟩,
  ⟨3510692,3793508⟩,
  ⟨3510622,3793444⟩,
  ⟨3510552,3793379⟩,
  ⟨3510482,3793314⟩,
  ⟨3510412,3793250⟩,
  ⟨3510343,3793185⟩,
  ⟨3510273,3793120⟩
]

theorem screenA142000Block07648_07680 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07648 screenA142000Boundary07680 screenA142000Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7648 screenA142000Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07168_07232 : List CellEndpoint := screenA142000Rows07168_07200++screenA142000Rows07200_07232
theorem screenA142000Block07168_07232 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07168 screenA142000Boundary07232 screenA142000Rows07168_07232 :=
  screenA142000Block07168_07200.append screenA142000Block07200_07232

def screenA142000Rows07232_07296 : List CellEndpoint := screenA142000Rows07232_07264++screenA142000Rows07264_07296
theorem screenA142000Block07232_07296 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07232 screenA142000Boundary07296 screenA142000Rows07232_07296 :=
  screenA142000Block07232_07264.append screenA142000Block07264_07296

def screenA142000Rows07168_07296 : List CellEndpoint := screenA142000Rows07168_07232++screenA142000Rows07232_07296
theorem screenA142000Block07168_07296 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07168 screenA142000Boundary07296 screenA142000Rows07168_07296 :=
  screenA142000Block07168_07232.append screenA142000Block07232_07296

def screenA142000Rows07296_07360 : List CellEndpoint := screenA142000Rows07296_07328++screenA142000Rows07328_07360
theorem screenA142000Block07296_07360 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07296 screenA142000Boundary07360 screenA142000Rows07296_07360 :=
  screenA142000Block07296_07328.append screenA142000Block07328_07360

def screenA142000Rows07360_07424 : List CellEndpoint := screenA142000Rows07360_07392++screenA142000Rows07392_07424
theorem screenA142000Block07360_07424 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07360 screenA142000Boundary07424 screenA142000Rows07360_07424 :=
  screenA142000Block07360_07392.append screenA142000Block07392_07424

def screenA142000Rows07296_07424 : List CellEndpoint := screenA142000Rows07296_07360++screenA142000Rows07360_07424
theorem screenA142000Block07296_07424 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07296 screenA142000Boundary07424 screenA142000Rows07296_07424 :=
  screenA142000Block07296_07360.append screenA142000Block07360_07424

def screenA142000Rows07168_07424 : List CellEndpoint := screenA142000Rows07168_07296++screenA142000Rows07296_07424
theorem screenA142000Block07168_07424 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07168 screenA142000Boundary07424 screenA142000Rows07168_07424 :=
  screenA142000Block07168_07296.append screenA142000Block07296_07424

def screenA142000Rows07424_07488 : List CellEndpoint := screenA142000Rows07424_07456++screenA142000Rows07456_07488
theorem screenA142000Block07424_07488 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07424 screenA142000Boundary07488 screenA142000Rows07424_07488 :=
  screenA142000Block07424_07456.append screenA142000Block07456_07488

def screenA142000Rows07488_07552 : List CellEndpoint := screenA142000Rows07488_07520++screenA142000Rows07520_07552
theorem screenA142000Block07488_07552 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07488 screenA142000Boundary07552 screenA142000Rows07488_07552 :=
  screenA142000Block07488_07520.append screenA142000Block07520_07552

def screenA142000Rows07424_07552 : List CellEndpoint := screenA142000Rows07424_07488++screenA142000Rows07488_07552
theorem screenA142000Block07424_07552 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07424 screenA142000Boundary07552 screenA142000Rows07424_07552 :=
  screenA142000Block07424_07488.append screenA142000Block07488_07552

def screenA142000Rows07552_07616 : List CellEndpoint := screenA142000Rows07552_07584++screenA142000Rows07584_07616
theorem screenA142000Block07552_07616 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07552 screenA142000Boundary07616 screenA142000Rows07552_07616 :=
  screenA142000Block07552_07584.append screenA142000Block07584_07616

def screenA142000Rows07616_07680 : List CellEndpoint := screenA142000Rows07616_07648++screenA142000Rows07648_07680
theorem screenA142000Block07616_07680 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07616 screenA142000Boundary07680 screenA142000Rows07616_07680 :=
  screenA142000Block07616_07648.append screenA142000Block07648_07680

def screenA142000Rows07552_07680 : List CellEndpoint := screenA142000Rows07552_07616++screenA142000Rows07616_07680
theorem screenA142000Block07552_07680 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07552 screenA142000Boundary07680 screenA142000Rows07552_07680 :=
  screenA142000Block07552_07616.append screenA142000Block07616_07680

def screenA142000Rows07424_07680 : List CellEndpoint := screenA142000Rows07424_07552++screenA142000Rows07552_07680
theorem screenA142000Block07424_07680 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07424 screenA142000Boundary07680 screenA142000Rows07424_07680 :=
  screenA142000Block07424_07552.append screenA142000Block07552_07680

def screenA142000Rows07168_07680 : List CellEndpoint := screenA142000Rows07168_07424++screenA142000Rows07424_07680
theorem screenA142000Block07168_07680 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07168 screenA142000Boundary07680 screenA142000Rows07168_07680 :=
  screenA142000Block07168_07424.append screenA142000Block07424_07680

end V8.RealModel.ScreenGrid
