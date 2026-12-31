import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows10752_10784 : List CellEndpoint := [
  ⟨3298967,3599816⟩,
  ⟨3298913,3599768⟩,
  ⟨3298860,3599719⟩,
  ⟨3298806,3599671⟩,
  ⟨3298752,3599623⟩,
  ⟨3298698,3599574⟩,
  ⟨3298645,3599526⟩,
  ⟨3298591,3599477⟩,
  ⟨3298537,3599429⟩,
  ⟨3298484,3599381⟩,
  ⟨3298430,3599332⟩,
  ⟨3298376,3599284⟩,
  ⟨3298322,3599236⟩,
  ⟨3298269,3599188⟩,
  ⟨3298215,3599139⟩,
  ⟨3298161,3599091⟩,
  ⟨3298108,3599043⟩,
  ⟨3298054,3598994⟩,
  ⟨3298000,3598946⟩,
  ⟨3297947,3598898⟩,
  ⟨3297893,3598849⟩,
  ⟨3297839,3598801⟩,
  ⟨3297786,3598753⟩,
  ⟨3297732,3598705⟩,
  ⟨3297678,3598656⟩,
  ⟨3297625,3598608⟩,
  ⟨3297571,3598560⟩,
  ⟨3297517,3598511⟩,
  ⟨3297464,3598463⟩,
  ⟨3297410,3598415⟩,
  ⟨3297356,3598367⟩,
  ⟨3297303,3598318⟩
]

theorem screenA130300Block10752_10784 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10752 screenA130300Boundary10784 screenA130300Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10752 screenA130300Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10784_10816 : List CellEndpoint := [
  ⟨3297249,3598270⟩,
  ⟨3297196,3598222⟩,
  ⟨3297142,3598174⟩,
  ⟨3297088,3598125⟩,
  ⟨3297035,3598077⟩,
  ⟨3296981,3598029⟩,
  ⟨3296928,3597981⟩,
  ⟨3296874,3597933⟩,
  ⟨3296820,3597884⟩,
  ⟨3296767,3597836⟩,
  ⟨3296713,3597788⟩,
  ⟨3296660,3597740⟩,
  ⟨3296606,3597692⟩,
  ⟨3296552,3597643⟩,
  ⟨3296499,3597595⟩,
  ⟨3296445,3597547⟩,
  ⟨3296392,3597499⟩,
  ⟨3296338,3597451⟩,
  ⟨3296285,3597402⟩,
  ⟨3296231,3597354⟩,
  ⟨3296178,3597306⟩,
  ⟨3296124,3597258⟩,
  ⟨3296070,3597210⟩,
  ⟨3296017,3597162⟩,
  ⟨3295963,3597113⟩,
  ⟨3295910,3597065⟩,
  ⟨3295856,3597017⟩,
  ⟨3295803,3596969⟩,
  ⟨3295749,3596921⟩,
  ⟨3295696,3596873⟩,
  ⟨3295642,3596825⟩,
  ⟨3295589,3596776⟩
]

theorem screenA130300Block10784_10816 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10784 screenA130300Boundary10816 screenA130300Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10784 screenA130300Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10816_10848 : List CellEndpoint := [
  ⟨3295535,3596728⟩,
  ⟨3295482,3596680⟩,
  ⟨3295428,3596632⟩,
  ⟨3295375,3596584⟩,
  ⟨3295321,3596536⟩,
  ⟨3295268,3596488⟩,
  ⟨3295214,3596440⟩,
  ⟨3295161,3596392⟩,
  ⟨3295107,3596343⟩,
  ⟨3295054,3596295⟩,
  ⟨3295000,3596247⟩,
  ⟨3294947,3596199⟩,
  ⟨3294893,3596151⟩,
  ⟨3294840,3596103⟩,
  ⟨3294786,3596055⟩,
  ⟨3294733,3596007⟩,
  ⟨3294680,3595959⟩,
  ⟨3294626,3595911⟩,
  ⟨3294573,3595863⟩,
  ⟨3294519,3595815⟩,
  ⟨3294466,3595767⟩,
  ⟨3294412,3595719⟩,
  ⟨3294359,3595671⟩,
  ⟨3294306,3595623⟩,
  ⟨3294252,3595575⟩,
  ⟨3294199,3595527⟩,
  ⟨3294145,3595479⟩,
  ⟨3294092,3595431⟩,
  ⟨3294038,3595382⟩,
  ⟨3293985,3595334⟩,
  ⟨3293932,3595286⟩,
  ⟨3293878,3595238⟩
]

theorem screenA130300Block10816_10848 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10816 screenA130300Boundary10848 screenA130300Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10816 screenA130300Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10848_10880 : List CellEndpoint := [
  ⟨3293825,3595190⟩,
  ⟨3293772,3595142⟩,
  ⟨3293718,3595094⟩,
  ⟨3293665,3595047⟩,
  ⟨3293611,3594999⟩,
  ⟨3293558,3594951⟩,
  ⟨3293505,3594903⟩,
  ⟨3293451,3594855⟩,
  ⟨3293398,3594807⟩,
  ⟨3293345,3594759⟩,
  ⟨3293291,3594711⟩,
  ⟨3293238,3594663⟩,
  ⟨3293185,3594615⟩,
  ⟨3293131,3594567⟩,
  ⟨3293078,3594519⟩,
  ⟨3293025,3594471⟩,
  ⟨3292971,3594423⟩,
  ⟨3292918,3594375⟩,
  ⟨3292865,3594327⟩,
  ⟨3292811,3594279⟩,
  ⟨3292758,3594231⟩,
  ⟨3292705,3594183⟩,
  ⟨3292652,3594135⟩,
  ⟨3292598,3594088⟩,
  ⟨3292545,3594040⟩,
  ⟨3292492,3593992⟩,
  ⟨3292438,3593944⟩,
  ⟨3292385,3593896⟩,
  ⟨3292332,3593848⟩,
  ⟨3292279,3593800⟩,
  ⟨3292225,3593752⟩,
  ⟨3292172,3593704⟩
]

theorem screenA130300Block10848_10880 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10848 screenA130300Boundary10880 screenA130300Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10848 screenA130300Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10880_10912 : List CellEndpoint := [
  ⟨3292119,3593657⟩,
  ⟨3292065,3593609⟩,
  ⟨3292012,3593561⟩,
  ⟨3291959,3593513⟩,
  ⟨3291906,3593465⟩,
  ⟨3291852,3593417⟩,
  ⟨3291799,3593369⟩,
  ⟨3291746,3593322⟩,
  ⟨3291693,3593274⟩,
  ⟨3291640,3593226⟩,
  ⟨3291586,3593178⟩,
  ⟨3291533,3593130⟩,
  ⟨3291480,3593082⟩,
  ⟨3291427,3593035⟩,
  ⟨3291373,3592987⟩,
  ⟨3291320,3592939⟩,
  ⟨3291267,3592891⟩,
  ⟨3291214,3592843⟩,
  ⟨3291161,3592795⟩,
  ⟨3291107,3592748⟩,
  ⟨3291054,3592700⟩,
  ⟨3291001,3592652⟩,
  ⟨3290948,3592604⟩,
  ⟨3290895,3592557⟩,
  ⟨3290842,3592509⟩,
  ⟨3290788,3592461⟩,
  ⟨3290735,3592413⟩,
  ⟨3290682,3592365⟩,
  ⟨3290629,3592318⟩,
  ⟨3290576,3592270⟩,
  ⟨3290523,3592222⟩,
  ⟨3290469,3592174⟩
]

theorem screenA130300Block10880_10912 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10880 screenA130300Boundary10912 screenA130300Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10880 screenA130300Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10912_10944 : List CellEndpoint := [
  ⟨3290416,3592127⟩,
  ⟨3290363,3592079⟩,
  ⟨3290310,3592031⟩,
  ⟨3290257,3591983⟩,
  ⟨3290204,3591936⟩,
  ⟨3290151,3591888⟩,
  ⟨3290097,3591840⟩,
  ⟨3290044,3591792⟩,
  ⟨3289991,3591745⟩,
  ⟨3289938,3591697⟩,
  ⟨3289885,3591649⟩,
  ⟨3289832,3591602⟩,
  ⟨3289779,3591554⟩,
  ⟨3289726,3591506⟩,
  ⟨3289673,3591458⟩,
  ⟨3289620,3591411⟩,
  ⟨3289566,3591363⟩,
  ⟨3289513,3591315⟩,
  ⟨3289460,3591268⟩,
  ⟨3289407,3591220⟩,
  ⟨3289354,3591172⟩,
  ⟨3289301,3591125⟩,
  ⟨3289248,3591077⟩,
  ⟨3289195,3591029⟩,
  ⟨3289142,3590982⟩,
  ⟨3289089,3590934⟩,
  ⟨3289036,3590886⟩,
  ⟨3288983,3590839⟩,
  ⟨3288930,3590791⟩,
  ⟨3288877,3590743⟩,
  ⟨3288824,3590696⟩,
  ⟨3288771,3590648⟩
]

theorem screenA130300Block10912_10944 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10912 screenA130300Boundary10944 screenA130300Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10912 screenA130300Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10944_10976 : List CellEndpoint := [
  ⟨3288718,3590601⟩,
  ⟨3288665,3590553⟩,
  ⟨3288612,3590505⟩,
  ⟨3288559,3590458⟩,
  ⟨3288506,3590410⟩,
  ⟨3288453,3590362⟩,
  ⟨3288400,3590315⟩,
  ⟨3288347,3590267⟩,
  ⟨3288294,3590220⟩,
  ⟨3288241,3590172⟩,
  ⟨3288188,3590124⟩,
  ⟨3288135,3590077⟩,
  ⟨3288082,3590029⟩,
  ⟨3288029,3589982⟩,
  ⟨3287976,3589934⟩,
  ⟨3287923,3589887⟩,
  ⟨3287870,3589839⟩,
  ⟨3287817,3589791⟩,
  ⟨3287764,3589744⟩,
  ⟨3287711,3589696⟩,
  ⟨3287658,3589649⟩,
  ⟨3287605,3589601⟩,
  ⟨3287552,3589554⟩,
  ⟨3287499,3589506⟩,
  ⟨3287446,3589459⟩,
  ⟨3287393,3589411⟩,
  ⟨3287340,3589363⟩,
  ⟨3287287,3589316⟩,
  ⟨3287234,3589268⟩,
  ⟨3287181,3589221⟩,
  ⟨3287129,3589173⟩,
  ⟨3287076,3589126⟩
]

theorem screenA130300Block10944_10976 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10944 screenA130300Boundary10976 screenA130300Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10944 screenA130300Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10976_11008 : List CellEndpoint := [
  ⟨3287023,3589078⟩,
  ⟨3286970,3589031⟩,
  ⟨3286917,3588983⟩,
  ⟨3286864,3588936⟩,
  ⟨3286811,3588888⟩,
  ⟨3286758,3588841⟩,
  ⟨3286705,3588793⟩,
  ⟨3286652,3588746⟩,
  ⟨3286600,3588698⟩,
  ⟨3286547,3588651⟩,
  ⟨3286494,3588603⟩,
  ⟨3286441,3588556⟩,
  ⟨3286388,3588509⟩,
  ⟨3286335,3588461⟩,
  ⟨3286282,3588414⟩,
  ⟨3286230,3588366⟩,
  ⟨3286177,3588319⟩,
  ⟨3286124,3588271⟩,
  ⟨3286071,3588224⟩,
  ⟨3286018,3588176⟩,
  ⟨3285965,3588129⟩,
  ⟨3285913,3588082⟩,
  ⟨3285860,3588034⟩,
  ⟨3285807,3587987⟩,
  ⟨3285754,3587939⟩,
  ⟨3285701,3587892⟩,
  ⟨3285648,3587844⟩,
  ⟨3285596,3587797⟩,
  ⟨3285543,3587750⟩,
  ⟨3285490,3587702⟩,
  ⟨3285437,3587655⟩,
  ⟨3285384,3587607⟩
]

theorem screenA130300Block10976_11008 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10976 screenA130300Boundary11008 screenA130300Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10976 screenA130300Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11008_11040 : List CellEndpoint := [
  ⟨3285332,3587560⟩,
  ⟨3285279,3587513⟩,
  ⟨3285226,3587465⟩,
  ⟨3285173,3587418⟩,
  ⟨3285120,3587371⟩,
  ⟨3285068,3587323⟩,
  ⟨3285015,3587276⟩,
  ⟨3284962,3587228⟩,
  ⟨3284909,3587181⟩,
  ⟨3284857,3587134⟩,
  ⟨3284804,3587086⟩,
  ⟨3284751,3587039⟩,
  ⟨3284698,3586992⟩,
  ⟨3284646,3586944⟩,
  ⟨3284593,3586897⟩,
  ⟨3284540,3586850⟩,
  ⟨3284487,3586802⟩,
  ⟨3284435,3586755⟩,
  ⟨3284382,3586708⟩,
  ⟨3284329,3586660⟩,
  ⟨3284277,3586613⟩,
  ⟨3284224,3586566⟩,
  ⟨3284171,3586518⟩,
  ⟨3284118,3586471⟩,
  ⟨3284066,3586424⟩,
  ⟨3284013,3586377⟩,
  ⟨3283960,3586329⟩,
  ⟨3283908,3586282⟩,
  ⟨3283855,3586235⟩,
  ⟨3283802,3586187⟩,
  ⟨3283750,3586140⟩,
  ⟨3283697,3586093⟩
]

theorem screenA130300Block11008_11040 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11008 screenA130300Boundary11040 screenA130300Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11008 screenA130300Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11040_11072 : List CellEndpoint := [
  ⟨3283644,3586046⟩,
  ⟨3283592,3585998⟩,
  ⟨3283539,3585951⟩,
  ⟨3283486,3585904⟩,
  ⟨3283434,3585856⟩,
  ⟨3283381,3585809⟩,
  ⟨3283328,3585762⟩,
  ⟨3283276,3585715⟩,
  ⟨3283223,3585668⟩,
  ⟨3283170,3585620⟩,
  ⟨3283118,3585573⟩,
  ⟨3283065,3585526⟩,
  ⟨3283012,3585479⟩,
  ⟨3282960,3585431⟩,
  ⟨3282907,3585384⟩,
  ⟨3282855,3585337⟩,
  ⟨3282802,3585290⟩,
  ⟨3282749,3585243⟩,
  ⟨3282697,3585195⟩,
  ⟨3282644,3585148⟩,
  ⟨3282592,3585101⟩,
  ⟨3282539,3585054⟩,
  ⟨3282486,3585007⟩,
  ⟨3282434,3584959⟩,
  ⟨3282381,3584912⟩,
  ⟨3282329,3584865⟩,
  ⟨3282276,3584818⟩,
  ⟨3282224,3584771⟩,
  ⟨3282171,3584724⟩,
  ⟨3282118,3584676⟩,
  ⟨3282066,3584629⟩,
  ⟨3282013,3584582⟩
]

theorem screenA130300Block11040_11072 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11040 screenA130300Boundary11072 screenA130300Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11040 screenA130300Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11072_11104 : List CellEndpoint := [
  ⟨3281961,3584535⟩,
  ⟨3281908,3584488⟩,
  ⟨3281856,3584441⟩,
  ⟨3281803,3584393⟩,
  ⟨3281751,3584346⟩,
  ⟨3281698,3584299⟩,
  ⟨3281645,3584252⟩,
  ⟨3281593,3584205⟩,
  ⟨3281540,3584158⟩,
  ⟨3281488,3584111⟩,
  ⟨3281435,3584064⟩,
  ⟨3281383,3584016⟩,
  ⟨3281330,3583969⟩,
  ⟨3281278,3583922⟩,
  ⟨3281225,3583875⟩,
  ⟨3281173,3583828⟩,
  ⟨3281120,3583781⟩,
  ⟨3281068,3583734⟩,
  ⟨3281015,3583687⟩,
  ⟨3280963,3583640⟩,
  ⟨3280910,3583593⟩,
  ⟨3280858,3583546⟩,
  ⟨3280805,3583499⟩,
  ⟨3280753,3583451⟩,
  ⟨3280700,3583404⟩,
  ⟨3280648,3583357⟩,
  ⟨3280595,3583310⟩,
  ⟨3280543,3583263⟩,
  ⟨3280491,3583216⟩,
  ⟨3280438,3583169⟩,
  ⟨3280386,3583122⟩,
  ⟨3280333,3583075⟩
]

theorem screenA130300Block11072_11104 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11072 screenA130300Boundary11104 screenA130300Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11072 screenA130300Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11104_11136 : List CellEndpoint := [
  ⟨3280281,3583028⟩,
  ⟨3280228,3582981⟩,
  ⟨3280176,3582934⟩,
  ⟨3280123,3582887⟩,
  ⟨3280071,3582840⟩,
  ⟨3280019,3582793⟩,
  ⟨3279966,3582746⟩,
  ⟨3279914,3582699⟩,
  ⟨3279861,3582652⟩,
  ⟨3279809,3582605⟩,
  ⟨3279757,3582558⟩,
  ⟨3279704,3582511⟩,
  ⟨3279652,3582464⟩,
  ⟨3279599,3582417⟩,
  ⟨3279547,3582370⟩,
  ⟨3279495,3582323⟩,
  ⟨3279442,3582276⟩,
  ⟨3279390,3582229⟩,
  ⟨3279337,3582182⟩,
  ⟨3279285,3582135⟩,
  ⟨3279233,3582088⟩,
  ⟨3279180,3582041⟩,
  ⟨3279128,3581994⟩,
  ⟨3279076,3581947⟩,
  ⟨3279023,3581900⟩,
  ⟨3278971,3581853⟩,
  ⟨3278918,3581806⟩,
  ⟨3278866,3581760⟩,
  ⟨3278814,3581713⟩,
  ⟨3278761,3581666⟩,
  ⟨3278709,3581619⟩,
  ⟨3278657,3581572⟩
]

theorem screenA130300Block11104_11136 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11104 screenA130300Boundary11136 screenA130300Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11104 screenA130300Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11136_11168 : List CellEndpoint := [
  ⟨3278604,3581525⟩,
  ⟨3278552,3581478⟩,
  ⟨3278500,3581431⟩,
  ⟨3278447,3581384⟩,
  ⟨3278395,3581337⟩,
  ⟨3278343,3581290⟩,
  ⟨3278291,3581244⟩,
  ⟨3278238,3581197⟩,
  ⟨3278186,3581150⟩,
  ⟨3278134,3581103⟩,
  ⟨3278081,3581056⟩,
  ⟨3278029,3581009⟩,
  ⟨3277977,3580962⟩,
  ⟨3277925,3580915⟩,
  ⟨3277872,3580869⟩,
  ⟨3277820,3580822⟩,
  ⟨3277768,3580775⟩,
  ⟨3277715,3580728⟩,
  ⟨3277663,3580681⟩,
  ⟨3277611,3580634⟩,
  ⟨3277559,3580587⟩,
  ⟨3277506,3580541⟩,
  ⟨3277454,3580494⟩,
  ⟨3277402,3580447⟩,
  ⟨3277350,3580400⟩,
  ⟨3277297,3580353⟩,
  ⟨3277245,3580306⟩,
  ⟨3277193,3580260⟩,
  ⟨3277141,3580213⟩,
  ⟨3277089,3580166⟩,
  ⟨3277036,3580119⟩,
  ⟨3276984,3580072⟩
]

theorem screenA130300Block11136_11168 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11136 screenA130300Boundary11168 screenA130300Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11136 screenA130300Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11168_11200 : List CellEndpoint := [
  ⟨3276932,3580026⟩,
  ⟨3276880,3579979⟩,
  ⟨3276827,3579932⟩,
  ⟨3276775,3579885⟩,
  ⟨3276723,3579838⟩,
  ⟨3276671,3579792⟩,
  ⟨3276619,3579745⟩,
  ⟨3276567,3579698⟩,
  ⟨3276514,3579651⟩,
  ⟨3276462,3579605⟩,
  ⟨3276410,3579558⟩,
  ⟨3276358,3579511⟩,
  ⟨3276306,3579464⟩,
  ⟨3276253,3579418⟩,
  ⟨3276201,3579371⟩,
  ⟨3276149,3579324⟩,
  ⟨3276097,3579277⟩,
  ⟨3276045,3579231⟩,
  ⟨3275993,3579184⟩,
  ⟨3275941,3579137⟩,
  ⟨3275888,3579090⟩,
  ⟨3275836,3579044⟩,
  ⟨3275784,3578997⟩,
  ⟨3275732,3578950⟩,
  ⟨3275680,3578904⟩,
  ⟨3275628,3578857⟩,
  ⟨3275576,3578810⟩,
  ⟨3275524,3578763⟩,
  ⟨3275471,3578717⟩,
  ⟨3275419,3578670⟩,
  ⟨3275367,3578623⟩,
  ⟨3275315,3578577⟩
]

theorem screenA130300Block11168_11200 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11168 screenA130300Boundary11200 screenA130300Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11168 screenA130300Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11200_11232 : List CellEndpoint := [
  ⟨3275263,3578530⟩,
  ⟨3275211,3578483⟩,
  ⟨3275159,3578437⟩,
  ⟨3275107,3578390⟩,
  ⟨3275055,3578343⟩,
  ⟨3275003,3578297⟩,
  ⟨3274950,3578250⟩,
  ⟨3274898,3578203⟩,
  ⟨3274846,3578157⟩,
  ⟨3274794,3578110⟩,
  ⟨3274742,3578063⟩,
  ⟨3274690,3578017⟩,
  ⟨3274638,3577970⟩,
  ⟨3274586,3577923⟩,
  ⟨3274534,3577877⟩,
  ⟨3274482,3577830⟩,
  ⟨3274430,3577784⟩,
  ⟨3274378,3577737⟩,
  ⟨3274326,3577690⟩,
  ⟨3274274,3577644⟩,
  ⟨3274222,3577597⟩,
  ⟨3274170,3577551⟩,
  ⟨3274118,3577504⟩,
  ⟨3274066,3577457⟩,
  ⟨3274014,3577411⟩,
  ⟨3273962,3577364⟩,
  ⟨3273910,3577318⟩,
  ⟨3273858,3577271⟩,
  ⟨3273806,3577224⟩,
  ⟨3273754,3577178⟩,
  ⟨3273702,3577131⟩,
  ⟨3273650,3577085⟩
]

theorem screenA130300Block11200_11232 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11200 screenA130300Boundary11232 screenA130300Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11200 screenA130300Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11232_11264 : List CellEndpoint := [
  ⟨3273598,3577038⟩,
  ⟨3273546,3576992⟩,
  ⟨3273494,3576945⟩,
  ⟨3273442,3576898⟩,
  ⟨3273390,3576852⟩,
  ⟨3273338,3576805⟩,
  ⟨3273286,3576759⟩,
  ⟨3273234,3576712⟩,
  ⟨3273182,3576666⟩,
  ⟨3273130,3576619⟩,
  ⟨3273078,3576573⟩,
  ⟨3273026,3576526⟩,
  ⟨3272974,3576480⟩,
  ⟨3272922,3576433⟩,
  ⟨3272870,3576387⟩,
  ⟨3272818,3576340⟩,
  ⟨3272766,3576294⟩,
  ⟨3272714,3576247⟩,
  ⟨3272662,3576201⟩,
  ⟨3272611,3576154⟩,
  ⟨3272559,3576108⟩,
  ⟨3272507,3576061⟩,
  ⟨3272455,3576015⟩,
  ⟨3272403,3575968⟩,
  ⟨3272351,3575922⟩,
  ⟨3272299,3575875⟩,
  ⟨3272247,3575829⟩,
  ⟨3272195,3575782⟩,
  ⟨3272143,3575736⟩,
  ⟨3272092,3575689⟩,
  ⟨3272040,3575643⟩,
  ⟨3271988,3575596⟩
]

theorem screenA130300Block11232_11264 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11232 screenA130300Boundary11264 screenA130300Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11232 screenA130300Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10752_10816 : List CellEndpoint := screenA130300Rows10752_10784++screenA130300Rows10784_10816
theorem screenA130300Block10752_10816 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10752 screenA130300Boundary10816 screenA130300Rows10752_10816 :=
  screenA130300Block10752_10784.append screenA130300Block10784_10816

def screenA130300Rows10816_10880 : List CellEndpoint := screenA130300Rows10816_10848++screenA130300Rows10848_10880
theorem screenA130300Block10816_10880 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10816 screenA130300Boundary10880 screenA130300Rows10816_10880 :=
  screenA130300Block10816_10848.append screenA130300Block10848_10880

def screenA130300Rows10752_10880 : List CellEndpoint := screenA130300Rows10752_10816++screenA130300Rows10816_10880
theorem screenA130300Block10752_10880 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10752 screenA130300Boundary10880 screenA130300Rows10752_10880 :=
  screenA130300Block10752_10816.append screenA130300Block10816_10880

def screenA130300Rows10880_10944 : List CellEndpoint := screenA130300Rows10880_10912++screenA130300Rows10912_10944
theorem screenA130300Block10880_10944 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10880 screenA130300Boundary10944 screenA130300Rows10880_10944 :=
  screenA130300Block10880_10912.append screenA130300Block10912_10944

def screenA130300Rows10944_11008 : List CellEndpoint := screenA130300Rows10944_10976++screenA130300Rows10976_11008
theorem screenA130300Block10944_11008 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10944 screenA130300Boundary11008 screenA130300Rows10944_11008 :=
  screenA130300Block10944_10976.append screenA130300Block10976_11008

def screenA130300Rows10880_11008 : List CellEndpoint := screenA130300Rows10880_10944++screenA130300Rows10944_11008
theorem screenA130300Block10880_11008 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10880 screenA130300Boundary11008 screenA130300Rows10880_11008 :=
  screenA130300Block10880_10944.append screenA130300Block10944_11008

def screenA130300Rows10752_11008 : List CellEndpoint := screenA130300Rows10752_10880++screenA130300Rows10880_11008
theorem screenA130300Block10752_11008 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10752 screenA130300Boundary11008 screenA130300Rows10752_11008 :=
  screenA130300Block10752_10880.append screenA130300Block10880_11008

def screenA130300Rows11008_11072 : List CellEndpoint := screenA130300Rows11008_11040++screenA130300Rows11040_11072
theorem screenA130300Block11008_11072 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11008 screenA130300Boundary11072 screenA130300Rows11008_11072 :=
  screenA130300Block11008_11040.append screenA130300Block11040_11072

def screenA130300Rows11072_11136 : List CellEndpoint := screenA130300Rows11072_11104++screenA130300Rows11104_11136
theorem screenA130300Block11072_11136 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11072 screenA130300Boundary11136 screenA130300Rows11072_11136 :=
  screenA130300Block11072_11104.append screenA130300Block11104_11136

def screenA130300Rows11008_11136 : List CellEndpoint := screenA130300Rows11008_11072++screenA130300Rows11072_11136
theorem screenA130300Block11008_11136 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11008 screenA130300Boundary11136 screenA130300Rows11008_11136 :=
  screenA130300Block11008_11072.append screenA130300Block11072_11136

def screenA130300Rows11136_11200 : List CellEndpoint := screenA130300Rows11136_11168++screenA130300Rows11168_11200
theorem screenA130300Block11136_11200 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11136 screenA130300Boundary11200 screenA130300Rows11136_11200 :=
  screenA130300Block11136_11168.append screenA130300Block11168_11200

def screenA130300Rows11200_11264 : List CellEndpoint := screenA130300Rows11200_11232++screenA130300Rows11232_11264
theorem screenA130300Block11200_11264 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11200 screenA130300Boundary11264 screenA130300Rows11200_11264 :=
  screenA130300Block11200_11232.append screenA130300Block11232_11264

def screenA130300Rows11136_11264 : List CellEndpoint := screenA130300Rows11136_11200++screenA130300Rows11200_11264
theorem screenA130300Block11136_11264 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11136 screenA130300Boundary11264 screenA130300Rows11136_11264 :=
  screenA130300Block11136_11200.append screenA130300Block11200_11264

def screenA130300Rows11008_11264 : List CellEndpoint := screenA130300Rows11008_11136++screenA130300Rows11136_11264
theorem screenA130300Block11008_11264 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11008 screenA130300Boundary11264 screenA130300Rows11008_11264 :=
  screenA130300Block11008_11136.append screenA130300Block11136_11264

def screenA130300Rows10752_11264 : List CellEndpoint := screenA130300Rows10752_11008++screenA130300Rows11008_11264
theorem screenA130300Block10752_11264 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10752 screenA130300Boundary11264 screenA130300Rows10752_11264 :=
  screenA130300Block10752_11008.append screenA130300Block11008_11264

end V8.RealModel.ScreenGrid
