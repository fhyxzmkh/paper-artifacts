import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows10752_10784 : List CellEndpoint := [
  ⟨3310501,3610205⟩,
  ⟨3310447,3610157⟩,
  ⟨3310394,3610109⟩,
  ⟨3310340,3610061⟩,
  ⟨3310287,3610013⟩,
  ⟨3310233,3609964⟩,
  ⟨3310180,3609916⟩,
  ⟨3310126,3609868⟩,
  ⟨3310073,3609820⟩,
  ⟨3310019,3609771⟩,
  ⟨3309966,3609723⟩,
  ⟨3309912,3609675⟩,
  ⟨3309859,3609627⟩,
  ⟨3309806,3609579⟩,
  ⟨3309752,3609530⟩,
  ⟨3309699,3609482⟩,
  ⟨3309645,3609434⟩,
  ⟨3309592,3609386⟩,
  ⟨3309538,3609338⟩,
  ⟨3309485,3609290⟩,
  ⟨3309431,3609241⟩,
  ⟨3309378,3609193⟩,
  ⟨3309325,3609145⟩,
  ⟨3309271,3609097⟩,
  ⟨3309218,3609049⟩,
  ⟨3309164,3609001⟩,
  ⟨3309111,3608952⟩,
  ⟨3309058,3608904⟩,
  ⟨3309004,3608856⟩,
  ⟨3308951,3608808⟩,
  ⟨3308897,3608760⟩,
  ⟨3308844,3608712⟩
]

theorem screenA135500Block10752_10784 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10752 screenA135500Boundary10784 screenA135500Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10752 screenA135500Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10784_10816 : List CellEndpoint := [
  ⟨3308791,3608664⟩,
  ⟨3308737,3608615⟩,
  ⟨3308684,3608567⟩,
  ⟨3308630,3608519⟩,
  ⟨3308577,3608471⟩,
  ⟨3308524,3608423⟩,
  ⟨3308470,3608375⟩,
  ⟨3308417,3608327⟩,
  ⟨3308364,3608279⟩,
  ⟨3308310,3608231⟩,
  ⟨3308257,3608183⟩,
  ⟨3308204,3608135⟩,
  ⟨3308150,3608086⟩,
  ⟨3308097,3608038⟩,
  ⟨3308044,3607990⟩,
  ⟨3307990,3607942⟩,
  ⟨3307937,3607894⟩,
  ⟨3307884,3607846⟩,
  ⟨3307830,3607798⟩,
  ⟨3307777,3607750⟩,
  ⟨3307724,3607702⟩,
  ⟨3307670,3607654⟩,
  ⟨3307617,3607606⟩,
  ⟨3307564,3607558⟩,
  ⟨3307511,3607510⟩,
  ⟨3307457,3607462⟩,
  ⟨3307404,3607414⟩,
  ⟨3307351,3607366⟩,
  ⟨3307297,3607318⟩,
  ⟨3307244,3607270⟩,
  ⟨3307191,3607222⟩,
  ⟨3307138,3607174⟩
]

theorem screenA135500Block10784_10816 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10784 screenA135500Boundary10816 screenA135500Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10784 screenA135500Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10816_10848 : List CellEndpoint := [
  ⟨3307084,3607126⟩,
  ⟨3307031,3607078⟩,
  ⟨3306978,3607030⟩,
  ⟨3306925,3606982⟩,
  ⟨3306871,3606934⟩,
  ⟨3306818,3606886⟩,
  ⟨3306765,3606838⟩,
  ⟨3306712,3606790⟩,
  ⟨3306659,3606742⟩,
  ⟨3306605,3606694⟩,
  ⟨3306552,3606646⟩,
  ⟨3306499,3606598⟩,
  ⟨3306446,3606550⟩,
  ⟨3306392,3606502⟩,
  ⟨3306339,3606454⟩,
  ⟨3306286,3606406⟩,
  ⟨3306233,3606358⟩,
  ⟨3306180,3606310⟩,
  ⟨3306126,3606262⟩,
  ⟨3306073,3606214⟩,
  ⟨3306020,3606167⟩,
  ⟨3305967,3606119⟩,
  ⟨3305914,3606071⟩,
  ⟨3305861,3606023⟩,
  ⟨3305807,3605975⟩,
  ⟨3305754,3605927⟩,
  ⟨3305701,3605879⟩,
  ⟨3305648,3605831⟩,
  ⟨3305595,3605783⟩,
  ⟨3305542,3605735⟩,
  ⟨3305489,3605688⟩,
  ⟨3305435,3605640⟩
]

theorem screenA135500Block10816_10848 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10816 screenA135500Boundary10848 screenA135500Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10816 screenA135500Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10848_10880 : List CellEndpoint := [
  ⟨3305382,3605592⟩,
  ⟨3305329,3605544⟩,
  ⟨3305276,3605496⟩,
  ⟨3305223,3605448⟩,
  ⟨3305170,3605400⟩,
  ⟨3305117,3605352⟩,
  ⟨3305064,3605305⟩,
  ⟨3305010,3605257⟩,
  ⟨3304957,3605209⟩,
  ⟨3304904,3605161⟩,
  ⟨3304851,3605113⟩,
  ⟨3304798,3605065⟩,
  ⟨3304745,3605018⟩,
  ⟨3304692,3604970⟩,
  ⟨3304639,3604922⟩,
  ⟨3304586,3604874⟩,
  ⟨3304533,3604826⟩,
  ⟨3304480,3604778⟩,
  ⟨3304427,3604731⟩,
  ⟨3304373,3604683⟩,
  ⟨3304320,3604635⟩,
  ⟨3304267,3604587⟩,
  ⟨3304214,3604540⟩,
  ⟨3304161,3604492⟩,
  ⟨3304108,3604444⟩,
  ⟨3304055,3604396⟩,
  ⟨3304002,3604348⟩,
  ⟨3303949,3604301⟩,
  ⟨3303896,3604253⟩,
  ⟨3303843,3604205⟩,
  ⟨3303790,3604157⟩,
  ⟨3303737,3604110⟩
]

theorem screenA135500Block10848_10880 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10848 screenA135500Boundary10880 screenA135500Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10848 screenA135500Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10880_10912 : List CellEndpoint := [
  ⟨3303684,3604062⟩,
  ⟨3303631,3604014⟩,
  ⟨3303578,3603966⟩,
  ⟨3303525,3603919⟩,
  ⟨3303472,3603871⟩,
  ⟨3303419,3603823⟩,
  ⟨3303366,3603775⟩,
  ⟨3303313,3603728⟩,
  ⟨3303260,3603680⟩,
  ⟨3303207,3603632⟩,
  ⟨3303154,3603584⟩,
  ⟨3303101,3603537⟩,
  ⟨3303048,3603489⟩,
  ⟨3302995,3603441⟩,
  ⟨3302942,3603394⟩,
  ⟨3302889,3603346⟩,
  ⟨3302836,3603298⟩,
  ⟨3302783,3603251⟩,
  ⟨3302730,3603203⟩,
  ⟨3302677,3603155⟩,
  ⟨3302624,3603108⟩,
  ⟨3302572,3603060⟩,
  ⟨3302519,3603012⟩,
  ⟨3302466,3602965⟩,
  ⟨3302413,3602917⟩,
  ⟨3302360,3602869⟩,
  ⟨3302307,3602822⟩,
  ⟨3302254,3602774⟩,
  ⟨3302201,3602726⟩,
  ⟨3302148,3602679⟩,
  ⟨3302095,3602631⟩,
  ⟨3302042,3602583⟩
]

theorem screenA135500Block10880_10912 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10880 screenA135500Boundary10912 screenA135500Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10880 screenA135500Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10912_10944 : List CellEndpoint := [
  ⟨3301989,3602536⟩,
  ⟨3301937,3602488⟩,
  ⟨3301884,3602440⟩,
  ⟨3301831,3602393⟩,
  ⟨3301778,3602345⟩,
  ⟨3301725,3602298⟩,
  ⟨3301672,3602250⟩,
  ⟨3301619,3602202⟩,
  ⟨3301566,3602155⟩,
  ⟨3301514,3602107⟩,
  ⟨3301461,3602060⟩,
  ⟨3301408,3602012⟩,
  ⟨3301355,3601964⟩,
  ⟨3301302,3601917⟩,
  ⟨3301249,3601869⟩,
  ⟨3301196,3601822⟩,
  ⟨3301144,3601774⟩,
  ⟨3301091,3601727⟩,
  ⟨3301038,3601679⟩,
  ⟨3300985,3601631⟩,
  ⟨3300932,3601584⟩,
  ⟨3300879,3601536⟩,
  ⟨3300827,3601489⟩,
  ⟨3300774,3601441⟩,
  ⟨3300721,3601394⟩,
  ⟨3300668,3601346⟩,
  ⟨3300615,3601299⟩,
  ⟨3300563,3601251⟩,
  ⟨3300510,3601204⟩,
  ⟨3300457,3601156⟩,
  ⟨3300404,3601109⟩,
  ⟨3300351,3601061⟩
]

theorem screenA135500Block10912_10944 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10912 screenA135500Boundary10944 screenA135500Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10912 screenA135500Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10944_10976 : List CellEndpoint := [
  ⟨3300299,3601014⟩,
  ⟨3300246,3600966⟩,
  ⟨3300193,3600919⟩,
  ⟨3300140,3600871⟩,
  ⟨3300088,3600824⟩,
  ⟨3300035,3600776⟩,
  ⟨3299982,3600729⟩,
  ⟨3299929,3600681⟩,
  ⟨3299877,3600634⟩,
  ⟨3299824,3600586⟩,
  ⟨3299771,3600539⟩,
  ⟨3299718,3600491⟩,
  ⟨3299666,3600444⟩,
  ⟨3299613,3600396⟩,
  ⟨3299560,3600349⟩,
  ⟨3299507,3600301⟩,
  ⟨3299455,3600254⟩,
  ⟨3299402,3600207⟩,
  ⟨3299349,3600159⟩,
  ⟨3299297,3600112⟩,
  ⟨3299244,3600064⟩,
  ⟨3299191,3600017⟩,
  ⟨3299139,3599969⟩,
  ⟨3299086,3599922⟩,
  ⟨3299033,3599874⟩,
  ⟨3298980,3599827⟩,
  ⟨3298928,3599780⟩,
  ⟨3298875,3599732⟩,
  ⟨3298822,3599685⟩,
  ⟨3298770,3599637⟩,
  ⟨3298717,3599590⟩,
  ⟨3298664,3599543⟩
]

theorem screenA135500Block10944_10976 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10944 screenA135500Boundary10976 screenA135500Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10944 screenA135500Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10976_11008 : List CellEndpoint := [
  ⟨3298612,3599495⟩,
  ⟨3298559,3599448⟩,
  ⟨3298506,3599401⟩,
  ⟨3298454,3599353⟩,
  ⟨3298401,3599306⟩,
  ⟨3298349,3599258⟩,
  ⟨3298296,3599211⟩,
  ⟨3298243,3599164⟩,
  ⟨3298191,3599116⟩,
  ⟨3298138,3599069⟩,
  ⟨3298085,3599022⟩,
  ⟨3298033,3598974⟩,
  ⟨3297980,3598927⟩,
  ⟨3297928,3598880⟩,
  ⟨3297875,3598832⟩,
  ⟨3297822,3598785⟩,
  ⟨3297770,3598738⟩,
  ⟨3297717,3598690⟩,
  ⟨3297665,3598643⟩,
  ⟨3297612,3598596⟩,
  ⟨3297559,3598548⟩,
  ⟨3297507,3598501⟩,
  ⟨3297454,3598454⟩,
  ⟨3297402,3598406⟩,
  ⟨3297349,3598359⟩,
  ⟨3297297,3598312⟩,
  ⟨3297244,3598265⟩,
  ⟨3297191,3598217⟩,
  ⟨3297139,3598170⟩,
  ⟨3297086,3598123⟩,
  ⟨3297034,3598075⟩,
  ⟨3296981,3598028⟩
]

theorem screenA135500Block10976_11008 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10976 screenA135500Boundary11008 screenA135500Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 10976 screenA135500Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11008_11040 : List CellEndpoint := [
  ⟨3296929,3597981⟩,
  ⟨3296876,3597934⟩,
  ⟨3296824,3597886⟩,
  ⟨3296771,3597839⟩,
  ⟨3296719,3597792⟩,
  ⟨3296666,3597745⟩,
  ⟨3296614,3597697⟩,
  ⟨3296561,3597650⟩,
  ⟨3296509,3597603⟩,
  ⟨3296456,3597556⟩,
  ⟨3296404,3597508⟩,
  ⟨3296351,3597461⟩,
  ⟨3296299,3597414⟩,
  ⟨3296246,3597367⟩,
  ⟨3296194,3597319⟩,
  ⟨3296141,3597272⟩,
  ⟨3296089,3597225⟩,
  ⟨3296036,3597178⟩,
  ⟨3295984,3597131⟩,
  ⟨3295931,3597083⟩,
  ⟨3295879,3597036⟩,
  ⟨3295826,3596989⟩,
  ⟨3295774,3596942⟩,
  ⟨3295721,3596895⟩,
  ⟨3295669,3596848⟩,
  ⟨3295616,3596800⟩,
  ⟨3295564,3596753⟩,
  ⟨3295511,3596706⟩,
  ⟨3295459,3596659⟩,
  ⟨3295407,3596612⟩,
  ⟨3295354,3596565⟩,
  ⟨3295302,3596517⟩
]

theorem screenA135500Block11008_11040 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11008 screenA135500Boundary11040 screenA135500Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11008 screenA135500Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11040_11072 : List CellEndpoint := [
  ⟨3295249,3596470⟩,
  ⟨3295197,3596423⟩,
  ⟨3295144,3596376⟩,
  ⟨3295092,3596329⟩,
  ⟨3295040,3596282⟩,
  ⟨3294987,3596235⟩,
  ⟨3294935,3596187⟩,
  ⟨3294882,3596140⟩,
  ⟨3294830,3596093⟩,
  ⟨3294778,3596046⟩,
  ⟨3294725,3595999⟩,
  ⟨3294673,3595952⟩,
  ⟨3294620,3595905⟩,
  ⟨3294568,3595858⟩,
  ⟨3294516,3595811⟩,
  ⟨3294463,3595763⟩,
  ⟨3294411,3595716⟩,
  ⟨3294358,3595669⟩,
  ⟨3294306,3595622⟩,
  ⟨3294254,3595575⟩,
  ⟨3294201,3595528⟩,
  ⟨3294149,3595481⟩,
  ⟨3294097,3595434⟩,
  ⟨3294044,3595387⟩,
  ⟨3293992,3595340⟩,
  ⟨3293940,3595293⟩,
  ⟨3293887,3595246⟩,
  ⟨3293835,3595199⟩,
  ⟨3293783,3595152⟩,
  ⟨3293730,3595105⟩,
  ⟨3293678,3595058⟩,
  ⟨3293626,3595010⟩
]

theorem screenA135500Block11040_11072 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11040 screenA135500Boundary11072 screenA135500Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11040 screenA135500Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11072_11104 : List CellEndpoint := [
  ⟨3293573,3594963⟩,
  ⟨3293521,3594916⟩,
  ⟨3293469,3594869⟩,
  ⟨3293417,3594822⟩,
  ⟨3293364,3594775⟩,
  ⟨3293312,3594728⟩,
  ⟨3293260,3594681⟩,
  ⟨3293207,3594634⟩,
  ⟨3293155,3594587⟩,
  ⟨3293103,3594540⟩,
  ⟨3293051,3594493⟩,
  ⟨3292998,3594446⟩,
  ⟨3292946,3594399⟩,
  ⟨3292894,3594352⟩,
  ⟨3292842,3594305⟩,
  ⟨3292789,3594258⟩,
  ⟨3292737,3594211⟩,
  ⟨3292685,3594165⟩,
  ⟨3292633,3594118⟩,
  ⟨3292580,3594071⟩,
  ⟨3292528,3594024⟩,
  ⟨3292476,3593977⟩,
  ⟨3292424,3593930⟩,
  ⟨3292371,3593883⟩,
  ⟨3292319,3593836⟩,
  ⟨3292267,3593789⟩,
  ⟨3292215,3593742⟩,
  ⟨3292163,3593695⟩,
  ⟨3292110,3593648⟩,
  ⟨3292058,3593601⟩,
  ⟨3292006,3593554⟩,
  ⟨3291954,3593507⟩
]

theorem screenA135500Block11072_11104 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11072 screenA135500Boundary11104 screenA135500Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11072 screenA135500Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11104_11136 : List CellEndpoint := [
  ⟨3291902,3593460⟩,
  ⟨3291849,3593414⟩,
  ⟨3291797,3593367⟩,
  ⟨3291745,3593320⟩,
  ⟨3291693,3593273⟩,
  ⟨3291641,3593226⟩,
  ⟨3291589,3593179⟩,
  ⟨3291536,3593132⟩,
  ⟨3291484,3593085⟩,
  ⟨3291432,3593038⟩,
  ⟨3291380,3592992⟩,
  ⟨3291328,3592945⟩,
  ⟨3291276,3592898⟩,
  ⟨3291223,3592851⟩,
  ⟨3291171,3592804⟩,
  ⟨3291119,3592757⟩,
  ⟨3291067,3592710⟩,
  ⟨3291015,3592664⟩,
  ⟨3290963,3592617⟩,
  ⟨3290911,3592570⟩,
  ⟨3290859,3592523⟩,
  ⟨3290806,3592476⟩,
  ⟨3290754,3592429⟩,
  ⟨3290702,3592383⟩,
  ⟨3290650,3592336⟩,
  ⟨3290598,3592289⟩,
  ⟨3290546,3592242⟩,
  ⟨3290494,3592195⟩,
  ⟨3290442,3592148⟩,
  ⟨3290390,3592102⟩,
  ⟨3290337,3592055⟩,
  ⟨3290285,3592008⟩
]

theorem screenA135500Block11104_11136 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11104 screenA135500Boundary11136 screenA135500Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11104 screenA135500Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11136_11168 : List CellEndpoint := [
  ⟨3290233,3591961⟩,
  ⟨3290181,3591914⟩,
  ⟨3290129,3591868⟩,
  ⟨3290077,3591821⟩,
  ⟨3290025,3591774⟩,
  ⟨3289973,3591727⟩,
  ⟨3289921,3591681⟩,
  ⟨3289869,3591634⟩,
  ⟨3289817,3591587⟩,
  ⟨3289765,3591540⟩,
  ⟨3289713,3591494⟩,
  ⟨3289661,3591447⟩,
  ⟨3289609,3591400⟩,
  ⟨3289557,3591353⟩,
  ⟨3289505,3591307⟩,
  ⟨3289453,3591260⟩,
  ⟨3289400,3591213⟩,
  ⟨3289348,3591166⟩,
  ⟨3289296,3591120⟩,
  ⟨3289244,3591073⟩,
  ⟨3289192,3591026⟩,
  ⟨3289140,3590979⟩,
  ⟨3289088,3590933⟩,
  ⟨3289036,3590886⟩,
  ⟨3288984,3590839⟩,
  ⟨3288932,3590793⟩,
  ⟨3288880,3590746⟩,
  ⟨3288828,3590699⟩,
  ⟨3288777,3590653⟩,
  ⟨3288725,3590606⟩,
  ⟨3288673,3590559⟩,
  ⟨3288621,3590512⟩
]

theorem screenA135500Block11136_11168 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11136 screenA135500Boundary11168 screenA135500Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11136 screenA135500Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11168_11200 : List CellEndpoint := [
  ⟨3288569,3590466⟩,
  ⟨3288517,3590419⟩,
  ⟨3288465,3590372⟩,
  ⟨3288413,3590326⟩,
  ⟨3288361,3590279⟩,
  ⟨3288309,3590232⟩,
  ⟨3288257,3590186⟩,
  ⟨3288205,3590139⟩,
  ⟨3288153,3590092⟩,
  ⟨3288101,3590046⟩,
  ⟨3288049,3589999⟩,
  ⟨3287997,3589953⟩,
  ⟨3287945,3589906⟩,
  ⟨3287893,3589859⟩,
  ⟨3287841,3589813⟩,
  ⟨3287790,3589766⟩,
  ⟨3287738,3589719⟩,
  ⟨3287686,3589673⟩,
  ⟨3287634,3589626⟩,
  ⟨3287582,3589580⟩,
  ⟨3287530,3589533⟩,
  ⟨3287478,3589486⟩,
  ⟨3287426,3589440⟩,
  ⟨3287374,3589393⟩,
  ⟨3287323,3589347⟩,
  ⟨3287271,3589300⟩,
  ⟨3287219,3589253⟩,
  ⟨3287167,3589207⟩,
  ⟨3287115,3589160⟩,
  ⟨3287063,3589114⟩,
  ⟨3287011,3589067⟩,
  ⟨3286959,3589021⟩
]

theorem screenA135500Block11168_11200 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11168 screenA135500Boundary11200 screenA135500Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11168 screenA135500Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11200_11232 : List CellEndpoint := [
  ⟨3286908,3588974⟩,
  ⟨3286856,3588927⟩,
  ⟨3286804,3588881⟩,
  ⟨3286752,3588834⟩,
  ⟨3286700,3588788⟩,
  ⟨3286648,3588741⟩,
  ⟨3286597,3588695⟩,
  ⟨3286545,3588648⟩,
  ⟨3286493,3588602⟩,
  ⟨3286441,3588555⟩,
  ⟨3286389,3588509⟩,
  ⟨3286337,3588462⟩,
  ⟨3286286,3588416⟩,
  ⟨3286234,3588369⟩,
  ⟨3286182,3588323⟩,
  ⟨3286130,3588276⟩,
  ⟨3286078,3588230⟩,
  ⟨3286027,3588183⟩,
  ⟨3285975,3588137⟩,
  ⟨3285923,3588090⟩,
  ⟨3285871,3588044⟩,
  ⟨3285820,3587997⟩,
  ⟨3285768,3587951⟩,
  ⟨3285716,3587904⟩,
  ⟨3285664,3587858⟩,
  ⟨3285612,3587811⟩,
  ⟨3285561,3587765⟩,
  ⟨3285509,3587718⟩,
  ⟨3285457,3587672⟩,
  ⟨3285405,3587625⟩,
  ⟨3285354,3587579⟩,
  ⟨3285302,3587532⟩
]

theorem screenA135500Block11200_11232 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11200 screenA135500Boundary11232 screenA135500Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11200 screenA135500Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows11232_11264 : List CellEndpoint := [
  ⟨3285250,3587486⟩,
  ⟨3285198,3587440⟩,
  ⟨3285147,3587393⟩,
  ⟨3285095,3587347⟩,
  ⟨3285043,3587300⟩,
  ⟨3284992,3587254⟩,
  ⟨3284940,3587207⟩,
  ⟨3284888,3587161⟩,
  ⟨3284836,3587115⟩,
  ⟨3284785,3587068⟩,
  ⟨3284733,3587022⟩,
  ⟨3284681,3586975⟩,
  ⟨3284630,3586929⟩,
  ⟨3284578,3586883⟩,
  ⟨3284526,3586836⟩,
  ⟨3284475,3586790⟩,
  ⟨3284423,3586743⟩,
  ⟨3284371,3586697⟩,
  ⟨3284319,3586651⟩,
  ⟨3284268,3586604⟩,
  ⟨3284216,3586558⟩,
  ⟨3284164,3586511⟩,
  ⟨3284113,3586465⟩,
  ⟨3284061,3586419⟩,
  ⟨3284009,3586372⟩,
  ⟨3283958,3586326⟩,
  ⟨3283906,3586280⟩,
  ⟨3283855,3586233⟩,
  ⟨3283803,3586187⟩,
  ⟨3283751,3586141⟩,
  ⟨3283700,3586094⟩,
  ⟨3283648,3586048⟩
]

theorem screenA135500Block11232_11264 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11232 screenA135500Boundary11264 screenA135500Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 11232 screenA135500Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows10752_10816 : List CellEndpoint := screenA135500Rows10752_10784++screenA135500Rows10784_10816
theorem screenA135500Block10752_10816 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10752 screenA135500Boundary10816 screenA135500Rows10752_10816 :=
  screenA135500Block10752_10784.append screenA135500Block10784_10816

def screenA135500Rows10816_10880 : List CellEndpoint := screenA135500Rows10816_10848++screenA135500Rows10848_10880
theorem screenA135500Block10816_10880 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10816 screenA135500Boundary10880 screenA135500Rows10816_10880 :=
  screenA135500Block10816_10848.append screenA135500Block10848_10880

def screenA135500Rows10752_10880 : List CellEndpoint := screenA135500Rows10752_10816++screenA135500Rows10816_10880
theorem screenA135500Block10752_10880 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10752 screenA135500Boundary10880 screenA135500Rows10752_10880 :=
  screenA135500Block10752_10816.append screenA135500Block10816_10880

def screenA135500Rows10880_10944 : List CellEndpoint := screenA135500Rows10880_10912++screenA135500Rows10912_10944
theorem screenA135500Block10880_10944 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10880 screenA135500Boundary10944 screenA135500Rows10880_10944 :=
  screenA135500Block10880_10912.append screenA135500Block10912_10944

def screenA135500Rows10944_11008 : List CellEndpoint := screenA135500Rows10944_10976++screenA135500Rows10976_11008
theorem screenA135500Block10944_11008 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10944 screenA135500Boundary11008 screenA135500Rows10944_11008 :=
  screenA135500Block10944_10976.append screenA135500Block10976_11008

def screenA135500Rows10880_11008 : List CellEndpoint := screenA135500Rows10880_10944++screenA135500Rows10944_11008
theorem screenA135500Block10880_11008 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10880 screenA135500Boundary11008 screenA135500Rows10880_11008 :=
  screenA135500Block10880_10944.append screenA135500Block10944_11008

def screenA135500Rows10752_11008 : List CellEndpoint := screenA135500Rows10752_10880++screenA135500Rows10880_11008
theorem screenA135500Block10752_11008 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10752 screenA135500Boundary11008 screenA135500Rows10752_11008 :=
  screenA135500Block10752_10880.append screenA135500Block10880_11008

def screenA135500Rows11008_11072 : List CellEndpoint := screenA135500Rows11008_11040++screenA135500Rows11040_11072
theorem screenA135500Block11008_11072 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11008 screenA135500Boundary11072 screenA135500Rows11008_11072 :=
  screenA135500Block11008_11040.append screenA135500Block11040_11072

def screenA135500Rows11072_11136 : List CellEndpoint := screenA135500Rows11072_11104++screenA135500Rows11104_11136
theorem screenA135500Block11072_11136 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11072 screenA135500Boundary11136 screenA135500Rows11072_11136 :=
  screenA135500Block11072_11104.append screenA135500Block11104_11136

def screenA135500Rows11008_11136 : List CellEndpoint := screenA135500Rows11008_11072++screenA135500Rows11072_11136
theorem screenA135500Block11008_11136 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11008 screenA135500Boundary11136 screenA135500Rows11008_11136 :=
  screenA135500Block11008_11072.append screenA135500Block11072_11136

def screenA135500Rows11136_11200 : List CellEndpoint := screenA135500Rows11136_11168++screenA135500Rows11168_11200
theorem screenA135500Block11136_11200 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11136 screenA135500Boundary11200 screenA135500Rows11136_11200 :=
  screenA135500Block11136_11168.append screenA135500Block11168_11200

def screenA135500Rows11200_11264 : List CellEndpoint := screenA135500Rows11200_11232++screenA135500Rows11232_11264
theorem screenA135500Block11200_11264 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11200 screenA135500Boundary11264 screenA135500Rows11200_11264 :=
  screenA135500Block11200_11232.append screenA135500Block11232_11264

def screenA135500Rows11136_11264 : List CellEndpoint := screenA135500Rows11136_11200++screenA135500Rows11200_11264
theorem screenA135500Block11136_11264 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11136 screenA135500Boundary11264 screenA135500Rows11136_11264 :=
  screenA135500Block11136_11200.append screenA135500Block11200_11264

def screenA135500Rows11008_11264 : List CellEndpoint := screenA135500Rows11008_11136++screenA135500Rows11136_11264
theorem screenA135500Block11008_11264 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11008 screenA135500Boundary11264 screenA135500Rows11008_11264 :=
  screenA135500Block11008_11136.append screenA135500Block11136_11264

def screenA135500Rows10752_11264 : List CellEndpoint := screenA135500Rows10752_11008++screenA135500Rows11008_11264
theorem screenA135500Block10752_11264 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10752 screenA135500Boundary11264 screenA135500Rows10752_11264 :=
  screenA135500Block10752_11008.append screenA135500Block11008_11264

end V8.RealModel.ScreenGrid
