import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows11776_11808 : List CellEndpoint := [
  ⟨3223831,3532680⟩,
  ⟨3223780,3532635⟩,
  ⟨3223729,3532590⟩,
  ⟨3223679,3532545⟩,
  ⟨3223628,3532500⟩,
  ⟨3223578,3532455⟩,
  ⟨3223527,3532411⟩,
  ⟨3223476,3532366⟩,
  ⟨3223426,3532321⟩,
  ⟨3223375,3532276⟩,
  ⟨3223325,3532231⟩,
  ⟨3223274,3532186⟩,
  ⟨3223223,3532141⟩,
  ⟨3223173,3532096⟩,
  ⟨3223122,3532052⟩,
  ⟨3223072,3532007⟩,
  ⟨3223021,3531962⟩,
  ⟨3222971,3531917⟩,
  ⟨3222920,3531872⟩,
  ⟨3222869,3531827⟩,
  ⟨3222819,3531783⟩,
  ⟨3222768,3531738⟩,
  ⟨3222718,3531693⟩,
  ⟨3222667,3531648⟩,
  ⟨3222617,3531603⟩,
  ⟨3222566,3531558⟩,
  ⟨3222516,3531514⟩,
  ⟨3222465,3531469⟩,
  ⟨3222414,3531424⟩,
  ⟨3222364,3531379⟩,
  ⟨3222313,3531334⟩,
  ⟨3222263,3531290⟩
]

theorem screenA121100Block11776_11808 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11776 screenA121100Boundary11808 screenA121100Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11776 screenA121100Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11808_11840 : List CellEndpoint := [
  ⟨3222212,3531245⟩,
  ⟨3222162,3531200⟩,
  ⟨3222111,3531155⟩,
  ⟨3222061,3531110⟩,
  ⟨3222010,3531066⟩,
  ⟨3221960,3531021⟩,
  ⟨3221909,3530976⟩,
  ⟨3221859,3530931⟩,
  ⟨3221808,3530886⟩,
  ⟨3221758,3530842⟩,
  ⟨3221707,3530797⟩,
  ⟨3221657,3530752⟩,
  ⟨3221606,3530707⟩,
  ⟨3221556,3530663⟩,
  ⟨3221505,3530618⟩,
  ⟨3221455,3530573⟩,
  ⟨3221404,3530528⟩,
  ⟨3221354,3530484⟩,
  ⟨3221303,3530439⟩,
  ⟨3221253,3530394⟩,
  ⟨3221202,3530349⟩,
  ⟨3221152,3530305⟩,
  ⟨3221101,3530260⟩,
  ⟨3221051,3530215⟩,
  ⟨3221001,3530171⟩,
  ⟨3220950,3530126⟩,
  ⟨3220900,3530081⟩,
  ⟨3220849,3530036⟩,
  ⟨3220799,3529992⟩,
  ⟨3220748,3529947⟩,
  ⟨3220698,3529902⟩,
  ⟨3220647,3529858⟩
]

theorem screenA121100Block11808_11840 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11808 screenA121100Boundary11840 screenA121100Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11808 screenA121100Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11840_11872 : List CellEndpoint := [
  ⟨3220597,3529813⟩,
  ⟨3220547,3529768⟩,
  ⟨3220496,3529723⟩,
  ⟨3220446,3529679⟩,
  ⟨3220395,3529634⟩,
  ⟨3220345,3529589⟩,
  ⟨3220294,3529545⟩,
  ⟨3220244,3529500⟩,
  ⟨3220194,3529455⟩,
  ⟨3220143,3529411⟩,
  ⟨3220093,3529366⟩,
  ⟨3220042,3529321⟩,
  ⟨3219992,3529277⟩,
  ⟨3219942,3529232⟩,
  ⟨3219891,3529187⟩,
  ⟨3219841,3529143⟩,
  ⟨3219791,3529098⟩,
  ⟨3219740,3529054⟩,
  ⟨3219690,3529009⟩,
  ⟨3219639,3528964⟩,
  ⟨3219589,3528920⟩,
  ⟨3219539,3528875⟩,
  ⟨3219488,3528830⟩,
  ⟨3219438,3528786⟩,
  ⟨3219388,3528741⟩,
  ⟨3219337,3528697⟩,
  ⟨3219287,3528652⟩,
  ⟨3219237,3528607⟩,
  ⟨3219186,3528563⟩,
  ⟨3219136,3528518⟩,
  ⟨3219086,3528474⟩,
  ⟨3219035,3528429⟩
]

theorem screenA121100Block11840_11872 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11840 screenA121100Boundary11872 screenA121100Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11840 screenA121100Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11872_11904 : List CellEndpoint := [
  ⟨3218985,3528384⟩,
  ⟨3218935,3528340⟩,
  ⟨3218884,3528295⟩,
  ⟨3218834,3528251⟩,
  ⟨3218784,3528206⟩,
  ⟨3218733,3528161⟩,
  ⟨3218683,3528117⟩,
  ⟨3218633,3528072⟩,
  ⟨3218582,3528028⟩,
  ⟨3218532,3527983⟩,
  ⟨3218482,3527939⟩,
  ⟨3218432,3527894⟩,
  ⟨3218381,3527850⟩,
  ⟨3218331,3527805⟩,
  ⟨3218281,3527760⟩,
  ⟨3218230,3527716⟩,
  ⟨3218180,3527671⟩,
  ⟨3218130,3527627⟩,
  ⟨3218080,3527582⟩,
  ⟨3218029,3527538⟩,
  ⟨3217979,3527493⟩,
  ⟨3217929,3527449⟩,
  ⟨3217879,3527404⟩,
  ⟨3217828,3527360⟩,
  ⟨3217778,3527315⟩,
  ⟨3217728,3527271⟩,
  ⟨3217678,3527226⟩,
  ⟨3217627,3527182⟩,
  ⟨3217577,3527137⟩,
  ⟨3217527,3527093⟩,
  ⟨3217477,3527048⟩,
  ⟨3217427,3527004⟩
]

theorem screenA121100Block11872_11904 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11872 screenA121100Boundary11904 screenA121100Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11872 screenA121100Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11904_11936 : List CellEndpoint := [
  ⟨3217376,3526959⟩,
  ⟨3217326,3526915⟩,
  ⟨3217276,3526870⟩,
  ⟨3217226,3526826⟩,
  ⟨3217175,3526781⟩,
  ⟨3217125,3526737⟩,
  ⟨3217075,3526692⟩,
  ⟨3217025,3526648⟩,
  ⟨3216975,3526603⟩,
  ⟨3216924,3526559⟩,
  ⟨3216874,3526514⟩,
  ⟨3216824,3526470⟩,
  ⟨3216774,3526426⟩,
  ⟨3216724,3526381⟩,
  ⟨3216673,3526337⟩,
  ⟨3216623,3526292⟩,
  ⟨3216573,3526248⟩,
  ⟨3216523,3526203⟩,
  ⟨3216473,3526159⟩,
  ⟨3216423,3526115⟩,
  ⟨3216372,3526070⟩,
  ⟨3216322,3526026⟩,
  ⟨3216272,3525981⟩,
  ⟨3216222,3525937⟩,
  ⟨3216172,3525892⟩,
  ⟨3216122,3525848⟩,
  ⟨3216072,3525804⟩,
  ⟨3216021,3525759⟩,
  ⟨3215971,3525715⟩,
  ⟨3215921,3525670⟩,
  ⟨3215871,3525626⟩,
  ⟨3215821,3525582⟩
]

theorem screenA121100Block11904_11936 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11904 screenA121100Boundary11936 screenA121100Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11904 screenA121100Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11936_11968 : List CellEndpoint := [
  ⟨3215771,3525537⟩,
  ⟨3215721,3525493⟩,
  ⟨3215671,3525449⟩,
  ⟨3215620,3525404⟩,
  ⟨3215570,3525360⟩,
  ⟨3215520,3525315⟩,
  ⟨3215470,3525271⟩,
  ⟨3215420,3525227⟩,
  ⟨3215370,3525182⟩,
  ⟨3215320,3525138⟩,
  ⟨3215270,3525094⟩,
  ⟨3215220,3525049⟩,
  ⟨3215169,3525005⟩,
  ⟨3215119,3524961⟩,
  ⟨3215069,3524916⟩,
  ⟨3215019,3524872⟩,
  ⟨3214969,3524828⟩,
  ⟨3214919,3524783⟩,
  ⟨3214869,3524739⟩,
  ⟨3214819,3524695⟩,
  ⟨3214769,3524650⟩,
  ⟨3214719,3524606⟩,
  ⟨3214669,3524562⟩,
  ⟨3214619,3524517⟩,
  ⟨3214569,3524473⟩,
  ⟨3214519,3524429⟩,
  ⟨3214468,3524384⟩,
  ⟨3214418,3524340⟩,
  ⟨3214368,3524296⟩,
  ⟨3214318,3524252⟩,
  ⟨3214268,3524207⟩,
  ⟨3214218,3524163⟩
]

theorem screenA121100Block11936_11968 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11936 screenA121100Boundary11968 screenA121100Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11936 screenA121100Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11968_12000 : List CellEndpoint := [
  ⟨3214168,3524119⟩,
  ⟨3214118,3524074⟩,
  ⟨3214068,3524030⟩,
  ⟨3214018,3523986⟩,
  ⟨3213968,3523942⟩,
  ⟨3213918,3523897⟩,
  ⟨3213868,3523853⟩,
  ⟨3213818,3523809⟩,
  ⟨3213768,3523765⟩,
  ⟨3213718,3523720⟩,
  ⟨3213668,3523676⟩,
  ⟨3213618,3523632⟩,
  ⟨3213568,3523588⟩,
  ⟨3213518,3523543⟩,
  ⟨3213468,3523499⟩,
  ⟨3213418,3523455⟩,
  ⟨3213368,3523411⟩,
  ⟨3213318,3523367⟩,
  ⟨3213268,3523322⟩,
  ⟨3213218,3523278⟩,
  ⟨3213168,3523234⟩,
  ⟨3213118,3523190⟩,
  ⟨3213068,3523145⟩,
  ⟨3213019,3523101⟩,
  ⟨3212969,3523057⟩,
  ⟨3212919,3523013⟩,
  ⟨3212869,3522969⟩,
  ⟨3212819,3522924⟩,
  ⟨3212769,3522880⟩,
  ⟨3212719,3522836⟩,
  ⟨3212669,3522792⟩,
  ⟨3212619,3522748⟩
]

theorem screenA121100Block11968_12000 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11968 screenA121100Boundary12000 screenA121100Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11968 screenA121100Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12000_12032 : List CellEndpoint := [
  ⟨3212569,3522704⟩,
  ⟨3212519,3522659⟩,
  ⟨3212469,3522615⟩,
  ⟨3212419,3522571⟩,
  ⟨3212369,3522527⟩,
  ⟨3212320,3522483⟩,
  ⟨3212270,3522439⟩,
  ⟨3212220,3522394⟩,
  ⟨3212170,3522350⟩,
  ⟨3212120,3522306⟩,
  ⟨3212070,3522262⟩,
  ⟨3212020,3522218⟩,
  ⟨3211970,3522174⟩,
  ⟨3211920,3522129⟩,
  ⟨3211871,3522085⟩,
  ⟨3211821,3522041⟩,
  ⟨3211771,3521997⟩,
  ⟨3211721,3521953⟩,
  ⟨3211671,3521909⟩,
  ⟨3211621,3521865⟩,
  ⟨3211571,3521821⟩,
  ⟨3211521,3521777⟩,
  ⟨3211472,3521732⟩,
  ⟨3211422,3521688⟩,
  ⟨3211372,3521644⟩,
  ⟨3211322,3521600⟩,
  ⟨3211272,3521556⟩,
  ⟨3211222,3521512⟩,
  ⟨3211172,3521468⟩,
  ⟨3211123,3521424⟩,
  ⟨3211073,3521380⟩,
  ⟨3211023,3521336⟩
]

theorem screenA121100Block12000_12032 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12000 screenA121100Boundary12032 screenA121100Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12000 screenA121100Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12032_12064 : List CellEndpoint := [
  ⟨3210973,3521292⟩,
  ⟨3210923,3521247⟩,
  ⟨3210874,3521203⟩,
  ⟨3210824,3521159⟩,
  ⟨3210774,3521115⟩,
  ⟨3210724,3521071⟩,
  ⟨3210674,3521027⟩,
  ⟨3210624,3520983⟩,
  ⟨3210575,3520939⟩,
  ⟨3210525,3520895⟩,
  ⟨3210475,3520851⟩,
  ⟨3210425,3520807⟩,
  ⟨3210375,3520763⟩,
  ⟨3210326,3520719⟩,
  ⟨3210276,3520675⟩,
  ⟨3210226,3520631⟩,
  ⟨3210176,3520587⟩,
  ⟨3210127,3520543⟩,
  ⟨3210077,3520499⟩,
  ⟨3210027,3520455⟩,
  ⟨3209977,3520411⟩,
  ⟨3209928,3520367⟩,
  ⟨3209878,3520323⟩,
  ⟨3209828,3520279⟩,
  ⟨3209778,3520235⟩,
  ⟨3209729,3520191⟩,
  ⟨3209679,3520147⟩,
  ⟨3209629,3520103⟩,
  ⟨3209579,3520059⟩,
  ⟨3209530,3520015⟩,
  ⟨3209480,3519971⟩,
  ⟨3209430,3519927⟩
]

theorem screenA121100Block12032_12064 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12032 screenA121100Boundary12064 screenA121100Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12032 screenA121100Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12064_12096 : List CellEndpoint := [
  ⟨3209380,3519883⟩,
  ⟨3209331,3519839⟩,
  ⟨3209281,3519795⟩,
  ⟨3209231,3519751⟩,
  ⟨3209181,3519707⟩,
  ⟨3209132,3519663⟩,
  ⟨3209082,3519619⟩,
  ⟨3209032,3519575⟩,
  ⟨3208983,3519531⟩,
  ⟨3208933,3519487⟩,
  ⟨3208883,3519443⟩,
  ⟨3208833,3519399⟩,
  ⟨3208784,3519355⟩,
  ⟨3208734,3519311⟩,
  ⟨3208684,3519267⟩,
  ⟨3208635,3519224⟩,
  ⟨3208585,3519180⟩,
  ⟨3208535,3519136⟩,
  ⟨3208486,3519092⟩,
  ⟨3208436,3519048⟩,
  ⟨3208386,3519004⟩,
  ⟨3208337,3518960⟩,
  ⟨3208287,3518916⟩,
  ⟨3208237,3518872⟩,
  ⟨3208188,3518828⟩,
  ⟨3208138,3518784⟩,
  ⟨3208088,3518741⟩,
  ⟨3208039,3518697⟩,
  ⟨3207989,3518653⟩,
  ⟨3207939,3518609⟩,
  ⟨3207890,3518565⟩,
  ⟨3207840,3518521⟩
]

theorem screenA121100Block12064_12096 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12064 screenA121100Boundary12096 screenA121100Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12064 screenA121100Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12096_12128 : List CellEndpoint := [
  ⟨3207791,3518477⟩,
  ⟨3207741,3518433⟩,
  ⟨3207691,3518390⟩,
  ⟨3207642,3518346⟩,
  ⟨3207592,3518302⟩,
  ⟨3207542,3518258⟩,
  ⟨3207493,3518214⟩,
  ⟨3207443,3518170⟩,
  ⟨3207394,3518126⟩,
  ⟨3207344,3518083⟩,
  ⟨3207294,3518039⟩,
  ⟨3207245,3517995⟩,
  ⟨3207195,3517951⟩,
  ⟨3207146,3517907⟩,
  ⟨3207096,3517863⟩,
  ⟨3207046,3517820⟩,
  ⟨3206997,3517776⟩,
  ⟨3206947,3517732⟩,
  ⟨3206898,3517688⟩,
  ⟨3206848,3517644⟩,
  ⟨3206799,3517600⟩,
  ⟨3206749,3517557⟩,
  ⟨3206699,3517513⟩,
  ⟨3206650,3517469⟩,
  ⟨3206600,3517425⟩,
  ⟨3206551,3517381⟩,
  ⟨3206501,3517338⟩,
  ⟨3206452,3517294⟩,
  ⟨3206402,3517250⟩,
  ⟨3206353,3517206⟩,
  ⟨3206303,3517163⟩,
  ⟨3206253,3517119⟩
]

theorem screenA121100Block12096_12128 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12096 screenA121100Boundary12128 screenA121100Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12096 screenA121100Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12128_12160 : List CellEndpoint := [
  ⟨3206204,3517075⟩,
  ⟨3206154,3517031⟩,
  ⟨3206105,3516987⟩,
  ⟨3206055,3516944⟩,
  ⟨3206006,3516900⟩,
  ⟨3205956,3516856⟩,
  ⟨3205907,3516812⟩,
  ⟨3205857,3516769⟩,
  ⟨3205808,3516725⟩,
  ⟨3205758,3516681⟩,
  ⟨3205709,3516637⟩,
  ⟨3205659,3516594⟩,
  ⟨3205610,3516550⟩,
  ⟨3205560,3516506⟩,
  ⟨3205511,3516462⟩,
  ⟨3205461,3516419⟩,
  ⟨3205412,3516375⟩,
  ⟨3205362,3516331⟩,
  ⟨3205313,3516288⟩,
  ⟨3205263,3516244⟩,
  ⟨3205214,3516200⟩,
  ⟨3205164,3516156⟩,
  ⟨3205115,3516113⟩,
  ⟨3205065,3516069⟩,
  ⟨3205016,3516025⟩,
  ⟨3204966,3515982⟩,
  ⟨3204917,3515938⟩,
  ⟨3204868,3515894⟩,
  ⟨3204818,3515851⟩,
  ⟨3204769,3515807⟩,
  ⟨3204719,3515763⟩,
  ⟨3204670,3515720⟩
]

theorem screenA121100Block12128_12160 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12128 screenA121100Boundary12160 screenA121100Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12128 screenA121100Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12160_12192 : List CellEndpoint := [
  ⟨3204620,3515676⟩,
  ⟨3204571,3515632⟩,
  ⟨3204521,3515589⟩,
  ⟨3204472,3515545⟩,
  ⟨3204423,3515501⟩,
  ⟨3204373,3515458⟩,
  ⟨3204324,3515414⟩,
  ⟨3204274,3515370⟩,
  ⟨3204225,3515327⟩,
  ⟨3204176,3515283⟩,
  ⟨3204126,3515239⟩,
  ⟨3204077,3515196⟩,
  ⟨3204027,3515152⟩,
  ⟨3203978,3515108⟩,
  ⟨3203929,3515065⟩,
  ⟨3203879,3515021⟩,
  ⟨3203830,3514978⟩,
  ⟨3203780,3514934⟩,
  ⟨3203731,3514890⟩,
  ⟨3203682,3514847⟩,
  ⟨3203632,3514803⟩,
  ⟨3203583,3514760⟩,
  ⟨3203534,3514716⟩,
  ⟨3203484,3514672⟩,
  ⟨3203435,3514629⟩,
  ⟨3203385,3514585⟩,
  ⟨3203336,3514542⟩,
  ⟨3203287,3514498⟩,
  ⟨3203237,3514454⟩,
  ⟨3203188,3514411⟩,
  ⟨3203139,3514367⟩,
  ⟨3203089,3514324⟩
]

theorem screenA121100Block12160_12192 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12160 screenA121100Boundary12192 screenA121100Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12160 screenA121100Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12192_12224 : List CellEndpoint := [
  ⟨3203040,3514280⟩,
  ⟨3202991,3514236⟩,
  ⟨3202941,3514193⟩,
  ⟨3202892,3514149⟩,
  ⟨3202843,3514106⟩,
  ⟨3202793,3514062⟩,
  ⟨3202744,3514019⟩,
  ⟨3202695,3513975⟩,
  ⟨3202645,3513932⟩,
  ⟨3202596,3513888⟩,
  ⟨3202547,3513844⟩,
  ⟨3202497,3513801⟩,
  ⟨3202448,3513757⟩,
  ⟨3202399,3513714⟩,
  ⟨3202350,3513670⟩,
  ⟨3202300,3513627⟩,
  ⟨3202251,3513583⟩,
  ⟨3202202,3513540⟩,
  ⟨3202152,3513496⟩,
  ⟨3202103,3513453⟩,
  ⟨3202054,3513409⟩,
  ⟨3202005,3513366⟩,
  ⟨3201955,3513322⟩,
  ⟨3201906,3513279⟩,
  ⟨3201857,3513235⟩,
  ⟨3201807,3513192⟩,
  ⟨3201758,3513148⟩,
  ⟨3201709,3513105⟩,
  ⟨3201660,3513061⟩,
  ⟨3201610,3513018⟩,
  ⟨3201561,3512974⟩,
  ⟨3201512,3512931⟩
]

theorem screenA121100Block12192_12224 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12192 screenA121100Boundary12224 screenA121100Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12192 screenA121100Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12224_12256 : List CellEndpoint := [
  ⟨3201463,3512887⟩,
  ⟨3201413,3512844⟩,
  ⟨3201364,3512800⟩,
  ⟨3201315,3512757⟩,
  ⟨3201266,3512713⟩,
  ⟨3201216,3512670⟩,
  ⟨3201167,3512627⟩,
  ⟨3201118,3512583⟩,
  ⟨3201069,3512540⟩,
  ⟨3201020,3512496⟩,
  ⟨3200970,3512453⟩,
  ⟨3200921,3512409⟩,
  ⟨3200872,3512366⟩,
  ⟨3200823,3512322⟩,
  ⟨3200773,3512279⟩,
  ⟨3200724,3512236⟩,
  ⟨3200675,3512192⟩,
  ⟨3200626,3512149⟩,
  ⟨3200577,3512105⟩,
  ⟨3200527,3512062⟩,
  ⟨3200478,3512018⟩,
  ⟨3200429,3511975⟩,
  ⟨3200380,3511932⟩,
  ⟨3200331,3511888⟩,
  ⟨3200282,3511845⟩,
  ⟨3200232,3511801⟩,
  ⟨3200183,3511758⟩,
  ⟨3200134,3511715⟩,
  ⟨3200085,3511671⟩,
  ⟨3200036,3511628⟩,
  ⟨3199987,3511585⟩,
  ⟨3199937,3511541⟩
]

theorem screenA121100Block12224_12256 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12224 screenA121100Boundary12256 screenA121100Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12224 screenA121100Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows12256_12288 : List CellEndpoint := [
  ⟨3199888,3511498⟩,
  ⟨3199839,3511454⟩,
  ⟨3199790,3511411⟩,
  ⟨3199741,3511368⟩,
  ⟨3199692,3511324⟩,
  ⟨3199643,3511281⟩,
  ⟨3199593,3511238⟩,
  ⟨3199544,3511194⟩,
  ⟨3199495,3511151⟩,
  ⟨3199446,3511107⟩,
  ⟨3199397,3511064⟩,
  ⟨3199348,3511021⟩,
  ⟨3199299,3510977⟩,
  ⟨3199250,3510934⟩,
  ⟨3199200,3510891⟩,
  ⟨3199151,3510847⟩,
  ⟨3199102,3510804⟩,
  ⟨3199053,3510761⟩,
  ⟨3199004,3510717⟩,
  ⟨3198955,3510674⟩,
  ⟨3198906,3510631⟩,
  ⟨3198857,3510588⟩,
  ⟨3198808,3510544⟩,
  ⟨3198759,3510501⟩,
  ⟨3198709,3510458⟩,
  ⟨3198660,3510414⟩,
  ⟨3198611,3510371⟩,
  ⟨3198562,3510328⟩,
  ⟨3198513,3510284⟩,
  ⟨3198464,3510241⟩,
  ⟨3198415,3510198⟩,
  ⟨3198366,3510155⟩
]

theorem screenA121100Block12256_12288 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12256 screenA121100Boundary12288 screenA121100Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 12256 screenA121100Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11776_11840 : List CellEndpoint := screenA121100Rows11776_11808++screenA121100Rows11808_11840
theorem screenA121100Block11776_11840 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11776 screenA121100Boundary11840 screenA121100Rows11776_11840 :=
  screenA121100Block11776_11808.append screenA121100Block11808_11840

def screenA121100Rows11840_11904 : List CellEndpoint := screenA121100Rows11840_11872++screenA121100Rows11872_11904
theorem screenA121100Block11840_11904 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11840 screenA121100Boundary11904 screenA121100Rows11840_11904 :=
  screenA121100Block11840_11872.append screenA121100Block11872_11904

def screenA121100Rows11776_11904 : List CellEndpoint := screenA121100Rows11776_11840++screenA121100Rows11840_11904
theorem screenA121100Block11776_11904 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11776 screenA121100Boundary11904 screenA121100Rows11776_11904 :=
  screenA121100Block11776_11840.append screenA121100Block11840_11904

def screenA121100Rows11904_11968 : List CellEndpoint := screenA121100Rows11904_11936++screenA121100Rows11936_11968
theorem screenA121100Block11904_11968 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11904 screenA121100Boundary11968 screenA121100Rows11904_11968 :=
  screenA121100Block11904_11936.append screenA121100Block11936_11968

def screenA121100Rows11968_12032 : List CellEndpoint := screenA121100Rows11968_12000++screenA121100Rows12000_12032
theorem screenA121100Block11968_12032 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11968 screenA121100Boundary12032 screenA121100Rows11968_12032 :=
  screenA121100Block11968_12000.append screenA121100Block12000_12032

def screenA121100Rows11904_12032 : List CellEndpoint := screenA121100Rows11904_11968++screenA121100Rows11968_12032
theorem screenA121100Block11904_12032 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11904 screenA121100Boundary12032 screenA121100Rows11904_12032 :=
  screenA121100Block11904_11968.append screenA121100Block11968_12032

def screenA121100Rows11776_12032 : List CellEndpoint := screenA121100Rows11776_11904++screenA121100Rows11904_12032
theorem screenA121100Block11776_12032 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11776 screenA121100Boundary12032 screenA121100Rows11776_12032 :=
  screenA121100Block11776_11904.append screenA121100Block11904_12032

def screenA121100Rows12032_12096 : List CellEndpoint := screenA121100Rows12032_12064++screenA121100Rows12064_12096
theorem screenA121100Block12032_12096 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12032 screenA121100Boundary12096 screenA121100Rows12032_12096 :=
  screenA121100Block12032_12064.append screenA121100Block12064_12096

def screenA121100Rows12096_12160 : List CellEndpoint := screenA121100Rows12096_12128++screenA121100Rows12128_12160
theorem screenA121100Block12096_12160 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12096 screenA121100Boundary12160 screenA121100Rows12096_12160 :=
  screenA121100Block12096_12128.append screenA121100Block12128_12160

def screenA121100Rows12032_12160 : List CellEndpoint := screenA121100Rows12032_12096++screenA121100Rows12096_12160
theorem screenA121100Block12032_12160 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12032 screenA121100Boundary12160 screenA121100Rows12032_12160 :=
  screenA121100Block12032_12096.append screenA121100Block12096_12160

def screenA121100Rows12160_12224 : List CellEndpoint := screenA121100Rows12160_12192++screenA121100Rows12192_12224
theorem screenA121100Block12160_12224 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12160 screenA121100Boundary12224 screenA121100Rows12160_12224 :=
  screenA121100Block12160_12192.append screenA121100Block12192_12224

def screenA121100Rows12224_12288 : List CellEndpoint := screenA121100Rows12224_12256++screenA121100Rows12256_12288
theorem screenA121100Block12224_12288 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12224 screenA121100Boundary12288 screenA121100Rows12224_12288 :=
  screenA121100Block12224_12256.append screenA121100Block12256_12288

def screenA121100Rows12160_12288 : List CellEndpoint := screenA121100Rows12160_12224++screenA121100Rows12224_12288
theorem screenA121100Block12160_12288 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12160 screenA121100Boundary12288 screenA121100Rows12160_12288 :=
  screenA121100Block12160_12224.append screenA121100Block12224_12288

def screenA121100Rows12032_12288 : List CellEndpoint := screenA121100Rows12032_12160++screenA121100Rows12160_12288
theorem screenA121100Block12032_12288 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12032 screenA121100Boundary12288 screenA121100Rows12032_12288 :=
  screenA121100Block12032_12160.append screenA121100Block12160_12288

def screenA121100Rows11776_12288 : List CellEndpoint := screenA121100Rows11776_12032++screenA121100Rows12032_12288
theorem screenA121100Block11776_12288 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11776 screenA121100Boundary12288 screenA121100Rows11776_12288 :=
  screenA121100Block11776_12032.append screenA121100Block12032_12288

end V8.RealModel.ScreenGrid
