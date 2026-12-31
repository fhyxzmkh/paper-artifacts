import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows13312_13344 : List CellEndpoint := [
  ⟨3322802,3624142⟩,
  ⟨3322759,3624103⟩,
  ⟨3322715,3624065⟩,
  ⟨3322671,3624026⟩,
  ⟨3322628,3623987⟩,
  ⟨3322584,3623948⟩,
  ⟨3322540,3623909⟩,
  ⟨3322497,3623870⟩,
  ⟨3322453,3623832⟩,
  ⟨3322410,3623793⟩,
  ⟨3322366,3623754⟩,
  ⟨3322322,3623715⟩,
  ⟨3322279,3623676⟩,
  ⟨3322235,3623638⟩,
  ⟨3322192,3623599⟩,
  ⟨3322148,3623560⟩,
  ⟨3322104,3623521⟩,
  ⟨3322061,3623482⟩,
  ⟨3322017,3623444⟩,
  ⟨3321974,3623405⟩,
  ⟨3321930,3623366⟩,
  ⟨3321886,3623327⟩,
  ⟨3321843,3623288⟩,
  ⟨3321799,3623250⟩,
  ⟨3321756,3623211⟩,
  ⟨3321712,3623172⟩,
  ⟨3321669,3623133⟩,
  ⟨3321625,3623095⟩,
  ⟨3321581,3623056⟩,
  ⟨3321538,3623017⟩,
  ⟨3321494,3622978⟩,
  ⟨3321451,3622940⟩
]

theorem screenA213700Block13312_13344 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13312 screenA213700Boundary13344 screenA213700Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13312 screenA213700Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13344_13376 : List CellEndpoint := [
  ⟨3321407,3622901⟩,
  ⟨3321364,3622862⟩,
  ⟨3321320,3622823⟩,
  ⟨3321277,3622785⟩,
  ⟨3321233,3622746⟩,
  ⟨3321189,3622707⟩,
  ⟨3321146,3622668⟩,
  ⟨3321102,3622630⟩,
  ⟨3321059,3622591⟩,
  ⟨3321015,3622552⟩,
  ⟨3320972,3622513⟩,
  ⟨3320928,3622475⟩,
  ⟨3320885,3622436⟩,
  ⟨3320841,3622397⟩,
  ⟨3320798,3622359⟩,
  ⟨3320754,3622320⟩,
  ⟨3320711,3622281⟩,
  ⟨3320667,3622242⟩,
  ⟨3320624,3622204⟩,
  ⟨3320580,3622165⟩,
  ⟨3320537,3622126⟩,
  ⟨3320493,3622088⟩,
  ⟨3320450,3622049⟩,
  ⟨3320406,3622010⟩,
  ⟨3320363,3621971⟩,
  ⟨3320319,3621933⟩,
  ⟨3320276,3621894⟩,
  ⟨3320232,3621855⟩,
  ⟨3320189,3621817⟩,
  ⟨3320145,3621778⟩,
  ⟨3320102,3621739⟩,
  ⟨3320058,3621701⟩
]

theorem screenA213700Block13344_13376 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13344 screenA213700Boundary13376 screenA213700Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13344 screenA213700Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13376_13408 : List CellEndpoint := [
  ⟨3320015,3621662⟩,
  ⟨3319971,3621623⟩,
  ⟨3319928,3621585⟩,
  ⟨3319884,3621546⟩,
  ⟨3319841,3621507⟩,
  ⟨3319797,3621469⟩,
  ⟨3319754,3621430⟩,
  ⟨3319710,3621391⟩,
  ⟨3319667,3621353⟩,
  ⟨3319624,3621314⟩,
  ⟨3319580,3621275⟩,
  ⟨3319537,3621237⟩,
  ⟨3319493,3621198⟩,
  ⟨3319450,3621159⟩,
  ⟨3319406,3621121⟩,
  ⟨3319363,3621082⟩,
  ⟨3319319,3621044⟩,
  ⟨3319276,3621005⟩,
  ⟨3319233,3620966⟩,
  ⟨3319189,3620928⟩,
  ⟨3319146,3620889⟩,
  ⟨3319102,3620850⟩,
  ⟨3319059,3620812⟩,
  ⟨3319015,3620773⟩,
  ⟨3318972,3620735⟩,
  ⟨3318929,3620696⟩,
  ⟨3318885,3620657⟩,
  ⟨3318842,3620619⟩,
  ⟨3318798,3620580⟩,
  ⟨3318755,3620542⟩,
  ⟨3318712,3620503⟩,
  ⟨3318668,3620464⟩
]

theorem screenA213700Block13376_13408 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13376 screenA213700Boundary13408 screenA213700Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13376 screenA213700Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13408_13440 : List CellEndpoint := [
  ⟨3318625,3620426⟩,
  ⟨3318581,3620387⟩,
  ⟨3318538,3620349⟩,
  ⟨3318495,3620310⟩,
  ⟨3318451,3620271⟩,
  ⟨3318408,3620233⟩,
  ⟨3318364,3620194⟩,
  ⟨3318321,3620156⟩,
  ⟨3318278,3620117⟩,
  ⟨3318234,3620079⟩,
  ⟨3318191,3620040⟩,
  ⟨3318148,3620001⟩,
  ⟨3318104,3619963⟩,
  ⟨3318061,3619924⟩,
  ⟨3318018,3619886⟩,
  ⟨3317974,3619847⟩,
  ⟨3317931,3619809⟩,
  ⟨3317887,3619770⟩,
  ⟨3317844,3619731⟩,
  ⟨3317801,3619693⟩,
  ⟨3317757,3619654⟩,
  ⟨3317714,3619616⟩,
  ⟨3317671,3619577⟩,
  ⟨3317627,3619539⟩,
  ⟨3317584,3619500⟩,
  ⟨3317541,3619462⟩,
  ⟨3317497,3619423⟩,
  ⟨3317454,3619385⟩,
  ⟨3317411,3619346⟩,
  ⟨3317367,3619308⟩,
  ⟨3317324,3619269⟩,
  ⟨3317281,3619231⟩
]

theorem screenA213700Block13408_13440 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13408 screenA213700Boundary13440 screenA213700Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13408 screenA213700Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13440_13472 : List CellEndpoint := [
  ⟨3317237,3619192⟩,
  ⟨3317194,3619154⟩,
  ⟨3317151,3619115⟩,
  ⟨3317108,3619077⟩,
  ⟨3317064,3619038⟩,
  ⟨3317021,3619000⟩,
  ⟨3316978,3618961⟩,
  ⟨3316934,3618923⟩,
  ⟨3316891,3618884⟩,
  ⟨3316848,3618846⟩,
  ⟨3316804,3618807⟩,
  ⟨3316761,3618769⟩,
  ⟨3316718,3618730⟩,
  ⟨3316675,3618692⟩,
  ⟨3316631,3618653⟩,
  ⟨3316588,3618615⟩,
  ⟨3316545,3618576⟩,
  ⟨3316501,3618538⟩,
  ⟨3316458,3618499⟩,
  ⟨3316415,3618461⟩,
  ⟨3316372,3618422⟩,
  ⟨3316328,3618384⟩,
  ⟨3316285,3618345⟩,
  ⟨3316242,3618307⟩,
  ⟨3316199,3618268⟩,
  ⟨3316155,3618230⟩,
  ⟨3316112,3618192⟩,
  ⟨3316069,3618153⟩,
  ⟨3316026,3618115⟩,
  ⟨3315982,3618076⟩,
  ⟨3315939,3618038⟩,
  ⟨3315896,3617999⟩
]

theorem screenA213700Block13440_13472 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13440 screenA213700Boundary13472 screenA213700Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13440 screenA213700Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13472_13504 : List CellEndpoint := [
  ⟨3315853,3617961⟩,
  ⟨3315809,3617923⟩,
  ⟨3315766,3617884⟩,
  ⟨3315723,3617846⟩,
  ⟨3315680,3617807⟩,
  ⟨3315636,3617769⟩,
  ⟨3315593,3617730⟩,
  ⟨3315550,3617692⟩,
  ⟨3315507,3617654⟩,
  ⟨3315464,3617615⟩,
  ⟨3315420,3617577⟩,
  ⟨3315377,3617538⟩,
  ⟨3315334,3617500⟩,
  ⟨3315291,3617462⟩,
  ⟨3315247,3617423⟩,
  ⟨3315204,3617385⟩,
  ⟨3315161,3617346⟩,
  ⟨3315118,3617308⟩,
  ⟨3315075,3617270⟩,
  ⟨3315031,3617231⟩,
  ⟨3314988,3617193⟩,
  ⟨3314945,3617154⟩,
  ⟨3314902,3617116⟩,
  ⟨3314859,3617078⟩,
  ⟨3314815,3617039⟩,
  ⟨3314772,3617001⟩,
  ⟨3314729,3616963⟩,
  ⟨3314686,3616924⟩,
  ⟨3314643,3616886⟩,
  ⟨3314600,3616847⟩,
  ⟨3314556,3616809⟩,
  ⟨3314513,3616771⟩
]

theorem screenA213700Block13472_13504 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13472 screenA213700Boundary13504 screenA213700Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13472 screenA213700Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13504_13536 : List CellEndpoint := [
  ⟨3314470,3616732⟩,
  ⟨3314427,3616694⟩,
  ⟨3314384,3616656⟩,
  ⟨3314341,3616617⟩,
  ⟨3314297,3616579⟩,
  ⟨3314254,3616541⟩,
  ⟨3314211,3616502⟩,
  ⟨3314168,3616464⟩,
  ⟨3314125,3616426⟩,
  ⟨3314082,3616387⟩,
  ⟨3314039,3616349⟩,
  ⟨3313995,3616311⟩,
  ⟨3313952,3616272⟩,
  ⟨3313909,3616234⟩,
  ⟨3313866,3616196⟩,
  ⟨3313823,3616157⟩,
  ⟨3313780,3616119⟩,
  ⟨3313737,3616081⟩,
  ⟨3313693,3616042⟩,
  ⟨3313650,3616004⟩,
  ⟨3313607,3615966⟩,
  ⟨3313564,3615928⟩,
  ⟨3313521,3615889⟩,
  ⟨3313478,3615851⟩,
  ⟨3313435,3615813⟩,
  ⟨3313392,3615774⟩,
  ⟨3313349,3615736⟩,
  ⟨3313305,3615698⟩,
  ⟨3313262,3615659⟩,
  ⟨3313219,3615621⟩,
  ⟨3313176,3615583⟩,
  ⟨3313133,3615545⟩
]

theorem screenA213700Block13504_13536 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13504 screenA213700Boundary13536 screenA213700Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13504 screenA213700Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13536_13568 : List CellEndpoint := [
  ⟨3313090,3615506⟩,
  ⟨3313047,3615468⟩,
  ⟨3313004,3615430⟩,
  ⟨3312961,3615392⟩,
  ⟨3312918,3615353⟩,
  ⟨3312875,3615315⟩,
  ⟨3312832,3615277⟩,
  ⟨3312789,3615239⟩,
  ⟨3312745,3615200⟩,
  ⟨3312702,3615162⟩,
  ⟨3312659,3615124⟩,
  ⟨3312616,3615086⟩,
  ⟨3312573,3615047⟩,
  ⟨3312530,3615009⟩,
  ⟨3312487,3614971⟩,
  ⟨3312444,3614933⟩,
  ⟨3312401,3614894⟩,
  ⟨3312358,3614856⟩,
  ⟨3312315,3614818⟩,
  ⟨3312272,3614780⟩,
  ⟨3312229,3614741⟩,
  ⟨3312186,3614703⟩,
  ⟨3312143,3614665⟩,
  ⟨3312100,3614627⟩,
  ⟨3312057,3614589⟩,
  ⟨3312014,3614550⟩,
  ⟨3311971,3614512⟩,
  ⟨3311928,3614474⟩,
  ⟨3311885,3614436⟩,
  ⟨3311842,3614397⟩,
  ⟨3311799,3614359⟩,
  ⟨3311756,3614321⟩
]

theorem screenA213700Block13536_13568 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13536 screenA213700Boundary13568 screenA213700Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13536 screenA213700Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13568_13600 : List CellEndpoint := [
  ⟨3311713,3614283⟩,
  ⟨3311670,3614245⟩,
  ⟨3311627,3614206⟩,
  ⟨3311584,3614168⟩,
  ⟨3311541,3614130⟩,
  ⟨3311498,3614092⟩,
  ⟨3311455,3614054⟩,
  ⟨3311412,3614016⟩,
  ⟨3311369,3613977⟩,
  ⟨3311326,3613939⟩,
  ⟨3311283,3613901⟩,
  ⟨3311240,3613863⟩,
  ⟨3311197,3613825⟩,
  ⟨3311154,3613787⟩,
  ⟨3311111,3613748⟩,
  ⟨3311068,3613710⟩,
  ⟨3311025,3613672⟩,
  ⟨3310982,3613634⟩,
  ⟨3310939,3613596⟩,
  ⟨3310896,3613558⟩,
  ⟨3310853,3613519⟩,
  ⟨3310810,3613481⟩,
  ⟨3310767,3613443⟩,
  ⟨3310724,3613405⟩,
  ⟨3310681,3613367⟩,
  ⟨3310638,3613329⟩,
  ⟨3310595,3613291⟩,
  ⟨3310552,3613253⟩,
  ⟨3310509,3613214⟩,
  ⟨3310466,3613176⟩,
  ⟨3310423,3613138⟩,
  ⟨3310381,3613100⟩
]

theorem screenA213700Block13568_13600 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13568 screenA213700Boundary13600 screenA213700Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13568 screenA213700Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13600_13632 : List CellEndpoint := [
  ⟨3310338,3613062⟩,
  ⟨3310295,3613024⟩,
  ⟨3310252,3612986⟩,
  ⟨3310209,3612948⟩,
  ⟨3310166,3612909⟩,
  ⟨3310123,3612871⟩,
  ⟨3310080,3612833⟩,
  ⟨3310037,3612795⟩,
  ⟨3309994,3612757⟩,
  ⟨3309951,3612719⟩,
  ⟨3309908,3612681⟩,
  ⟨3309866,3612643⟩,
  ⟨3309823,3612605⟩,
  ⟨3309780,3612567⟩,
  ⟨3309737,3612529⟩,
  ⟨3309694,3612490⟩,
  ⟨3309651,3612452⟩,
  ⟨3309608,3612414⟩,
  ⟨3309565,3612376⟩,
  ⟨3309522,3612338⟩,
  ⟨3309479,3612300⟩,
  ⟨3309437,3612262⟩,
  ⟨3309394,3612224⟩,
  ⟨3309351,3612186⟩,
  ⟨3309308,3612148⟩,
  ⟨3309265,3612110⟩,
  ⟨3309222,3612072⟩,
  ⟨3309179,3612034⟩,
  ⟨3309136,3611996⟩,
  ⟨3309094,3611958⟩,
  ⟨3309051,3611920⟩,
  ⟨3309008,3611881⟩
]

theorem screenA213700Block13600_13632 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13600 screenA213700Boundary13632 screenA213700Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13600 screenA213700Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13632_13664 : List CellEndpoint := [
  ⟨3308965,3611843⟩,
  ⟨3308922,3611805⟩,
  ⟨3308879,3611767⟩,
  ⟨3308836,3611729⟩,
  ⟨3308794,3611691⟩,
  ⟨3308751,3611653⟩,
  ⟨3308708,3611615⟩,
  ⟨3308665,3611577⟩,
  ⟨3308622,3611539⟩,
  ⟨3308579,3611501⟩,
  ⟨3308537,3611463⟩,
  ⟨3308494,3611425⟩,
  ⟨3308451,3611387⟩,
  ⟨3308408,3611349⟩,
  ⟨3308365,3611311⟩,
  ⟨3308322,3611273⟩,
  ⟨3308280,3611235⟩,
  ⟨3308237,3611197⟩,
  ⟨3308194,3611159⟩,
  ⟨3308151,3611121⟩,
  ⟨3308108,3611083⟩,
  ⟨3308065,3611045⟩,
  ⟨3308023,3611007⟩,
  ⟨3307980,3610969⟩,
  ⟨3307937,3610931⟩,
  ⟨3307894,3610893⟩,
  ⟨3307851,3610855⟩,
  ⟨3307809,3610817⟩,
  ⟨3307766,3610779⟩,
  ⟨3307723,3610741⟩,
  ⟨3307680,3610703⟩,
  ⟨3307638,3610665⟩
]

theorem screenA213700Block13632_13664 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13632 screenA213700Boundary13664 screenA213700Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13632 screenA213700Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13664_13696 : List CellEndpoint := [
  ⟨3307595,3610627⟩,
  ⟨3307552,3610590⟩,
  ⟨3307509,3610552⟩,
  ⟨3307466,3610514⟩,
  ⟨3307424,3610476⟩,
  ⟨3307381,3610438⟩,
  ⟨3307338,3610400⟩,
  ⟨3307295,3610362⟩,
  ⟨3307253,3610324⟩,
  ⟨3307210,3610286⟩,
  ⟨3307167,3610248⟩,
  ⟨3307124,3610210⟩,
  ⟨3307082,3610172⟩,
  ⟨3307039,3610134⟩,
  ⟨3306996,3610096⟩,
  ⟨3306953,3610058⟩,
  ⟨3306911,3610020⟩,
  ⟨3306868,3609982⟩,
  ⟨3306825,3609945⟩,
  ⟨3306782,3609907⟩,
  ⟨3306740,3609869⟩,
  ⟨3306697,3609831⟩,
  ⟨3306654,3609793⟩,
  ⟨3306611,3609755⟩,
  ⟨3306569,3609717⟩,
  ⟨3306526,3609679⟩,
  ⟨3306483,3609641⟩,
  ⟨3306441,3609603⟩,
  ⟨3306398,3609566⟩,
  ⟨3306355,3609528⟩,
  ⟨3306312,3609490⟩,
  ⟨3306270,3609452⟩
]

theorem screenA213700Block13664_13696 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13664 screenA213700Boundary13696 screenA213700Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13664 screenA213700Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13696_13728 : List CellEndpoint := [
  ⟨3306227,3609414⟩,
  ⟨3306184,3609376⟩,
  ⟨3306142,3609338⟩,
  ⟨3306099,3609300⟩,
  ⟨3306056,3609262⟩,
  ⟨3306013,3609225⟩,
  ⟨3305971,3609187⟩,
  ⟨3305928,3609149⟩,
  ⟨3305885,3609111⟩,
  ⟨3305843,3609073⟩,
  ⟨3305800,3609035⟩,
  ⟨3305757,3608997⟩,
  ⟨3305715,3608960⟩,
  ⟨3305672,3608922⟩,
  ⟨3305629,3608884⟩,
  ⟨3305587,3608846⟩,
  ⟨3305544,3608808⟩,
  ⟨3305501,3608770⟩,
  ⟨3305459,3608732⟩,
  ⟨3305416,3608695⟩,
  ⟨3305373,3608657⟩,
  ⟨3305331,3608619⟩,
  ⟨3305288,3608581⟩,
  ⟨3305245,3608543⟩,
  ⟨3305203,3608505⟩,
  ⟨3305160,3608468⟩,
  ⟨3305117,3608430⟩,
  ⟨3305075,3608392⟩,
  ⟨3305032,3608354⟩,
  ⟨3304989,3608316⟩,
  ⟨3304947,3608279⟩,
  ⟨3304904,3608241⟩
]

theorem screenA213700Block13696_13728 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13696 screenA213700Boundary13728 screenA213700Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13696 screenA213700Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13728_13760 : List CellEndpoint := [
  ⟨3304861,3608203⟩,
  ⟨3304819,3608165⟩,
  ⟨3304776,3608127⟩,
  ⟨3304734,3608090⟩,
  ⟨3304691,3608052⟩,
  ⟨3304648,3608014⟩,
  ⟨3304606,3607976⟩,
  ⟨3304563,3607938⟩,
  ⟨3304521,3607901⟩,
  ⟨3304478,3607863⟩,
  ⟨3304435,3607825⟩,
  ⟨3304393,3607787⟩,
  ⟨3304350,3607749⟩,
  ⟨3304307,3607712⟩,
  ⟨3304265,3607674⟩,
  ⟨3304222,3607636⟩,
  ⟨3304180,3607598⟩,
  ⟨3304137,3607561⟩,
  ⟨3304095,3607523⟩,
  ⟨3304052,3607485⟩,
  ⟨3304009,3607447⟩,
  ⟨3303967,3607410⟩,
  ⟨3303924,3607372⟩,
  ⟨3303882,3607334⟩,
  ⟨3303839,3607296⟩,
  ⟨3303797,3607259⟩,
  ⟨3303754,3607221⟩,
  ⟨3303711,3607183⟩,
  ⟨3303669,3607145⟩,
  ⟨3303626,3607108⟩,
  ⟨3303584,3607070⟩,
  ⟨3303541,3607032⟩
]

theorem screenA213700Block13728_13760 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13728 screenA213700Boundary13760 screenA213700Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13728 screenA213700Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13760_13792 : List CellEndpoint := [
  ⟨3303499,3606994⟩,
  ⟨3303456,3606957⟩,
  ⟨3303413,3606919⟩,
  ⟨3303371,3606881⟩,
  ⟨3303328,3606843⟩,
  ⟨3303286,3606806⟩,
  ⟨3303243,3606768⟩,
  ⟨3303201,3606730⟩,
  ⟨3303158,3606693⟩,
  ⟨3303116,3606655⟩,
  ⟨3303073,3606617⟩,
  ⟨3303031,3606580⟩,
  ⟨3302988,3606542⟩,
  ⟨3302946,3606504⟩,
  ⟨3302903,3606466⟩,
  ⟨3302861,3606429⟩,
  ⟨3302818,3606391⟩,
  ⟨3302775,3606353⟩,
  ⟨3302733,3606316⟩,
  ⟨3302690,3606278⟩,
  ⟨3302648,3606240⟩,
  ⟨3302605,3606203⟩,
  ⟨3302563,3606165⟩,
  ⟨3302520,3606127⟩,
  ⟨3302478,3606090⟩,
  ⟨3302435,3606052⟩,
  ⟨3302393,3606014⟩,
  ⟨3302350,3605977⟩,
  ⟨3302308,3605939⟩,
  ⟨3302265,3605901⟩,
  ⟨3302223,3605864⟩,
  ⟨3302180,3605826⟩
]

theorem screenA213700Block13760_13792 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13760 screenA213700Boundary13792 screenA213700Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13760 screenA213700Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13792_13824 : List CellEndpoint := [
  ⟨3302138,3605788⟩,
  ⟨3302096,3605751⟩,
  ⟨3302053,3605713⟩,
  ⟨3302011,3605675⟩,
  ⟨3301968,3605638⟩,
  ⟨3301926,3605600⟩,
  ⟨3301883,3605562⟩,
  ⟨3301841,3605525⟩,
  ⟨3301798,3605487⟩,
  ⟨3301756,3605449⟩,
  ⟨3301713,3605412⟩,
  ⟨3301671,3605374⟩,
  ⟨3301628,3605337⟩,
  ⟨3301586,3605299⟩,
  ⟨3301544,3605261⟩,
  ⟨3301501,3605224⟩,
  ⟨3301459,3605186⟩,
  ⟨3301416,3605149⟩,
  ⟨3301374,3605111⟩,
  ⟨3301331,3605073⟩,
  ⟨3301289,3605036⟩,
  ⟨3301246,3604998⟩,
  ⟨3301204,3604960⟩,
  ⟨3301162,3604923⟩,
  ⟨3301119,3604885⟩,
  ⟨3301077,3604848⟩,
  ⟨3301034,3604810⟩,
  ⟨3300992,3604773⟩,
  ⟨3300949,3604735⟩,
  ⟨3300907,3604697⟩,
  ⟨3300865,3604660⟩,
  ⟨3300822,3604622⟩
]

theorem screenA213700Block13792_13824 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13792 screenA213700Boundary13824 screenA213700Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 13792 screenA213700Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows13312_13376 : List CellEndpoint := screenA213700Rows13312_13344++screenA213700Rows13344_13376
theorem screenA213700Block13312_13376 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13312 screenA213700Boundary13376 screenA213700Rows13312_13376 :=
  screenA213700Block13312_13344.append screenA213700Block13344_13376

def screenA213700Rows13376_13440 : List CellEndpoint := screenA213700Rows13376_13408++screenA213700Rows13408_13440
theorem screenA213700Block13376_13440 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13376 screenA213700Boundary13440 screenA213700Rows13376_13440 :=
  screenA213700Block13376_13408.append screenA213700Block13408_13440

def screenA213700Rows13312_13440 : List CellEndpoint := screenA213700Rows13312_13376++screenA213700Rows13376_13440
theorem screenA213700Block13312_13440 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13312 screenA213700Boundary13440 screenA213700Rows13312_13440 :=
  screenA213700Block13312_13376.append screenA213700Block13376_13440

def screenA213700Rows13440_13504 : List CellEndpoint := screenA213700Rows13440_13472++screenA213700Rows13472_13504
theorem screenA213700Block13440_13504 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13440 screenA213700Boundary13504 screenA213700Rows13440_13504 :=
  screenA213700Block13440_13472.append screenA213700Block13472_13504

def screenA213700Rows13504_13568 : List CellEndpoint := screenA213700Rows13504_13536++screenA213700Rows13536_13568
theorem screenA213700Block13504_13568 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13504 screenA213700Boundary13568 screenA213700Rows13504_13568 :=
  screenA213700Block13504_13536.append screenA213700Block13536_13568

def screenA213700Rows13440_13568 : List CellEndpoint := screenA213700Rows13440_13504++screenA213700Rows13504_13568
theorem screenA213700Block13440_13568 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13440 screenA213700Boundary13568 screenA213700Rows13440_13568 :=
  screenA213700Block13440_13504.append screenA213700Block13504_13568

def screenA213700Rows13312_13568 : List CellEndpoint := screenA213700Rows13312_13440++screenA213700Rows13440_13568
theorem screenA213700Block13312_13568 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13312 screenA213700Boundary13568 screenA213700Rows13312_13568 :=
  screenA213700Block13312_13440.append screenA213700Block13440_13568

def screenA213700Rows13568_13632 : List CellEndpoint := screenA213700Rows13568_13600++screenA213700Rows13600_13632
theorem screenA213700Block13568_13632 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13568 screenA213700Boundary13632 screenA213700Rows13568_13632 :=
  screenA213700Block13568_13600.append screenA213700Block13600_13632

def screenA213700Rows13632_13696 : List CellEndpoint := screenA213700Rows13632_13664++screenA213700Rows13664_13696
theorem screenA213700Block13632_13696 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13632 screenA213700Boundary13696 screenA213700Rows13632_13696 :=
  screenA213700Block13632_13664.append screenA213700Block13664_13696

def screenA213700Rows13568_13696 : List CellEndpoint := screenA213700Rows13568_13632++screenA213700Rows13632_13696
theorem screenA213700Block13568_13696 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13568 screenA213700Boundary13696 screenA213700Rows13568_13696 :=
  screenA213700Block13568_13632.append screenA213700Block13632_13696

def screenA213700Rows13696_13760 : List CellEndpoint := screenA213700Rows13696_13728++screenA213700Rows13728_13760
theorem screenA213700Block13696_13760 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13696 screenA213700Boundary13760 screenA213700Rows13696_13760 :=
  screenA213700Block13696_13728.append screenA213700Block13728_13760

def screenA213700Rows13760_13824 : List CellEndpoint := screenA213700Rows13760_13792++screenA213700Rows13792_13824
theorem screenA213700Block13760_13824 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13760 screenA213700Boundary13824 screenA213700Rows13760_13824 :=
  screenA213700Block13760_13792.append screenA213700Block13792_13824

def screenA213700Rows13696_13824 : List CellEndpoint := screenA213700Rows13696_13760++screenA213700Rows13760_13824
theorem screenA213700Block13696_13824 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13696 screenA213700Boundary13824 screenA213700Rows13696_13824 :=
  screenA213700Block13696_13760.append screenA213700Block13760_13824

def screenA213700Rows13568_13824 : List CellEndpoint := screenA213700Rows13568_13696++screenA213700Rows13696_13824
theorem screenA213700Block13568_13824 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13568 screenA213700Boundary13824 screenA213700Rows13568_13824 :=
  screenA213700Block13568_13696.append screenA213700Block13696_13824

def screenA213700Rows13312_13824 : List CellEndpoint := screenA213700Rows13312_13568++screenA213700Rows13568_13824
theorem screenA213700Block13312_13824 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13312 screenA213700Boundary13824 screenA213700Rows13312_13824 :=
  screenA213700Block13312_13568.append screenA213700Block13568_13824

end V8.RealModel.ScreenGrid
