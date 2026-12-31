import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows14336_14368 : List CellEndpoint := [
  ⟨3323116,3626346⟩,
  ⟨3323076,3626310⟩,
  ⟨3323035,3626274⟩,
  ⟨3322994,3626238⟩,
  ⟨3322953,3626202⟩,
  ⟨3322912,3626166⟩,
  ⟨3322871,3626130⟩,
  ⟨3322831,3626094⟩,
  ⟨3322790,3626058⟩,
  ⟨3322749,3626022⟩,
  ⟨3322708,3625986⟩,
  ⟨3322667,3625950⟩,
  ⟨3322626,3625914⟩,
  ⟨3322586,3625878⟩,
  ⟨3322545,3625842⟩,
  ⟨3322504,3625806⟩,
  ⟨3322463,3625770⟩,
  ⟨3322422,3625734⟩,
  ⟨3322382,3625698⟩,
  ⟨3322341,3625662⟩,
  ⟨3322300,3625626⟩,
  ⟨3322259,3625590⟩,
  ⟨3322218,3625554⟩,
  ⟨3322178,3625518⟩,
  ⟨3322137,3625482⟩,
  ⟨3322096,3625446⟩,
  ⟨3322055,3625410⟩,
  ⟨3322014,3625374⟩,
  ⟨3321974,3625338⟩,
  ⟨3321933,3625302⟩,
  ⟨3321892,3625266⟩,
  ⟨3321851,3625230⟩
]

theorem screenA247400Block14336_14368 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14336 screenA247400Boundary14368 screenA247400Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14336 screenA247400Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14368_14400 : List CellEndpoint := [
  ⟨3321811,3625194⟩,
  ⟨3321770,3625158⟩,
  ⟨3321729,3625122⟩,
  ⟨3321688,3625086⟩,
  ⟨3321648,3625050⟩,
  ⟨3321607,3625014⟩,
  ⟨3321566,3624978⟩,
  ⟨3321525,3624942⟩,
  ⟨3321484,3624906⟩,
  ⟨3321444,3624870⟩,
  ⟨3321403,3624834⟩,
  ⟨3321362,3624798⟩,
  ⟨3321321,3624763⟩,
  ⟨3321281,3624727⟩,
  ⟨3321240,3624691⟩,
  ⟨3321199,3624655⟩,
  ⟨3321159,3624619⟩,
  ⟨3321118,3624583⟩,
  ⟨3321077,3624547⟩,
  ⟨3321036,3624511⟩,
  ⟨3320996,3624475⟩,
  ⟨3320955,3624439⟩,
  ⟨3320914,3624403⟩,
  ⟨3320873,3624367⟩,
  ⟨3320833,3624331⟩,
  ⟨3320792,3624295⟩,
  ⟨3320751,3624259⟩,
  ⟨3320711,3624224⟩,
  ⟨3320670,3624188⟩,
  ⟨3320629,3624152⟩,
  ⟨3320588,3624116⟩,
  ⟨3320548,3624080⟩
]

theorem screenA247400Block14368_14400 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14368 screenA247400Boundary14400 screenA247400Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14368 screenA247400Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14400_14432 : List CellEndpoint := [
  ⟨3320507,3624044⟩,
  ⟨3320466,3624008⟩,
  ⟨3320426,3623972⟩,
  ⟨3320385,3623936⟩,
  ⟨3320344,3623900⟩,
  ⟨3320303,3623865⟩,
  ⟨3320263,3623829⟩,
  ⟨3320222,3623793⟩,
  ⟨3320181,3623757⟩,
  ⟨3320141,3623721⟩,
  ⟨3320100,3623685⟩,
  ⟨3320059,3623649⟩,
  ⟨3320019,3623613⟩,
  ⟨3319978,3623578⟩,
  ⟨3319937,3623542⟩,
  ⟨3319897,3623506⟩,
  ⟨3319856,3623470⟩,
  ⟨3319815,3623434⟩,
  ⟨3319775,3623398⟩,
  ⟨3319734,3623362⟩,
  ⟨3319693,3623326⟩,
  ⟨3319653,3623291⟩,
  ⟨3319612,3623255⟩,
  ⟨3319571,3623219⟩,
  ⟨3319531,3623183⟩,
  ⟨3319490,3623147⟩,
  ⟨3319449,3623111⟩,
  ⟨3319409,3623075⟩,
  ⟨3319368,3623040⟩,
  ⟨3319327,3623004⟩,
  ⟨3319287,3622968⟩,
  ⟨3319246,3622932⟩
]

theorem screenA247400Block14400_14432 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14400 screenA247400Boundary14432 screenA247400Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14400 screenA247400Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14432_14464 : List CellEndpoint := [
  ⟨3319206,3622896⟩,
  ⟨3319165,3622860⟩,
  ⟨3319124,3622825⟩,
  ⟨3319084,3622789⟩,
  ⟨3319043,3622753⟩,
  ⟨3319002,3622717⟩,
  ⟨3318962,3622681⟩,
  ⟨3318921,3622646⟩,
  ⟨3318881,3622610⟩,
  ⟨3318840,3622574⟩,
  ⟨3318799,3622538⟩,
  ⟨3318759,3622502⟩,
  ⟨3318718,3622466⟩,
  ⟨3318678,3622431⟩,
  ⟨3318637,3622395⟩,
  ⟨3318596,3622359⟩,
  ⟨3318556,3622323⟩,
  ⟨3318515,3622287⟩,
  ⟨3318474,3622252⟩,
  ⟨3318434,3622216⟩,
  ⟨3318393,3622180⟩,
  ⟨3318353,3622144⟩,
  ⟨3318312,3622109⟩,
  ⟨3318272,3622073⟩,
  ⟨3318231,3622037⟩,
  ⟨3318190,3622001⟩,
  ⟨3318150,3621965⟩,
  ⟨3318109,3621930⟩,
  ⟨3318069,3621894⟩,
  ⟨3318028,3621858⟩,
  ⟨3317987,3621822⟩,
  ⟨3317947,3621787⟩
]

theorem screenA247400Block14432_14464 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14432 screenA247400Boundary14464 screenA247400Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14432 screenA247400Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14464_14496 : List CellEndpoint := [
  ⟨3317906,3621751⟩,
  ⟨3317866,3621715⟩,
  ⟨3317825,3621679⟩,
  ⟨3317785,3621643⟩,
  ⟨3317744,3621608⟩,
  ⟨3317704,3621572⟩,
  ⟨3317663,3621536⟩,
  ⟨3317622,3621500⟩,
  ⟨3317582,3621465⟩,
  ⟨3317541,3621429⟩,
  ⟨3317501,3621393⟩,
  ⟨3317460,3621357⟩,
  ⟨3317420,3621322⟩,
  ⟨3317379,3621286⟩,
  ⟨3317339,3621250⟩,
  ⟨3317298,3621215⟩,
  ⟨3317257,3621179⟩,
  ⟨3317217,3621143⟩,
  ⟨3317176,3621107⟩,
  ⟨3317136,3621072⟩,
  ⟨3317095,3621036⟩,
  ⟨3317055,3621000⟩,
  ⟨3317014,3620964⟩,
  ⟨3316974,3620929⟩,
  ⟨3316933,3620893⟩,
  ⟨3316893,3620857⟩,
  ⟨3316852,3620822⟩,
  ⟨3316812,3620786⟩,
  ⟨3316771,3620750⟩,
  ⟨3316731,3620715⟩,
  ⟨3316690,3620679⟩,
  ⟨3316650,3620643⟩
]

theorem screenA247400Block14464_14496 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14464 screenA247400Boundary14496 screenA247400Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14464 screenA247400Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14496_14528 : List CellEndpoint := [
  ⟨3316609,3620607⟩,
  ⟨3316569,3620572⟩,
  ⟨3316528,3620536⟩,
  ⟨3316488,3620500⟩,
  ⟨3316447,3620465⟩,
  ⟨3316407,3620429⟩,
  ⟨3316366,3620393⟩,
  ⟨3316326,3620358⟩,
  ⟨3316285,3620322⟩,
  ⟨3316245,3620286⟩,
  ⟨3316204,3620251⟩,
  ⟨3316164,3620215⟩,
  ⟨3316123,3620179⟩,
  ⟨3316083,3620144⟩,
  ⟨3316042,3620108⟩,
  ⟨3316002,3620072⟩,
  ⟨3315961,3620037⟩,
  ⟨3315921,3620001⟩,
  ⟨3315880,3619965⟩,
  ⟨3315840,3619930⟩,
  ⟨3315799,3619894⟩,
  ⟨3315759,3619858⟩,
  ⟨3315719,3619823⟩,
  ⟨3315678,3619787⟩,
  ⟨3315638,3619751⟩,
  ⟨3315597,3619716⟩,
  ⟨3315557,3619680⟩,
  ⟨3315516,3619644⟩,
  ⟨3315476,3619609⟩,
  ⟨3315435,3619573⟩,
  ⟨3315395,3619538⟩,
  ⟨3315355,3619502⟩
]

theorem screenA247400Block14496_14528 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14496 screenA247400Boundary14528 screenA247400Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14496 screenA247400Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14528_14560 : List CellEndpoint := [
  ⟨3315314,3619466⟩,
  ⟨3315274,3619431⟩,
  ⟨3315233,3619395⟩,
  ⟨3315193,3619359⟩,
  ⟨3315152,3619324⟩,
  ⟨3315112,3619288⟩,
  ⟨3315071,3619253⟩,
  ⟨3315031,3619217⟩,
  ⟨3314991,3619181⟩,
  ⟨3314950,3619146⟩,
  ⟨3314910,3619110⟩,
  ⟨3314869,3619075⟩,
  ⟨3314829,3619039⟩,
  ⟨3314789,3619003⟩,
  ⟨3314748,3618968⟩,
  ⟨3314708,3618932⟩,
  ⟨3314667,3618897⟩,
  ⟨3314627,3618861⟩,
  ⟨3314587,3618825⟩,
  ⟨3314546,3618790⟩,
  ⟨3314506,3618754⟩,
  ⟨3314465,3618719⟩,
  ⟨3314425,3618683⟩,
  ⟨3314385,3618647⟩,
  ⟨3314344,3618612⟩,
  ⟨3314304,3618576⟩,
  ⟨3314263,3618541⟩,
  ⟨3314223,3618505⟩,
  ⟨3314183,3618470⟩,
  ⟨3314142,3618434⟩,
  ⟨3314102,3618399⟩,
  ⟨3314062,3618363⟩
]

theorem screenA247400Block14528_14560 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14528 screenA247400Boundary14560 screenA247400Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14528 screenA247400Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14560_14592 : List CellEndpoint := [
  ⟨3314021,3618327⟩,
  ⟨3313981,3618292⟩,
  ⟨3313940,3618256⟩,
  ⟨3313900,3618221⟩,
  ⟨3313860,3618185⟩,
  ⟨3313819,3618150⟩,
  ⟨3313779,3618114⟩,
  ⟨3313739,3618079⟩,
  ⟨3313698,3618043⟩,
  ⟨3313658,3618007⟩,
  ⟨3313618,3617972⟩,
  ⟨3313577,3617936⟩,
  ⟨3313537,3617901⟩,
  ⟨3313497,3617865⟩,
  ⟨3313456,3617830⟩,
  ⟨3313416,3617794⟩,
  ⟨3313376,3617759⟩,
  ⟨3313335,3617723⟩,
  ⟨3313295,3617688⟩,
  ⟨3313255,3617652⟩,
  ⟨3313214,3617617⟩,
  ⟨3313174,3617581⟩,
  ⟨3313134,3617546⟩,
  ⟨3313093,3617510⟩,
  ⟨3313053,3617475⟩,
  ⟨3313013,3617439⟩,
  ⟨3312972,3617404⟩,
  ⟨3312932,3617368⟩,
  ⟨3312892,3617333⟩,
  ⟨3312851,3617297⟩,
  ⟨3312811,3617262⟩,
  ⟨3312771,3617226⟩
]

theorem screenA247400Block14560_14592 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14560 screenA247400Boundary14592 screenA247400Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14560 screenA247400Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14592_14624 : List CellEndpoint := [
  ⟨3312731,3617191⟩,
  ⟨3312690,3617155⟩,
  ⟨3312650,3617120⟩,
  ⟨3312610,3617084⟩,
  ⟨3312569,3617049⟩,
  ⟨3312529,3617013⟩,
  ⟨3312489,3616978⟩,
  ⟨3312448,3616942⟩,
  ⟨3312408,3616907⟩,
  ⟨3312368,3616871⟩,
  ⟨3312328,3616836⟩,
  ⟨3312287,3616800⟩,
  ⟨3312247,3616765⟩,
  ⟨3312207,3616729⟩,
  ⟨3312167,3616694⟩,
  ⟨3312126,3616659⟩,
  ⟨3312086,3616623⟩,
  ⟨3312046,3616588⟩,
  ⟨3312005,3616552⟩,
  ⟨3311965,3616517⟩,
  ⟨3311925,3616481⟩,
  ⟨3311885,3616446⟩,
  ⟨3311844,3616410⟩,
  ⟨3311804,3616375⟩,
  ⟨3311764,3616340⟩,
  ⟨3311724,3616304⟩,
  ⟨3311683,3616269⟩,
  ⟨3311643,3616233⟩,
  ⟨3311603,3616198⟩,
  ⟨3311563,3616162⟩,
  ⟨3311522,3616127⟩,
  ⟨3311482,3616092⟩
]

theorem screenA247400Block14592_14624 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14592 screenA247400Boundary14624 screenA247400Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14592 screenA247400Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14624_14656 : List CellEndpoint := [
  ⟨3311442,3616056⟩,
  ⟨3311402,3616021⟩,
  ⟨3311362,3615985⟩,
  ⟨3311321,3615950⟩,
  ⟨3311281,3615914⟩,
  ⟨3311241,3615879⟩,
  ⟨3311201,3615844⟩,
  ⟨3311160,3615808⟩,
  ⟨3311120,3615773⟩,
  ⟨3311080,3615737⟩,
  ⟨3311040,3615702⟩,
  ⟨3311000,3615667⟩,
  ⟨3310959,3615631⟩,
  ⟨3310919,3615596⟩,
  ⟨3310879,3615560⟩,
  ⟨3310839,3615525⟩,
  ⟨3310799,3615490⟩,
  ⟨3310758,3615454⟩,
  ⟨3310718,3615419⟩,
  ⟨3310678,3615383⟩,
  ⟨3310638,3615348⟩,
  ⟨3310598,3615313⟩,
  ⟨3310557,3615277⟩,
  ⟨3310517,3615242⟩,
  ⟨3310477,3615207⟩,
  ⟨3310437,3615171⟩,
  ⟨3310397,3615136⟩,
  ⟨3310356,3615100⟩,
  ⟨3310316,3615065⟩,
  ⟨3310276,3615030⟩,
  ⟨3310236,3614994⟩,
  ⟨3310196,3614959⟩
]

theorem screenA247400Block14624_14656 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14624 screenA247400Boundary14656 screenA247400Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14624 screenA247400Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14656_14688 : List CellEndpoint := [
  ⟨3310155,3614924⟩,
  ⟨3310115,3614888⟩,
  ⟨3310075,3614853⟩,
  ⟨3310035,3614818⟩,
  ⟨3309995,3614782⟩,
  ⟨3309955,3614747⟩,
  ⟨3309914,3614712⟩,
  ⟨3309874,3614676⟩,
  ⟨3309834,3614641⟩,
  ⟨3309794,3614606⟩,
  ⟨3309754,3614570⟩,
  ⟨3309714,3614535⟩,
  ⟨3309673,3614500⟩,
  ⟨3309633,3614464⟩,
  ⟨3309593,3614429⟩,
  ⟨3309553,3614394⟩,
  ⟨3309513,3614358⟩,
  ⟨3309473,3614323⟩,
  ⟨3309433,3614288⟩,
  ⟨3309392,3614252⟩,
  ⟨3309352,3614217⟩,
  ⟨3309312,3614182⟩,
  ⟨3309272,3614146⟩,
  ⟨3309232,3614111⟩,
  ⟨3309192,3614076⟩,
  ⟨3309152,3614041⟩,
  ⟨3309112,3614005⟩,
  ⟨3309071,3613970⟩,
  ⟨3309031,3613935⟩,
  ⟨3308991,3613899⟩,
  ⟨3308951,3613864⟩,
  ⟨3308911,3613829⟩
]

theorem screenA247400Block14656_14688 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14656 screenA247400Boundary14688 screenA247400Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14656 screenA247400Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14688_14720 : List CellEndpoint := [
  ⟨3308871,3613793⟩,
  ⟨3308831,3613758⟩,
  ⟨3308791,3613723⟩,
  ⟨3308751,3613688⟩,
  ⟨3308711,3613652⟩,
  ⟨3308670,3613617⟩,
  ⟨3308630,3613582⟩,
  ⟨3308590,3613546⟩,
  ⟨3308550,3613511⟩,
  ⟨3308510,3613476⟩,
  ⟨3308470,3613441⟩,
  ⟨3308430,3613405⟩,
  ⟨3308390,3613370⟩,
  ⟨3308350,3613335⟩,
  ⟨3308310,3613300⟩,
  ⟨3308270,3613264⟩,
  ⟨3308229,3613229⟩,
  ⟨3308189,3613194⟩,
  ⟨3308149,3613159⟩,
  ⟨3308109,3613123⟩,
  ⟨3308069,3613088⟩,
  ⟨3308029,3613053⟩,
  ⟨3307989,3613018⟩,
  ⟨3307949,3612982⟩,
  ⟨3307909,3612947⟩,
  ⟨3307869,3612912⟩,
  ⟨3307829,3612877⟩,
  ⟨3307789,3612841⟩,
  ⟨3307749,3612806⟩,
  ⟨3307709,3612771⟩,
  ⟨3307669,3612736⟩,
  ⟨3307629,3612701⟩
]

theorem screenA247400Block14688_14720 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14688 screenA247400Boundary14720 screenA247400Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14688 screenA247400Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14720_14752 : List CellEndpoint := [
  ⟨3307589,3612665⟩,
  ⟨3307549,3612630⟩,
  ⟨3307509,3612595⟩,
  ⟨3307468,3612560⟩,
  ⟨3307428,3612524⟩,
  ⟨3307388,3612489⟩,
  ⟨3307348,3612454⟩,
  ⟨3307308,3612419⟩,
  ⟨3307268,3612384⟩,
  ⟨3307228,3612348⟩,
  ⟨3307188,3612313⟩,
  ⟨3307148,3612278⟩,
  ⟨3307108,3612243⟩,
  ⟨3307068,3612208⟩,
  ⟨3307028,3612172⟩,
  ⟨3306988,3612137⟩,
  ⟨3306948,3612102⟩,
  ⟨3306908,3612067⟩,
  ⟨3306868,3612032⟩,
  ⟨3306828,3611997⟩,
  ⟨3306788,3611961⟩,
  ⟨3306748,3611926⟩,
  ⟨3306708,3611891⟩,
  ⟨3306668,3611856⟩,
  ⟨3306628,3611821⟩,
  ⟨3306588,3611786⟩,
  ⟨3306548,3611750⟩,
  ⟨3306508,3611715⟩,
  ⟨3306468,3611680⟩,
  ⟨3306428,3611645⟩,
  ⟨3306388,3611610⟩,
  ⟨3306348,3611575⟩
]

theorem screenA247400Block14720_14752 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14720 screenA247400Boundary14752 screenA247400Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14720 screenA247400Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14752_14784 : List CellEndpoint := [
  ⟨3306308,3611539⟩,
  ⟨3306269,3611504⟩,
  ⟨3306229,3611469⟩,
  ⟨3306189,3611434⟩,
  ⟨3306149,3611399⟩,
  ⟨3306109,3611364⟩,
  ⟨3306069,3611329⟩,
  ⟨3306029,3611293⟩,
  ⟨3305989,3611258⟩,
  ⟨3305949,3611223⟩,
  ⟨3305909,3611188⟩,
  ⟨3305869,3611153⟩,
  ⟨3305829,3611118⟩,
  ⟨3305789,3611083⟩,
  ⟨3305749,3611047⟩,
  ⟨3305709,3611012⟩,
  ⟨3305669,3610977⟩,
  ⟨3305629,3610942⟩,
  ⟨3305589,3610907⟩,
  ⟨3305549,3610872⟩,
  ⟨3305509,3610837⟩,
  ⟨3305469,3610802⟩,
  ⟨3305430,3610767⟩,
  ⟨3305390,3610731⟩,
  ⟨3305350,3610696⟩,
  ⟨3305310,3610661⟩,
  ⟨3305270,3610626⟩,
  ⟨3305230,3610591⟩,
  ⟨3305190,3610556⟩,
  ⟨3305150,3610521⟩,
  ⟨3305110,3610486⟩,
  ⟨3305070,3610451⟩
]

theorem screenA247400Block14752_14784 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14752 screenA247400Boundary14784 screenA247400Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14752 screenA247400Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14784_14816 : List CellEndpoint := [
  ⟨3305030,3610416⟩,
  ⟨3304990,3610380⟩,
  ⟨3304950,3610345⟩,
  ⟨3304911,3610310⟩,
  ⟨3304871,3610275⟩,
  ⟨3304831,3610240⟩,
  ⟨3304791,3610205⟩,
  ⟨3304751,3610170⟩,
  ⟨3304711,3610135⟩,
  ⟨3304671,3610100⟩,
  ⟨3304631,3610065⟩,
  ⟨3304591,3610030⟩,
  ⟨3304551,3609995⟩,
  ⟨3304512,3609960⟩,
  ⟨3304472,3609925⟩,
  ⟨3304432,3609889⟩,
  ⟨3304392,3609854⟩,
  ⟨3304352,3609819⟩,
  ⟨3304312,3609784⟩,
  ⟨3304272,3609749⟩,
  ⟨3304232,3609714⟩,
  ⟨3304193,3609679⟩,
  ⟨3304153,3609644⟩,
  ⟨3304113,3609609⟩,
  ⟨3304073,3609574⟩,
  ⟨3304033,3609539⟩,
  ⟨3303993,3609504⟩,
  ⟨3303953,3609469⟩,
  ⟨3303914,3609434⟩,
  ⟨3303874,3609399⟩,
  ⟨3303834,3609364⟩,
  ⟨3303794,3609329⟩
]

theorem screenA247400Block14784_14816 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14784 screenA247400Boundary14816 screenA247400Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14784 screenA247400Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14816_14848 : List CellEndpoint := [
  ⟨3303754,3609294⟩,
  ⟨3303714,3609259⟩,
  ⟨3303674,3609224⟩,
  ⟨3303635,3609189⟩,
  ⟨3303595,3609154⟩,
  ⟨3303555,3609119⟩,
  ⟨3303515,3609084⟩,
  ⟨3303475,3609049⟩,
  ⟨3303435,3609014⟩,
  ⟨3303396,3608979⟩,
  ⟨3303356,3608944⟩,
  ⟨3303316,3608909⟩,
  ⟨3303276,3608874⟩,
  ⟨3303236,3608839⟩,
  ⟨3303197,3608804⟩,
  ⟨3303157,3608769⟩,
  ⟨3303117,3608734⟩,
  ⟨3303077,3608699⟩,
  ⟨3303037,3608664⟩,
  ⟨3302997,3608629⟩,
  ⟨3302958,3608594⟩,
  ⟨3302918,3608559⟩,
  ⟨3302878,3608524⟩,
  ⟨3302838,3608489⟩,
  ⟨3302798,3608454⟩,
  ⟨3302759,3608419⟩,
  ⟨3302719,3608384⟩,
  ⟨3302679,3608349⟩,
  ⟨3302639,3608314⟩,
  ⟨3302599,3608279⟩,
  ⟨3302560,3608244⟩,
  ⟨3302520,3608209⟩
]

theorem screenA247400Block14816_14848 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14816 screenA247400Boundary14848 screenA247400Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14816 screenA247400Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14336_14400 : List CellEndpoint := screenA247400Rows14336_14368++screenA247400Rows14368_14400
theorem screenA247400Block14336_14400 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14336 screenA247400Boundary14400 screenA247400Rows14336_14400 :=
  screenA247400Block14336_14368.append screenA247400Block14368_14400

def screenA247400Rows14400_14464 : List CellEndpoint := screenA247400Rows14400_14432++screenA247400Rows14432_14464
theorem screenA247400Block14400_14464 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14400 screenA247400Boundary14464 screenA247400Rows14400_14464 :=
  screenA247400Block14400_14432.append screenA247400Block14432_14464

def screenA247400Rows14336_14464 : List CellEndpoint := screenA247400Rows14336_14400++screenA247400Rows14400_14464
theorem screenA247400Block14336_14464 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14336 screenA247400Boundary14464 screenA247400Rows14336_14464 :=
  screenA247400Block14336_14400.append screenA247400Block14400_14464

def screenA247400Rows14464_14528 : List CellEndpoint := screenA247400Rows14464_14496++screenA247400Rows14496_14528
theorem screenA247400Block14464_14528 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14464 screenA247400Boundary14528 screenA247400Rows14464_14528 :=
  screenA247400Block14464_14496.append screenA247400Block14496_14528

def screenA247400Rows14528_14592 : List CellEndpoint := screenA247400Rows14528_14560++screenA247400Rows14560_14592
theorem screenA247400Block14528_14592 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14528 screenA247400Boundary14592 screenA247400Rows14528_14592 :=
  screenA247400Block14528_14560.append screenA247400Block14560_14592

def screenA247400Rows14464_14592 : List CellEndpoint := screenA247400Rows14464_14528++screenA247400Rows14528_14592
theorem screenA247400Block14464_14592 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14464 screenA247400Boundary14592 screenA247400Rows14464_14592 :=
  screenA247400Block14464_14528.append screenA247400Block14528_14592

def screenA247400Rows14336_14592 : List CellEndpoint := screenA247400Rows14336_14464++screenA247400Rows14464_14592
theorem screenA247400Block14336_14592 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14336 screenA247400Boundary14592 screenA247400Rows14336_14592 :=
  screenA247400Block14336_14464.append screenA247400Block14464_14592

def screenA247400Rows14592_14656 : List CellEndpoint := screenA247400Rows14592_14624++screenA247400Rows14624_14656
theorem screenA247400Block14592_14656 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14592 screenA247400Boundary14656 screenA247400Rows14592_14656 :=
  screenA247400Block14592_14624.append screenA247400Block14624_14656

def screenA247400Rows14656_14720 : List CellEndpoint := screenA247400Rows14656_14688++screenA247400Rows14688_14720
theorem screenA247400Block14656_14720 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14656 screenA247400Boundary14720 screenA247400Rows14656_14720 :=
  screenA247400Block14656_14688.append screenA247400Block14688_14720

def screenA247400Rows14592_14720 : List CellEndpoint := screenA247400Rows14592_14656++screenA247400Rows14656_14720
theorem screenA247400Block14592_14720 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14592 screenA247400Boundary14720 screenA247400Rows14592_14720 :=
  screenA247400Block14592_14656.append screenA247400Block14656_14720

def screenA247400Rows14720_14784 : List CellEndpoint := screenA247400Rows14720_14752++screenA247400Rows14752_14784
theorem screenA247400Block14720_14784 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14720 screenA247400Boundary14784 screenA247400Rows14720_14784 :=
  screenA247400Block14720_14752.append screenA247400Block14752_14784

def screenA247400Rows14784_14848 : List CellEndpoint := screenA247400Rows14784_14816++screenA247400Rows14816_14848
theorem screenA247400Block14784_14848 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14784 screenA247400Boundary14848 screenA247400Rows14784_14848 :=
  screenA247400Block14784_14816.append screenA247400Block14816_14848

def screenA247400Rows14720_14848 : List CellEndpoint := screenA247400Rows14720_14784++screenA247400Rows14784_14848
theorem screenA247400Block14720_14848 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14720 screenA247400Boundary14848 screenA247400Rows14720_14848 :=
  screenA247400Block14720_14784.append screenA247400Block14784_14848

def screenA247400Rows14592_14848 : List CellEndpoint := screenA247400Rows14592_14720++screenA247400Rows14720_14848
theorem screenA247400Block14592_14848 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14592 screenA247400Boundary14848 screenA247400Rows14592_14848 :=
  screenA247400Block14592_14720.append screenA247400Block14720_14848

def screenA247400Rows14336_14848 : List CellEndpoint := screenA247400Rows14336_14592++screenA247400Rows14592_14848
theorem screenA247400Block14336_14848 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14336 screenA247400Boundary14848 screenA247400Rows14336_14848 :=
  screenA247400Block14336_14592.append screenA247400Block14592_14848

end V8.RealModel.ScreenGrid
