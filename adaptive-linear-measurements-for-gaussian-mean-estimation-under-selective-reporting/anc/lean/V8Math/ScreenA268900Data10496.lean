import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows10496_10528 : List CellEndpoint := [
  ⟨3521986,3805332⟩,
  ⟨3521935,3805285⟩,
  ⟨3521883,3805238⟩,
  ⟨3521832,3805190⟩,
  ⟨3521781,3805143⟩,
  ⟨3521729,3805096⟩,
  ⟨3521678,3805049⟩,
  ⟨3521626,3805002⟩,
  ⟨3521575,3804955⟩,
  ⟨3521523,3804908⟩,
  ⟨3521472,3804860⟩,
  ⟨3521420,3804813⟩,
  ⟨3521369,3804766⟩,
  ⟨3521318,3804719⟩,
  ⟨3521266,3804672⟩,
  ⟨3521215,3804625⟩,
  ⟨3521163,3804578⟩,
  ⟨3521112,3804531⟩,
  ⟨3521060,3804484⟩,
  ⟨3521009,3804437⟩,
  ⟨3520958,3804389⟩,
  ⟨3520906,3804342⟩,
  ⟨3520855,3804295⟩,
  ⟨3520804,3804248⟩,
  ⟨3520752,3804201⟩,
  ⟨3520701,3804154⟩,
  ⟨3520649,3804107⟩,
  ⟨3520598,3804060⟩,
  ⟨3520547,3804013⟩,
  ⟨3520495,3803966⟩,
  ⟨3520444,3803919⟩,
  ⟨3520393,3803872⟩
]

theorem screenA268900Block10496_10528 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10496 screenA268900Boundary10528 screenA268900Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10496 screenA268900Rows10496_10528 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10528_10560 : List CellEndpoint := [
  ⟨3520341,3803825⟩,
  ⟨3520290,3803778⟩,
  ⟨3520239,3803731⟩,
  ⟨3520187,3803684⟩,
  ⟨3520136,3803637⟩,
  ⟨3520085,3803590⟩,
  ⟨3520033,3803543⟩,
  ⟨3519982,3803496⟩,
  ⟨3519931,3803449⟩,
  ⟨3519879,3803402⟩,
  ⟨3519828,3803355⟩,
  ⟨3519777,3803308⟩,
  ⟨3519725,3803261⟩,
  ⟨3519674,3803214⟩,
  ⟨3519623,3803167⟩,
  ⟨3519572,3803120⟩,
  ⟨3519520,3803073⟩,
  ⟨3519469,3803026⟩,
  ⟨3519418,3802979⟩,
  ⟨3519366,3802932⟩,
  ⟨3519315,3802885⟩,
  ⟨3519264,3802838⟩,
  ⟨3519213,3802791⟩,
  ⟨3519161,3802744⟩,
  ⟨3519110,3802697⟩,
  ⟨3519059,3802650⟩,
  ⟨3519008,3802603⟩,
  ⟨3518956,3802556⟩,
  ⟨3518905,3802509⟩,
  ⟨3518854,3802462⟩,
  ⟨3518803,3802415⟩,
  ⟨3518751,3802369⟩
]

theorem screenA268900Block10528_10560 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10528 screenA268900Boundary10560 screenA268900Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10528 screenA268900Rows10528_10560 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10560_10592 : List CellEndpoint := [
  ⟨3518700,3802322⟩,
  ⟨3518649,3802275⟩,
  ⟨3518598,3802228⟩,
  ⟨3518547,3802181⟩,
  ⟨3518495,3802134⟩,
  ⟨3518444,3802087⟩,
  ⟨3518393,3802040⟩,
  ⟨3518342,3801993⟩,
  ⟨3518291,3801947⟩,
  ⟨3518239,3801900⟩,
  ⟨3518188,3801853⟩,
  ⟨3518137,3801806⟩,
  ⟨3518086,3801759⟩,
  ⟨3518035,3801712⟩,
  ⟨3517984,3801665⟩,
  ⟨3517932,3801618⟩,
  ⟨3517881,3801572⟩,
  ⟨3517830,3801525⟩,
  ⟨3517779,3801478⟩,
  ⟨3517728,3801431⟩,
  ⟨3517677,3801384⟩,
  ⟨3517626,3801337⟩,
  ⟨3517574,3801291⟩,
  ⟨3517523,3801244⟩,
  ⟨3517472,3801197⟩,
  ⟨3517421,3801150⟩,
  ⟨3517370,3801103⟩,
  ⟨3517319,3801057⟩,
  ⟨3517268,3801010⟩,
  ⟨3517217,3800963⟩,
  ⟨3517165,3800916⟩,
  ⟨3517114,3800869⟩
]

theorem screenA268900Block10560_10592 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10560 screenA268900Boundary10592 screenA268900Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10560 screenA268900Rows10560_10592 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10592_10624 : List CellEndpoint := [
  ⟨3517063,3800823⟩,
  ⟨3517012,3800776⟩,
  ⟨3516961,3800729⟩,
  ⟨3516910,3800682⟩,
  ⟨3516859,3800635⟩,
  ⟨3516808,3800589⟩,
  ⟨3516757,3800542⟩,
  ⟨3516706,3800495⟩,
  ⟨3516655,3800448⟩,
  ⟨3516604,3800402⟩,
  ⟨3516552,3800355⟩,
  ⟨3516501,3800308⟩,
  ⟨3516450,3800261⟩,
  ⟨3516399,3800215⟩,
  ⟨3516348,3800168⟩,
  ⟨3516297,3800121⟩,
  ⟨3516246,3800075⟩,
  ⟨3516195,3800028⟩,
  ⟨3516144,3799981⟩,
  ⟨3516093,3799934⟩,
  ⟨3516042,3799888⟩,
  ⟨3515991,3799841⟩,
  ⟨3515940,3799794⟩,
  ⟨3515889,3799748⟩,
  ⟨3515838,3799701⟩,
  ⟨3515787,3799654⟩,
  ⟨3515736,3799608⟩,
  ⟨3515685,3799561⟩,
  ⟨3515634,3799514⟩,
  ⟨3515583,3799468⟩,
  ⟨3515532,3799421⟩,
  ⟨3515481,3799374⟩
]

theorem screenA268900Block10592_10624 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10592 screenA268900Boundary10624 screenA268900Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10592 screenA268900Rows10592_10624 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10624_10656 : List CellEndpoint := [
  ⟨3515430,3799328⟩,
  ⟨3515379,3799281⟩,
  ⟨3515328,3799234⟩,
  ⟨3515277,3799188⟩,
  ⟨3515226,3799141⟩,
  ⟨3515175,3799094⟩,
  ⟨3515124,3799048⟩,
  ⟨3515073,3799001⟩,
  ⟨3515022,3798954⟩,
  ⟨3514971,3798908⟩,
  ⟨3514921,3798861⟩,
  ⟨3514870,3798815⟩,
  ⟨3514819,3798768⟩,
  ⟨3514768,3798721⟩,
  ⟨3514717,3798675⟩,
  ⟨3514666,3798628⟩,
  ⟨3514615,3798581⟩,
  ⟨3514564,3798535⟩,
  ⟨3514513,3798488⟩,
  ⟨3514462,3798442⟩,
  ⟨3514411,3798395⟩,
  ⟨3514360,3798349⟩,
  ⟨3514310,3798302⟩,
  ⟨3514259,3798255⟩,
  ⟨3514208,3798209⟩,
  ⟨3514157,3798162⟩,
  ⟨3514106,3798116⟩,
  ⟨3514055,3798069⟩,
  ⟨3514004,3798023⟩,
  ⟨3513953,3797976⟩,
  ⟨3513903,3797929⟩,
  ⟨3513852,3797883⟩
]

theorem screenA268900Block10624_10656 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10624 screenA268900Boundary10656 screenA268900Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10624 screenA268900Rows10624_10656 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10656_10688 : List CellEndpoint := [
  ⟨3513801,3797836⟩,
  ⟨3513750,3797790⟩,
  ⟨3513699,3797743⟩,
  ⟨3513648,3797697⟩,
  ⟨3513597,3797650⟩,
  ⟨3513547,3797604⟩,
  ⟨3513496,3797557⟩,
  ⟨3513445,3797511⟩,
  ⟨3513394,3797464⟩,
  ⟨3513343,3797418⟩,
  ⟨3513292,3797371⟩,
  ⟨3513242,3797325⟩,
  ⟨3513191,3797278⟩,
  ⟨3513140,3797232⟩,
  ⟨3513089,3797185⟩,
  ⟨3513038,3797139⟩,
  ⟨3512988,3797092⟩,
  ⟨3512937,3797046⟩,
  ⟨3512886,3796999⟩,
  ⟨3512835,3796953⟩,
  ⟨3512784,3796906⟩,
  ⟨3512734,3796860⟩,
  ⟨3512683,3796814⟩,
  ⟨3512632,3796767⟩,
  ⟨3512581,3796721⟩,
  ⟨3512531,3796674⟩,
  ⟨3512480,3796628⟩,
  ⟨3512429,3796581⟩,
  ⟨3512378,3796535⟩,
  ⟨3512328,3796489⟩,
  ⟨3512277,3796442⟩,
  ⟨3512226,3796396⟩
]

theorem screenA268900Block10656_10688 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10656 screenA268900Boundary10688 screenA268900Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10656 screenA268900Rows10656_10688 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10688_10720 : List CellEndpoint := [
  ⟨3512175,3796349⟩,
  ⟨3512125,3796303⟩,
  ⟨3512074,3796256⟩,
  ⟨3512023,3796210⟩,
  ⟨3511973,3796164⟩,
  ⟨3511922,3796117⟩,
  ⟨3511871,3796071⟩,
  ⟨3511820,3796024⟩,
  ⟨3511770,3795978⟩,
  ⟨3511719,3795932⟩,
  ⟨3511668,3795885⟩,
  ⟨3511618,3795839⟩,
  ⟨3511567,3795793⟩,
  ⟨3511516,3795746⟩,
  ⟨3511466,3795700⟩,
  ⟨3511415,3795654⟩,
  ⟨3511364,3795607⟩,
  ⟨3511314,3795561⟩,
  ⟨3511263,3795514⟩,
  ⟨3511212,3795468⟩,
  ⟨3511162,3795422⟩,
  ⟨3511111,3795375⟩,
  ⟨3511060,3795329⟩,
  ⟨3511010,3795283⟩,
  ⟨3510959,3795236⟩,
  ⟨3510908,3795190⟩,
  ⟨3510858,3795144⟩,
  ⟨3510807,3795098⟩,
  ⟨3510757,3795051⟩,
  ⟨3510706,3795005⟩,
  ⟨3510655,3794959⟩,
  ⟨3510605,3794912⟩
]

theorem screenA268900Block10688_10720 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10688 screenA268900Boundary10720 screenA268900Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10688 screenA268900Rows10688_10720 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10720_10752 : List CellEndpoint := [
  ⟨3510554,3794866⟩,
  ⟨3510503,3794820⟩,
  ⟨3510453,3794773⟩,
  ⟨3510402,3794727⟩,
  ⟨3510352,3794681⟩,
  ⟨3510301,3794635⟩,
  ⟨3510250,3794588⟩,
  ⟨3510200,3794542⟩,
  ⟨3510149,3794496⟩,
  ⟨3510099,3794450⟩,
  ⟨3510048,3794403⟩,
  ⟨3509997,3794357⟩,
  ⟨3509947,3794311⟩,
  ⟨3509896,3794265⟩,
  ⟨3509846,3794218⟩,
  ⟨3509795,3794172⟩,
  ⟨3509745,3794126⟩,
  ⟨3509694,3794080⟩,
  ⟨3509644,3794033⟩,
  ⟨3509593,3793987⟩,
  ⟨3509542,3793941⟩,
  ⟨3509492,3793895⟩,
  ⟨3509441,3793849⟩,
  ⟨3509391,3793802⟩,
  ⟨3509340,3793756⟩,
  ⟨3509290,3793710⟩,
  ⟨3509239,3793664⟩,
  ⟨3509189,3793618⟩,
  ⟨3509138,3793571⟩,
  ⟨3509088,3793525⟩,
  ⟨3509037,3793479⟩,
  ⟨3508987,3793433⟩
]

theorem screenA268900Block10720_10752 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10720 screenA268900Boundary10752 screenA268900Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10720 screenA268900Rows10720_10752 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10496_10560 : List CellEndpoint := screenA268900Rows10496_10528++screenA268900Rows10528_10560
theorem screenA268900Block10496_10560 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10496 screenA268900Boundary10560 screenA268900Rows10496_10560 :=
  screenA268900Block10496_10528.append screenA268900Block10528_10560

def screenA268900Rows10560_10624 : List CellEndpoint := screenA268900Rows10560_10592++screenA268900Rows10592_10624
theorem screenA268900Block10560_10624 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10560 screenA268900Boundary10624 screenA268900Rows10560_10624 :=
  screenA268900Block10560_10592.append screenA268900Block10592_10624

def screenA268900Rows10496_10624 : List CellEndpoint := screenA268900Rows10496_10560++screenA268900Rows10560_10624
theorem screenA268900Block10496_10624 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10496 screenA268900Boundary10624 screenA268900Rows10496_10624 :=
  screenA268900Block10496_10560.append screenA268900Block10560_10624

def screenA268900Rows10624_10688 : List CellEndpoint := screenA268900Rows10624_10656++screenA268900Rows10656_10688
theorem screenA268900Block10624_10688 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10624 screenA268900Boundary10688 screenA268900Rows10624_10688 :=
  screenA268900Block10624_10656.append screenA268900Block10656_10688

def screenA268900Rows10688_10752 : List CellEndpoint := screenA268900Rows10688_10720++screenA268900Rows10720_10752
theorem screenA268900Block10688_10752 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10688 screenA268900Boundary10752 screenA268900Rows10688_10752 :=
  screenA268900Block10688_10720.append screenA268900Block10720_10752

def screenA268900Rows10624_10752 : List CellEndpoint := screenA268900Rows10624_10688++screenA268900Rows10688_10752
theorem screenA268900Block10624_10752 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10624 screenA268900Boundary10752 screenA268900Rows10624_10752 :=
  screenA268900Block10624_10688.append screenA268900Block10688_10752

def screenA268900Rows10496_10752 : List CellEndpoint := screenA268900Rows10496_10624++screenA268900Rows10624_10752
theorem screenA268900Block10496_10752 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10496 screenA268900Boundary10752 screenA268900Rows10496_10752 :=
  screenA268900Block10496_10624.append screenA268900Block10624_10752

end V8.RealModel.ScreenGrid
