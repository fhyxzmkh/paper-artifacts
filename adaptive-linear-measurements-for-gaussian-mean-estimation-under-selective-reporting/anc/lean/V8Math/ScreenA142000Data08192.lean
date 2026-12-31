import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows08192_08224 : List CellEndpoint := [
  ⟨3475446,3760894⟩,
  ⟨3475380,3760833⟩,
  ⟨3475314,3760772⟩,
  ⟨3475248,3760711⟩,
  ⟨3475182,3760650⟩,
  ⟨3475116,3760589⟩,
  ⟨3475049,3760528⟩,
  ⟨3474983,3760467⟩,
  ⟨3474917,3760406⟩,
  ⟨3474851,3760345⟩,
  ⟨3474785,3760284⟩,
  ⟨3474719,3760223⟩,
  ⟨3474653,3760162⟩,
  ⟨3474587,3760101⟩,
  ⟨3474521,3760040⟩,
  ⟨3474455,3759979⟩,
  ⟨3474389,3759918⟩,
  ⟨3474323,3759857⟩,
  ⟨3474257,3759796⟩,
  ⟨3474191,3759735⟩,
  ⟨3474125,3759675⟩,
  ⟨3474059,3759614⟩,
  ⟨3473993,3759553⟩,
  ⟨3473927,3759492⟩,
  ⟨3473861,3759431⟩,
  ⟨3473795,3759370⟩,
  ⟨3473729,3759309⟩,
  ⟨3473663,3759248⟩,
  ⟨3473598,3759187⟩,
  ⟨3473532,3759126⟩,
  ⟨3473466,3759066⟩,
  ⟨3473400,3759005⟩
]

theorem screenA142000Block08192_08224 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08192 screenA142000Boundary08224 screenA142000Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8192 screenA142000Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08224_08256 : List CellEndpoint := [
  ⟨3473334,3758944⟩,
  ⟨3473268,3758883⟩,
  ⟨3473202,3758822⟩,
  ⟨3473136,3758761⟩,
  ⟨3473070,3758700⟩,
  ⟨3473004,3758640⟩,
  ⟨3472939,3758579⟩,
  ⟨3472873,3758518⟩,
  ⟨3472807,3758457⟩,
  ⟨3472741,3758396⟩,
  ⟨3472675,3758336⟩,
  ⟨3472609,3758275⟩,
  ⟨3472544,3758214⟩,
  ⟨3472478,3758153⟩,
  ⟨3472412,3758093⟩,
  ⟨3472346,3758032⟩,
  ⟨3472280,3757971⟩,
  ⟨3472215,3757910⟩,
  ⟨3472149,3757850⟩,
  ⟨3472083,3757789⟩,
  ⟨3472017,3757728⟩,
  ⟨3471951,3757667⟩,
  ⟨3471886,3757607⟩,
  ⟨3471820,3757546⟩,
  ⟨3471754,3757485⟩,
  ⟨3471688,3757425⟩,
  ⟨3471623,3757364⟩,
  ⟨3471557,3757303⟩,
  ⟨3471491,3757242⟩,
  ⟨3471426,3757182⟩,
  ⟨3471360,3757121⟩,
  ⟨3471294,3757060⟩
]

theorem screenA142000Block08224_08256 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08224 screenA142000Boundary08256 screenA142000Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8224 screenA142000Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08256_08288 : List CellEndpoint := [
  ⟨3471228,3757000⟩,
  ⟨3471163,3756939⟩,
  ⟨3471097,3756879⟩,
  ⟨3471031,3756818⟩,
  ⟨3470966,3756757⟩,
  ⟨3470900,3756697⟩,
  ⟨3470834,3756636⟩,
  ⟨3470769,3756575⟩,
  ⟨3470703,3756515⟩,
  ⟨3470637,3756454⟩,
  ⟨3470572,3756394⟩,
  ⟨3470506,3756333⟩,
  ⟨3470441,3756273⟩,
  ⟨3470375,3756212⟩,
  ⟨3470309,3756151⟩,
  ⟨3470244,3756091⟩,
  ⟨3470178,3756030⟩,
  ⟨3470113,3755970⟩,
  ⟨3470047,3755909⟩,
  ⟨3469981,3755849⟩,
  ⟨3469916,3755788⟩,
  ⟨3469850,3755728⟩,
  ⟨3469785,3755667⟩,
  ⟨3469719,3755607⟩,
  ⟨3469654,3755546⟩,
  ⟨3469588,3755486⟩,
  ⟨3469523,3755425⟩,
  ⟨3469457,3755365⟩,
  ⟨3469392,3755304⟩,
  ⟨3469326,3755244⟩,
  ⟨3469261,3755183⟩,
  ⟨3469195,3755123⟩
]

theorem screenA142000Block08256_08288 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08256 screenA142000Boundary08288 screenA142000Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8256 screenA142000Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08288_08320 : List CellEndpoint := [
  ⟨3469130,3755062⟩,
  ⟨3469064,3755002⟩,
  ⟨3468999,3754942⟩,
  ⟨3468933,3754881⟩,
  ⟨3468868,3754821⟩,
  ⟨3468802,3754760⟩,
  ⟨3468737,3754700⟩,
  ⟨3468671,3754640⟩,
  ⟨3468606,3754579⟩,
  ⟨3468541,3754519⟩,
  ⟨3468475,3754458⟩,
  ⟨3468410,3754398⟩,
  ⟨3468344,3754338⟩,
  ⟨3468279,3754277⟩,
  ⟨3468214,3754217⟩,
  ⟨3468148,3754157⟩,
  ⟨3468083,3754096⟩,
  ⟨3468017,3754036⟩,
  ⟨3467952,3753976⟩,
  ⟨3467887,3753915⟩,
  ⟨3467821,3753855⟩,
  ⟨3467756,3753795⟩,
  ⟨3467691,3753734⟩,
  ⟨3467625,3753674⟩,
  ⟨3467560,3753614⟩,
  ⟨3467495,3753554⟩,
  ⟨3467429,3753493⟩,
  ⟨3467364,3753433⟩,
  ⟨3467299,3753373⟩,
  ⟨3467233,3753312⟩,
  ⟨3467168,3753252⟩,
  ⟨3467103,3753192⟩
]

theorem screenA142000Block08288_08320 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08288 screenA142000Boundary08320 screenA142000Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8288 screenA142000Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08320_08352 : List CellEndpoint := [
  ⟨3467038,3753132⟩,
  ⟨3466972,3753071⟩,
  ⟨3466907,3753011⟩,
  ⟨3466842,3752951⟩,
  ⟨3466777,3752891⟩,
  ⟨3466711,3752831⟩,
  ⟨3466646,3752770⟩,
  ⟨3466581,3752710⟩,
  ⟨3466516,3752650⟩,
  ⟨3466450,3752590⟩,
  ⟨3466385,3752530⟩,
  ⟨3466320,3752470⟩,
  ⟨3466255,3752409⟩,
  ⟨3466190,3752349⟩,
  ⟨3466124,3752289⟩,
  ⟨3466059,3752229⟩,
  ⟨3465994,3752169⟩,
  ⟨3465929,3752109⟩,
  ⟨3465864,3752049⟩,
  ⟨3465799,3751988⟩,
  ⟨3465733,3751928⟩,
  ⟨3465668,3751868⟩,
  ⟨3465603,3751808⟩,
  ⟨3465538,3751748⟩,
  ⟨3465473,3751688⟩,
  ⟨3465408,3751628⟩,
  ⟨3465343,3751568⟩,
  ⟨3465278,3751508⟩,
  ⟨3465212,3751448⟩,
  ⟨3465147,3751388⟩,
  ⟨3465082,3751328⟩,
  ⟨3465017,3751268⟩
]

theorem screenA142000Block08320_08352 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08320 screenA142000Boundary08352 screenA142000Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8320 screenA142000Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08352_08384 : List CellEndpoint := [
  ⟨3464952,3751207⟩,
  ⟨3464887,3751147⟩,
  ⟨3464822,3751087⟩,
  ⟨3464757,3751027⟩,
  ⟨3464692,3750967⟩,
  ⟨3464627,3750907⟩,
  ⟨3464562,3750847⟩,
  ⟨3464497,3750787⟩,
  ⟨3464432,3750727⟩,
  ⟨3464367,3750667⟩,
  ⟨3464302,3750607⟩,
  ⟨3464237,3750548⟩,
  ⟨3464172,3750488⟩,
  ⟨3464107,3750428⟩,
  ⟨3464042,3750368⟩,
  ⟨3463977,3750308⟩,
  ⟨3463912,3750248⟩,
  ⟨3463847,3750188⟩,
  ⟨3463782,3750128⟩,
  ⟨3463717,3750068⟩,
  ⟨3463652,3750008⟩,
  ⟨3463587,3749948⟩,
  ⟨3463522,3749888⟩,
  ⟨3463457,3749828⟩,
  ⟨3463392,3749769⟩,
  ⟨3463327,3749709⟩,
  ⟨3463262,3749649⟩,
  ⟨3463198,3749589⟩,
  ⟨3463133,3749529⟩,
  ⟨3463068,3749469⟩,
  ⟨3463003,3749409⟩,
  ⟨3462938,3749350⟩
]

theorem screenA142000Block08352_08384 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08352 screenA142000Boundary08384 screenA142000Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8352 screenA142000Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08384_08416 : List CellEndpoint := [
  ⟨3462873,3749290⟩,
  ⟨3462808,3749230⟩,
  ⟨3462743,3749170⟩,
  ⟨3462679,3749110⟩,
  ⟨3462614,3749050⟩,
  ⟨3462549,3748991⟩,
  ⟨3462484,3748931⟩,
  ⟨3462419,3748871⟩,
  ⟨3462354,3748811⟩,
  ⟨3462290,3748752⟩,
  ⟨3462225,3748692⟩,
  ⟨3462160,3748632⟩,
  ⟨3462095,3748572⟩,
  ⟨3462030,3748512⟩,
  ⟨3461966,3748453⟩,
  ⟨3461901,3748393⟩,
  ⟨3461836,3748333⟩,
  ⟨3461771,3748274⟩,
  ⟨3461707,3748214⟩,
  ⟨3461642,3748154⟩,
  ⟨3461577,3748094⟩,
  ⟨3461512,3748035⟩,
  ⟨3461448,3747975⟩,
  ⟨3461383,3747915⟩,
  ⟨3461318,3747856⟩,
  ⟨3461253,3747796⟩,
  ⟨3461189,3747736⟩,
  ⟨3461124,3747677⟩,
  ⟨3461059,3747617⟩,
  ⟨3460995,3747557⟩,
  ⟨3460930,3747498⟩,
  ⟨3460865,3747438⟩
]

theorem screenA142000Block08384_08416 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08384 screenA142000Boundary08416 screenA142000Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8384 screenA142000Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08416_08448 : List CellEndpoint := [
  ⟨3460801,3747378⟩,
  ⟨3460736,3747319⟩,
  ⟨3460671,3747259⟩,
  ⟨3460607,3747200⟩,
  ⟨3460542,3747140⟩,
  ⟨3460477,3747080⟩,
  ⟨3460413,3747021⟩,
  ⟨3460348,3746961⟩,
  ⟨3460283,3746902⟩,
  ⟨3460219,3746842⟩,
  ⟨3460154,3746782⟩,
  ⟨3460090,3746723⟩,
  ⟨3460025,3746663⟩,
  ⟨3459960,3746604⟩,
  ⟨3459896,3746544⟩,
  ⟨3459831,3746485⟩,
  ⟨3459767,3746425⟩,
  ⟨3459702,3746366⟩,
  ⟨3459638,3746306⟩,
  ⟨3459573,3746247⟩,
  ⟨3459509,3746187⟩,
  ⟨3459444,3746128⟩,
  ⟨3459380,3746068⟩,
  ⟨3459315,3746009⟩,
  ⟨3459250,3745949⟩,
  ⟨3459186,3745890⟩,
  ⟨3459121,3745830⟩,
  ⟨3459057,3745771⟩,
  ⟨3458992,3745711⟩,
  ⟨3458928,3745652⟩,
  ⟨3458864,3745592⟩,
  ⟨3458799,3745533⟩
]

theorem screenA142000Block08416_08448 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08416 screenA142000Boundary08448 screenA142000Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8416 screenA142000Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08448_08480 : List CellEndpoint := [
  ⟨3458735,3745473⟩,
  ⟨3458670,3745414⟩,
  ⟨3458606,3745355⟩,
  ⟨3458541,3745295⟩,
  ⟨3458477,3745236⟩,
  ⟨3458412,3745176⟩,
  ⟨3458348,3745117⟩,
  ⟨3458283,3745058⟩,
  ⟨3458219,3744998⟩,
  ⟨3458155,3744939⟩,
  ⟨3458090,3744879⟩,
  ⟨3458026,3744820⟩,
  ⟨3457961,3744761⟩,
  ⟨3457897,3744701⟩,
  ⟨3457833,3744642⟩,
  ⟨3457768,3744583⟩,
  ⟨3457704,3744523⟩,
  ⟨3457640,3744464⟩,
  ⟨3457575,3744405⟩,
  ⟨3457511,3744345⟩,
  ⟨3457447,3744286⟩,
  ⟨3457382,3744227⟩,
  ⟨3457318,3744168⟩,
  ⟨3457254,3744108⟩,
  ⟨3457189,3744049⟩,
  ⟨3457125,3743990⟩,
  ⟨3457061,3743930⟩,
  ⟨3456996,3743871⟩,
  ⟨3456932,3743812⟩,
  ⟨3456868,3743753⟩,
  ⟨3456803,3743693⟩,
  ⟨3456739,3743634⟩
]

theorem screenA142000Block08448_08480 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08448 screenA142000Boundary08480 screenA142000Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8448 screenA142000Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08480_08512 : List CellEndpoint := [
  ⟨3456675,3743575⟩,
  ⟨3456611,3743516⟩,
  ⟨3456546,3743456⟩,
  ⟨3456482,3743397⟩,
  ⟨3456418,3743338⟩,
  ⟨3456354,3743279⟩,
  ⟨3456289,3743220⟩,
  ⟨3456225,3743160⟩,
  ⟨3456161,3743101⟩,
  ⟨3456097,3743042⟩,
  ⟨3456033,3742983⟩,
  ⟨3455968,3742924⟩,
  ⟨3455904,3742865⟩,
  ⟨3455840,3742805⟩,
  ⟨3455776,3742746⟩,
  ⟨3455712,3742687⟩,
  ⟨3455647,3742628⟩,
  ⟨3455583,3742569⟩,
  ⟨3455519,3742510⟩,
  ⟨3455455,3742451⟩,
  ⟨3455391,3742391⟩,
  ⟨3455327,3742332⟩,
  ⟨3455263,3742273⟩,
  ⟨3455198,3742214⟩,
  ⟨3455134,3742155⟩,
  ⟨3455070,3742096⟩,
  ⟨3455006,3742037⟩,
  ⟨3454942,3741978⟩,
  ⟨3454878,3741919⟩,
  ⟨3454814,3741860⟩,
  ⟨3454750,3741801⟩,
  ⟨3454686,3741742⟩
]

theorem screenA142000Block08480_08512 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08480 screenA142000Boundary08512 screenA142000Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8480 screenA142000Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08512_08544 : List CellEndpoint := [
  ⟨3454622,3741683⟩,
  ⟨3454557,3741624⟩,
  ⟨3454493,3741565⟩,
  ⟨3454429,3741506⟩,
  ⟨3454365,3741446⟩,
  ⟨3454301,3741387⟩,
  ⟨3454237,3741328⟩,
  ⟨3454173,3741269⟩,
  ⟨3454109,3741210⟩,
  ⟨3454045,3741152⟩,
  ⟨3453981,3741093⟩,
  ⟨3453917,3741034⟩,
  ⟨3453853,3740975⟩,
  ⟨3453789,3740916⟩,
  ⟨3453725,3740857⟩,
  ⟨3453661,3740798⟩,
  ⟨3453597,3740739⟩,
  ⟨3453533,3740680⟩,
  ⟨3453469,3740621⟩,
  ⟨3453405,3740562⟩,
  ⟨3453341,3740503⟩,
  ⟨3453277,3740444⟩,
  ⟨3453214,3740385⟩,
  ⟨3453150,3740326⟩,
  ⟨3453086,3740267⟩,
  ⟨3453022,3740209⟩,
  ⟨3452958,3740150⟩,
  ⟨3452894,3740091⟩,
  ⟨3452830,3740032⟩,
  ⟨3452766,3739973⟩,
  ⟨3452702,3739914⟩,
  ⟨3452638,3739855⟩
]

theorem screenA142000Block08512_08544 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08512 screenA142000Boundary08544 screenA142000Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8512 screenA142000Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08544_08576 : List CellEndpoint := [
  ⟨3452575,3739797⟩,
  ⟨3452511,3739738⟩,
  ⟨3452447,3739679⟩,
  ⟨3452383,3739620⟩,
  ⟨3452319,3739561⟩,
  ⟨3452255,3739502⟩,
  ⟨3452191,3739444⟩,
  ⟨3452128,3739385⟩,
  ⟨3452064,3739326⟩,
  ⟨3452000,3739267⟩,
  ⟨3451936,3739208⟩,
  ⟨3451872,3739150⟩,
  ⟨3451809,3739091⟩,
  ⟨3451745,3739032⟩,
  ⟨3451681,3738973⟩,
  ⟨3451617,3738915⟩,
  ⟨3451553,3738856⟩,
  ⟨3451490,3738797⟩,
  ⟨3451426,3738738⟩,
  ⟨3451362,3738680⟩,
  ⟨3451298,3738621⟩,
  ⟨3451235,3738562⟩,
  ⟨3451171,3738503⟩,
  ⟨3451107,3738445⟩,
  ⟨3451043,3738386⟩,
  ⟨3450980,3738327⟩,
  ⟨3450916,3738269⟩,
  ⟨3450852,3738210⟩,
  ⟨3450789,3738151⟩,
  ⟨3450725,3738093⟩,
  ⟨3450661,3738034⟩,
  ⟨3450597,3737975⟩
]

theorem screenA142000Block08544_08576 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08544 screenA142000Boundary08576 screenA142000Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8544 screenA142000Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08576_08608 : List CellEndpoint := [
  ⟨3450534,3737917⟩,
  ⟨3450470,3737858⟩,
  ⟨3450406,3737799⟩,
  ⟨3450343,3737741⟩,
  ⟨3450279,3737682⟩,
  ⟨3450215,3737624⟩,
  ⟨3450152,3737565⟩,
  ⟨3450088,3737506⟩,
  ⟨3450024,3737448⟩,
  ⟨3449961,3737389⟩,
  ⟨3449897,3737331⟩,
  ⟨3449834,3737272⟩,
  ⟨3449770,3737213⟩,
  ⟨3449706,3737155⟩,
  ⟨3449643,3737096⟩,
  ⟨3449579,3737038⟩,
  ⟨3449516,3736979⟩,
  ⟨3449452,3736921⟩,
  ⟨3449388,3736862⟩,
  ⟨3449325,3736803⟩,
  ⟨3449261,3736745⟩,
  ⟨3449198,3736686⟩,
  ⟨3449134,3736628⟩,
  ⟨3449071,3736569⟩,
  ⟨3449007,3736511⟩,
  ⟨3448944,3736452⟩,
  ⟨3448880,3736394⟩,
  ⟨3448817,3736335⟩,
  ⟨3448753,3736277⟩,
  ⟨3448690,3736218⟩,
  ⟨3448626,3736160⟩,
  ⟨3448563,3736101⟩
]

theorem screenA142000Block08576_08608 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08576 screenA142000Boundary08608 screenA142000Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8576 screenA142000Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08608_08640 : List CellEndpoint := [
  ⟨3448499,3736043⟩,
  ⟨3448436,3735985⟩,
  ⟨3448372,3735926⟩,
  ⟨3448309,3735868⟩,
  ⟨3448245,3735809⟩,
  ⟨3448182,3735751⟩,
  ⟨3448118,3735692⟩,
  ⟨3448055,3735634⟩,
  ⟨3447991,3735576⟩,
  ⟨3447928,3735517⟩,
  ⟨3447865,3735459⟩,
  ⟨3447801,3735400⟩,
  ⟨3447738,3735342⟩,
  ⟨3447674,3735284⟩,
  ⟨3447611,3735225⟩,
  ⟨3447547,3735167⟩,
  ⟨3447484,3735109⟩,
  ⟨3447421,3735050⟩,
  ⟨3447357,3734992⟩,
  ⟨3447294,3734933⟩,
  ⟨3447231,3734875⟩,
  ⟨3447167,3734817⟩,
  ⟨3447104,3734758⟩,
  ⟨3447040,3734700⟩,
  ⟨3446977,3734642⟩,
  ⟨3446914,3734583⟩,
  ⟨3446850,3734525⟩,
  ⟨3446787,3734467⟩,
  ⟨3446724,3734409⟩,
  ⟨3446660,3734350⟩,
  ⟨3446597,3734292⟩,
  ⟨3446534,3734234⟩
]

theorem screenA142000Block08608_08640 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08608 screenA142000Boundary08640 screenA142000Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8608 screenA142000Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08640_08672 : List CellEndpoint := [
  ⟨3446471,3734175⟩,
  ⟨3446407,3734117⟩,
  ⟨3446344,3734059⟩,
  ⟨3446281,3734001⟩,
  ⟨3446217,3733942⟩,
  ⟨3446154,3733884⟩,
  ⟨3446091,3733826⟩,
  ⟨3446028,3733768⟩,
  ⟨3445964,3733710⟩,
  ⟨3445901,3733651⟩,
  ⟨3445838,3733593⟩,
  ⟨3445775,3733535⟩,
  ⟨3445712,3733477⟩,
  ⟨3445648,3733419⟩,
  ⟨3445585,3733360⟩,
  ⟨3445522,3733302⟩,
  ⟨3445459,3733244⟩,
  ⟨3445396,3733186⟩,
  ⟨3445332,3733128⟩,
  ⟨3445269,3733070⟩,
  ⟨3445206,3733011⟩,
  ⟨3445143,3732953⟩,
  ⟨3445080,3732895⟩,
  ⟨3445016,3732837⟩,
  ⟨3444953,3732779⟩,
  ⟨3444890,3732721⟩,
  ⟨3444827,3732663⟩,
  ⟨3444764,3732604⟩,
  ⟨3444701,3732546⟩,
  ⟨3444638,3732488⟩,
  ⟨3444574,3732430⟩,
  ⟨3444511,3732372⟩
]

theorem screenA142000Block08640_08672 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08640 screenA142000Boundary08672 screenA142000Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8640 screenA142000Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08672_08704 : List CellEndpoint := [
  ⟨3444448,3732314⟩,
  ⟨3444385,3732256⟩,
  ⟨3444322,3732198⟩,
  ⟨3444259,3732140⟩,
  ⟨3444196,3732082⟩,
  ⟨3444133,3732024⟩,
  ⟨3444070,3731966⟩,
  ⟨3444007,3731908⟩,
  ⟨3443944,3731850⟩,
  ⟨3443881,3731792⟩,
  ⟨3443818,3731734⟩,
  ⟨3443754,3731676⟩,
  ⟨3443691,3731618⟩,
  ⟨3443628,3731560⟩,
  ⟨3443565,3731502⟩,
  ⟨3443502,3731444⟩,
  ⟨3443439,3731386⟩,
  ⟨3443376,3731328⟩,
  ⟨3443313,3731270⟩,
  ⟨3443250,3731212⟩,
  ⟨3443187,3731154⟩,
  ⟨3443124,3731096⟩,
  ⟨3443061,3731038⟩,
  ⟨3442998,3730980⟩,
  ⟨3442935,3730922⟩,
  ⟨3442873,3730864⟩,
  ⟨3442810,3730806⟩,
  ⟨3442747,3730748⟩,
  ⟨3442684,3730690⟩,
  ⟨3442621,3730632⟩,
  ⟨3442558,3730574⟩,
  ⟨3442495,3730516⟩
]

theorem screenA142000Block08672_08704 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08672 screenA142000Boundary08704 screenA142000Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 8672 screenA142000Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows08192_08256 : List CellEndpoint := screenA142000Rows08192_08224++screenA142000Rows08224_08256
theorem screenA142000Block08192_08256 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08192 screenA142000Boundary08256 screenA142000Rows08192_08256 :=
  screenA142000Block08192_08224.append screenA142000Block08224_08256

def screenA142000Rows08256_08320 : List CellEndpoint := screenA142000Rows08256_08288++screenA142000Rows08288_08320
theorem screenA142000Block08256_08320 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08256 screenA142000Boundary08320 screenA142000Rows08256_08320 :=
  screenA142000Block08256_08288.append screenA142000Block08288_08320

def screenA142000Rows08192_08320 : List CellEndpoint := screenA142000Rows08192_08256++screenA142000Rows08256_08320
theorem screenA142000Block08192_08320 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08192 screenA142000Boundary08320 screenA142000Rows08192_08320 :=
  screenA142000Block08192_08256.append screenA142000Block08256_08320

def screenA142000Rows08320_08384 : List CellEndpoint := screenA142000Rows08320_08352++screenA142000Rows08352_08384
theorem screenA142000Block08320_08384 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08320 screenA142000Boundary08384 screenA142000Rows08320_08384 :=
  screenA142000Block08320_08352.append screenA142000Block08352_08384

def screenA142000Rows08384_08448 : List CellEndpoint := screenA142000Rows08384_08416++screenA142000Rows08416_08448
theorem screenA142000Block08384_08448 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08384 screenA142000Boundary08448 screenA142000Rows08384_08448 :=
  screenA142000Block08384_08416.append screenA142000Block08416_08448

def screenA142000Rows08320_08448 : List CellEndpoint := screenA142000Rows08320_08384++screenA142000Rows08384_08448
theorem screenA142000Block08320_08448 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08320 screenA142000Boundary08448 screenA142000Rows08320_08448 :=
  screenA142000Block08320_08384.append screenA142000Block08384_08448

def screenA142000Rows08192_08448 : List CellEndpoint := screenA142000Rows08192_08320++screenA142000Rows08320_08448
theorem screenA142000Block08192_08448 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08192 screenA142000Boundary08448 screenA142000Rows08192_08448 :=
  screenA142000Block08192_08320.append screenA142000Block08320_08448

def screenA142000Rows08448_08512 : List CellEndpoint := screenA142000Rows08448_08480++screenA142000Rows08480_08512
theorem screenA142000Block08448_08512 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08448 screenA142000Boundary08512 screenA142000Rows08448_08512 :=
  screenA142000Block08448_08480.append screenA142000Block08480_08512

def screenA142000Rows08512_08576 : List CellEndpoint := screenA142000Rows08512_08544++screenA142000Rows08544_08576
theorem screenA142000Block08512_08576 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08512 screenA142000Boundary08576 screenA142000Rows08512_08576 :=
  screenA142000Block08512_08544.append screenA142000Block08544_08576

def screenA142000Rows08448_08576 : List CellEndpoint := screenA142000Rows08448_08512++screenA142000Rows08512_08576
theorem screenA142000Block08448_08576 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08448 screenA142000Boundary08576 screenA142000Rows08448_08576 :=
  screenA142000Block08448_08512.append screenA142000Block08512_08576

def screenA142000Rows08576_08640 : List CellEndpoint := screenA142000Rows08576_08608++screenA142000Rows08608_08640
theorem screenA142000Block08576_08640 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08576 screenA142000Boundary08640 screenA142000Rows08576_08640 :=
  screenA142000Block08576_08608.append screenA142000Block08608_08640

def screenA142000Rows08640_08704 : List CellEndpoint := screenA142000Rows08640_08672++screenA142000Rows08672_08704
theorem screenA142000Block08640_08704 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08640 screenA142000Boundary08704 screenA142000Rows08640_08704 :=
  screenA142000Block08640_08672.append screenA142000Block08672_08704

def screenA142000Rows08576_08704 : List CellEndpoint := screenA142000Rows08576_08640++screenA142000Rows08640_08704
theorem screenA142000Block08576_08704 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08576 screenA142000Boundary08704 screenA142000Rows08576_08704 :=
  screenA142000Block08576_08640.append screenA142000Block08640_08704

def screenA142000Rows08448_08704 : List CellEndpoint := screenA142000Rows08448_08576++screenA142000Rows08576_08704
theorem screenA142000Block08448_08704 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08448 screenA142000Boundary08704 screenA142000Rows08448_08704 :=
  screenA142000Block08448_08576.append screenA142000Block08576_08704

def screenA142000Rows08192_08704 : List CellEndpoint := screenA142000Rows08192_08448++screenA142000Rows08448_08704
theorem screenA142000Block08192_08704 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08192 screenA142000Boundary08704 screenA142000Rows08192_08704 :=
  screenA142000Block08192_08448.append screenA142000Block08448_08704

end V8.RealModel.ScreenGrid
