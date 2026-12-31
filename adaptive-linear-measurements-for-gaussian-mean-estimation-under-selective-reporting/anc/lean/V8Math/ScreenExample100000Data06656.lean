import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows06656_06688 : List CellEndpoint := [
  ⟨3488367,3772512⟩,
  ⟨3488287,3772438⟩,
  ⟨3488206,3772363⟩,
  ⟨3488125,3772288⟩,
  ⟨3488044,3772213⟩,
  ⟨3487964,3772138⟩,
  ⟨3487883,3772063⟩,
  ⟨3487802,3771988⟩,
  ⟨3487722,3771913⟩,
  ⟨3487641,3771838⟩,
  ⟨3487560,3771763⟩,
  ⟨3487479,3771689⟩,
  ⟨3487399,3771614⟩,
  ⟨3487318,3771539⟩,
  ⟨3487238,3771464⟩,
  ⟨3487157,3771389⟩,
  ⟨3487076,3771315⟩,
  ⟨3486996,3771240⟩,
  ⟨3486915,3771165⟩,
  ⟨3486834,3771090⟩,
  ⟨3486754,3771015⟩,
  ⟨3486673,3770941⟩,
  ⟨3486593,3770866⟩,
  ⟨3486512,3770791⟩,
  ⟨3486432,3770717⟩,
  ⟨3486351,3770642⟩,
  ⟨3486271,3770567⟩,
  ⟨3486190,3770492⟩,
  ⟨3486110,3770418⟩,
  ⟨3486029,3770343⟩,
  ⟨3485949,3770268⟩,
  ⟨3485868,3770194⟩
]

theorem screenExample100000Block06656_06688 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06656 screenExample100000Boundary06688 screenExample100000Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6656 screenExample100000Rows06656_06688 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06688_06720 : List CellEndpoint := [
  ⟨3485788,3770119⟩,
  ⟨3485707,3770045⟩,
  ⟨3485627,3769970⟩,
  ⟨3485546,3769895⟩,
  ⟨3485466,3769821⟩,
  ⟨3485386,3769746⟩,
  ⟨3485305,3769672⟩,
  ⟨3485225,3769597⟩,
  ⟨3485144,3769522⟩,
  ⟨3485064,3769448⟩,
  ⟨3484984,3769373⟩,
  ⟨3484903,3769299⟩,
  ⟨3484823,3769224⟩,
  ⟨3484743,3769150⟩,
  ⟨3484662,3769075⟩,
  ⟨3484582,3769001⟩,
  ⟨3484502,3768926⟩,
  ⟨3484421,3768852⟩,
  ⟨3484341,3768777⟩,
  ⟨3484261,3768703⟩,
  ⟨3484181,3768629⟩,
  ⟨3484100,3768554⟩,
  ⟨3484020,3768480⟩,
  ⟨3483940,3768405⟩,
  ⟨3483860,3768331⟩,
  ⟨3483779,3768256⟩,
  ⟨3483699,3768182⟩,
  ⟨3483619,3768108⟩,
  ⟨3483539,3768033⟩,
  ⟨3483459,3767959⟩,
  ⟨3483378,3767885⟩,
  ⟨3483298,3767810⟩
]

theorem screenExample100000Block06688_06720 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06688 screenExample100000Boundary06720 screenExample100000Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6688 screenExample100000Rows06688_06720 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06720_06752 : List CellEndpoint := [
  ⟨3483218,3767736⟩,
  ⟨3483138,3767662⟩,
  ⟨3483058,3767587⟩,
  ⟨3482978,3767513⟩,
  ⟨3482898,3767439⟩,
  ⟨3482818,3767365⟩,
  ⟨3482738,3767290⟩,
  ⟨3482657,3767216⟩,
  ⟨3482577,3767142⟩,
  ⟨3482497,3767068⟩,
  ⟨3482417,3766993⟩,
  ⟨3482337,3766919⟩,
  ⟨3482257,3766845⟩,
  ⟨3482177,3766771⟩,
  ⟨3482097,3766697⟩,
  ⟨3482017,3766622⟩,
  ⟨3481937,3766548⟩,
  ⟨3481857,3766474⟩,
  ⟨3481777,3766400⟩,
  ⟨3481697,3766326⟩,
  ⟨3481617,3766252⟩,
  ⟨3481537,3766178⟩,
  ⟨3481457,3766103⟩,
  ⟨3481378,3766029⟩,
  ⟨3481298,3765955⟩,
  ⟨3481218,3765881⟩,
  ⟨3481138,3765807⟩,
  ⟨3481058,3765733⟩,
  ⟨3480978,3765659⟩,
  ⟨3480898,3765585⟩,
  ⟨3480818,3765511⟩,
  ⟨3480739,3765437⟩
]

theorem screenExample100000Block06720_06752 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06720 screenExample100000Boundary06752 screenExample100000Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6720 screenExample100000Rows06720_06752 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06752_06784 : List CellEndpoint := [
  ⟨3480659,3765363⟩,
  ⟨3480579,3765289⟩,
  ⟨3480499,3765215⟩,
  ⟨3480419,3765141⟩,
  ⟨3480340,3765067⟩,
  ⟨3480260,3764993⟩,
  ⟨3480180,3764919⟩,
  ⟨3480100,3764845⟩,
  ⟨3480021,3764771⟩,
  ⟨3479941,3764697⟩,
  ⟨3479861,3764623⟩,
  ⟨3479781,3764549⟩,
  ⟨3479702,3764475⟩,
  ⟨3479622,3764402⟩,
  ⟨3479542,3764328⟩,
  ⟨3479463,3764254⟩,
  ⟨3479383,3764180⟩,
  ⟨3479303,3764106⟩,
  ⟨3479224,3764032⟩,
  ⟨3479144,3763958⟩,
  ⟨3479064,3763885⟩,
  ⟨3478985,3763811⟩,
  ⟨3478905,3763737⟩,
  ⟨3478825,3763663⟩,
  ⟨3478746,3763589⟩,
  ⟨3478666,3763516⟩,
  ⟨3478587,3763442⟩,
  ⟨3478507,3763368⟩,
  ⟨3478428,3763294⟩,
  ⟨3478348,3763221⟩,
  ⟨3478269,3763147⟩,
  ⟨3478189,3763073⟩
]

theorem screenExample100000Block06752_06784 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06752 screenExample100000Boundary06784 screenExample100000Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6752 screenExample100000Rows06752_06784 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06784_06816 : List CellEndpoint := [
  ⟨3478110,3763000⟩,
  ⟨3478030,3762926⟩,
  ⟨3477951,3762852⟩,
  ⟨3477871,3762778⟩,
  ⟨3477792,3762705⟩,
  ⟨3477712,3762631⟩,
  ⟨3477633,3762558⟩,
  ⟨3477553,3762484⟩,
  ⟨3477474,3762410⟩,
  ⟨3477394,3762337⟩,
  ⟨3477315,3762263⟩,
  ⟨3477236,3762189⟩,
  ⟨3477156,3762116⟩,
  ⟨3477077,3762042⟩,
  ⟨3476997,3761969⟩,
  ⟨3476918,3761895⟩,
  ⟨3476839,3761822⟩,
  ⟨3476759,3761748⟩,
  ⟨3476680,3761675⟩,
  ⟨3476601,3761601⟩,
  ⟨3476521,3761527⟩,
  ⟨3476442,3761454⟩,
  ⟨3476363,3761380⟩,
  ⟨3476283,3761307⟩,
  ⟨3476204,3761234⟩,
  ⟨3476125,3761160⟩,
  ⟨3476046,3761087⟩,
  ⟨3475966,3761013⟩,
  ⟨3475887,3760940⟩,
  ⟨3475808,3760866⟩,
  ⟨3475729,3760793⟩,
  ⟨3475650,3760719⟩
]

theorem screenExample100000Block06784_06816 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06784 screenExample100000Boundary06816 screenExample100000Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6784 screenExample100000Rows06784_06816 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06816_06848 : List CellEndpoint := [
  ⟨3475570,3760646⟩,
  ⟨3475491,3760573⟩,
  ⟨3475412,3760499⟩,
  ⟨3475333,3760426⟩,
  ⟨3475254,3760353⟩,
  ⟨3475174,3760279⟩,
  ⟨3475095,3760206⟩,
  ⟨3475016,3760133⟩,
  ⟨3474937,3760059⟩,
  ⟨3474858,3759986⟩,
  ⟨3474779,3759913⟩,
  ⟨3474700,3759839⟩,
  ⟨3474621,3759766⟩,
  ⟨3474542,3759693⟩,
  ⟨3474463,3759619⟩,
  ⟨3474384,3759546⟩,
  ⟨3474304,3759473⟩,
  ⟨3474225,3759400⟩,
  ⟨3474146,3759326⟩,
  ⟨3474067,3759253⟩,
  ⟨3473988,3759180⟩,
  ⟨3473909,3759107⟩,
  ⟨3473830,3759034⟩,
  ⟨3473751,3758960⟩,
  ⟨3473672,3758887⟩,
  ⟨3473594,3758814⟩,
  ⟨3473515,3758741⟩,
  ⟨3473436,3758668⟩,
  ⟨3473357,3758595⟩,
  ⟨3473278,3758522⟩,
  ⟨3473199,3758448⟩,
  ⟨3473120,3758375⟩
]

theorem screenExample100000Block06816_06848 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06816 screenExample100000Boundary06848 screenExample100000Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6816 screenExample100000Rows06816_06848 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06848_06880 : List CellEndpoint := [
  ⟨3473041,3758302⟩,
  ⟨3472962,3758229⟩,
  ⟨3472883,3758156⟩,
  ⟨3472804,3758083⟩,
  ⟨3472726,3758010⟩,
  ⟨3472647,3757937⟩,
  ⟨3472568,3757864⟩,
  ⟨3472489,3757791⟩,
  ⟨3472410,3757718⟩,
  ⟨3472331,3757645⟩,
  ⟨3472253,3757572⟩,
  ⟨3472174,3757499⟩,
  ⟨3472095,3757426⟩,
  ⟨3472016,3757353⟩,
  ⟨3471938,3757280⟩,
  ⟨3471859,3757207⟩,
  ⟨3471780,3757134⟩,
  ⟨3471701,3757061⟩,
  ⟨3471623,3756988⟩,
  ⟨3471544,3756915⟩,
  ⟨3471465,3756842⟩,
  ⟨3471387,3756769⟩,
  ⟨3471308,3756697⟩,
  ⟨3471229,3756624⟩,
  ⟨3471151,3756551⟩,
  ⟨3471072,3756478⟩,
  ⟨3470993,3756405⟩,
  ⟨3470915,3756332⟩,
  ⟨3470836,3756259⟩,
  ⟨3470757,3756187⟩,
  ⟨3470679,3756114⟩,
  ⟨3470600,3756041⟩
]

theorem screenExample100000Block06848_06880 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06848 screenExample100000Boundary06880 screenExample100000Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6848 screenExample100000Rows06848_06880 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06880_06912 : List CellEndpoint := [
  ⟨3470522,3755968⟩,
  ⟨3470443,3755895⟩,
  ⟨3470364,3755823⟩,
  ⟨3470286,3755750⟩,
  ⟨3470207,3755677⟩,
  ⟨3470129,3755604⟩,
  ⟨3470050,3755532⟩,
  ⟨3469972,3755459⟩,
  ⟨3469893,3755386⟩,
  ⟨3469815,3755313⟩,
  ⟨3469736,3755241⟩,
  ⟨3469658,3755168⟩,
  ⟨3469579,3755095⟩,
  ⟨3469501,3755023⟩,
  ⟨3469422,3754950⟩,
  ⟨3469344,3754877⟩,
  ⟨3469265,3754805⟩,
  ⟨3469187,3754732⟩,
  ⟨3469109,3754659⟩,
  ⟨3469030,3754587⟩,
  ⟨3468952,3754514⟩,
  ⟨3468873,3754442⟩,
  ⟨3468795,3754369⟩,
  ⟨3468717,3754296⟩,
  ⟨3468638,3754224⟩,
  ⟨3468560,3754151⟩,
  ⟨3468482,3754079⟩,
  ⟨3468403,3754006⟩,
  ⟨3468325,3753934⟩,
  ⟨3468247,3753861⟩,
  ⟨3468168,3753789⟩,
  ⟨3468090,3753716⟩
]

theorem screenExample100000Block06880_06912 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06880 screenExample100000Boundary06912 screenExample100000Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6880 screenExample100000Rows06880_06912 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06656_06720 : List CellEndpoint := screenExample100000Rows06656_06688++screenExample100000Rows06688_06720
theorem screenExample100000Block06656_06720 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06656 screenExample100000Boundary06720 screenExample100000Rows06656_06720 :=
  screenExample100000Block06656_06688.append screenExample100000Block06688_06720

def screenExample100000Rows06720_06784 : List CellEndpoint := screenExample100000Rows06720_06752++screenExample100000Rows06752_06784
theorem screenExample100000Block06720_06784 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06720 screenExample100000Boundary06784 screenExample100000Rows06720_06784 :=
  screenExample100000Block06720_06752.append screenExample100000Block06752_06784

def screenExample100000Rows06656_06784 : List CellEndpoint := screenExample100000Rows06656_06720++screenExample100000Rows06720_06784
theorem screenExample100000Block06656_06784 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06656 screenExample100000Boundary06784 screenExample100000Rows06656_06784 :=
  screenExample100000Block06656_06720.append screenExample100000Block06720_06784

def screenExample100000Rows06784_06848 : List CellEndpoint := screenExample100000Rows06784_06816++screenExample100000Rows06816_06848
theorem screenExample100000Block06784_06848 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06784 screenExample100000Boundary06848 screenExample100000Rows06784_06848 :=
  screenExample100000Block06784_06816.append screenExample100000Block06816_06848

def screenExample100000Rows06848_06912 : List CellEndpoint := screenExample100000Rows06848_06880++screenExample100000Rows06880_06912
theorem screenExample100000Block06848_06912 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06848 screenExample100000Boundary06912 screenExample100000Rows06848_06912 :=
  screenExample100000Block06848_06880.append screenExample100000Block06880_06912

def screenExample100000Rows06784_06912 : List CellEndpoint := screenExample100000Rows06784_06848++screenExample100000Rows06848_06912
theorem screenExample100000Block06784_06912 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06784 screenExample100000Boundary06912 screenExample100000Rows06784_06912 :=
  screenExample100000Block06784_06848.append screenExample100000Block06848_06912

def screenExample100000Rows06656_06912 : List CellEndpoint := screenExample100000Rows06656_06784++screenExample100000Rows06784_06912
theorem screenExample100000Block06656_06912 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06656 screenExample100000Boundary06912 screenExample100000Rows06656_06912 :=
  screenExample100000Block06656_06784.append screenExample100000Block06784_06912

end V8.RealModel.ScreenGrid
