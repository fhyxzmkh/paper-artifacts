import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows14848_14880 : List CellEndpoint := [
  ⟨3027065,3358710⟩,
  ⟨3027021,3358673⟩,
  ⟨3026978,3358636⟩,
  ⟨3026934,3358599⟩,
  ⟨3026891,3358562⟩,
  ⟨3026847,3358524⟩,
  ⟨3026804,3358487⟩,
  ⟨3026760,3358450⟩,
  ⟨3026717,3358413⟩,
  ⟨3026673,3358375⟩,
  ⟨3026630,3358338⟩,
  ⟨3026587,3358301⟩,
  ⟨3026543,3358264⟩,
  ⟨3026500,3358227⟩,
  ⟨3026456,3358189⟩,
  ⟨3026413,3358152⟩,
  ⟨3026369,3358115⟩,
  ⟨3026326,3358078⟩,
  ⟨3026282,3358041⟩,
  ⟨3026239,3358004⟩,
  ⟨3026195,3357966⟩,
  ⟨3026152,3357929⟩,
  ⟨3026109,3357892⟩,
  ⟨3026065,3357855⟩,
  ⟨3026022,3357818⟩,
  ⟨3025978,3357780⟩,
  ⟨3025935,3357743⟩,
  ⟨3025891,3357706⟩,
  ⟨3025848,3357669⟩,
  ⟨3025804,3357632⟩,
  ⟨3025761,3357595⟩,
  ⟨3025718,3357557⟩
]

theorem screenA102700Block14848_14880 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14848 screenA102700Boundary14880 screenA102700Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14848 screenA102700Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14880_14912 : List CellEndpoint := [
  ⟨3025674,3357520⟩,
  ⟨3025631,3357483⟩,
  ⟨3025587,3357446⟩,
  ⟨3025544,3357409⟩,
  ⟨3025500,3357372⟩,
  ⟨3025457,3357335⟩,
  ⟨3025414,3357297⟩,
  ⟨3025370,3357260⟩,
  ⟨3025327,3357223⟩,
  ⟨3025283,3357186⟩,
  ⟨3025240,3357149⟩,
  ⟨3025197,3357112⟩,
  ⟨3025153,3357075⟩,
  ⟨3025110,3357037⟩,
  ⟨3025066,3357000⟩,
  ⟨3025023,3356963⟩,
  ⟨3024980,3356926⟩,
  ⟨3024936,3356889⟩,
  ⟨3024893,3356852⟩,
  ⟨3024849,3356815⟩,
  ⟨3024806,3356778⟩,
  ⟨3024763,3356740⟩,
  ⟨3024719,3356703⟩,
  ⟨3024676,3356666⟩,
  ⟨3024633,3356629⟩,
  ⟨3024589,3356592⟩,
  ⟨3024546,3356555⟩,
  ⟨3024502,3356518⟩,
  ⟨3024459,3356481⟩,
  ⟨3024416,3356444⟩,
  ⟨3024372,3356407⟩,
  ⟨3024329,3356369⟩
]

theorem screenA102700Block14880_14912 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14880 screenA102700Boundary14912 screenA102700Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14880 screenA102700Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14912_14944 : List CellEndpoint := [
  ⟨3024286,3356332⟩,
  ⟨3024242,3356295⟩,
  ⟨3024199,3356258⟩,
  ⟨3024155,3356221⟩,
  ⟨3024112,3356184⟩,
  ⟨3024069,3356147⟩,
  ⟨3024025,3356110⟩,
  ⟨3023982,3356073⟩,
  ⟨3023939,3356036⟩,
  ⟨3023895,3355999⟩,
  ⟨3023852,3355962⟩,
  ⟨3023809,3355924⟩,
  ⟨3023765,3355887⟩,
  ⟨3023722,3355850⟩,
  ⟨3023679,3355813⟩,
  ⟨3023635,3355776⟩,
  ⟨3023592,3355739⟩,
  ⟨3023549,3355702⟩,
  ⟨3023505,3355665⟩,
  ⟨3023462,3355628⟩,
  ⟨3023419,3355591⟩,
  ⟨3023375,3355554⟩,
  ⟨3023332,3355517⟩,
  ⟨3023289,3355480⟩,
  ⟨3023245,3355443⟩,
  ⟨3023202,3355406⟩,
  ⟨3023159,3355369⟩,
  ⟨3023115,3355332⟩,
  ⟨3023072,3355295⟩,
  ⟨3023029,3355258⟩,
  ⟨3022986,3355221⟩,
  ⟨3022942,3355184⟩
]

theorem screenA102700Block14912_14944 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14912 screenA102700Boundary14944 screenA102700Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14912 screenA102700Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14944_14976 : List CellEndpoint := [
  ⟨3022899,3355147⟩,
  ⟨3022856,3355110⟩,
  ⟨3022812,3355073⟩,
  ⟨3022769,3355036⟩,
  ⟨3022726,3354999⟩,
  ⟨3022682,3354962⟩,
  ⟨3022639,3354924⟩,
  ⟨3022596,3354887⟩,
  ⟨3022553,3354850⟩,
  ⟨3022509,3354813⟩,
  ⟨3022466,3354776⟩,
  ⟨3022423,3354739⟩,
  ⟨3022379,3354702⟩,
  ⟨3022336,3354665⟩,
  ⟨3022293,3354628⟩,
  ⟨3022250,3354592⟩,
  ⟨3022206,3354555⟩,
  ⟨3022163,3354518⟩,
  ⟨3022120,3354481⟩,
  ⟨3022077,3354444⟩,
  ⟨3022033,3354407⟩,
  ⟨3021990,3354370⟩,
  ⟨3021947,3354333⟩,
  ⟨3021904,3354296⟩,
  ⟨3021860,3354259⟩,
  ⟨3021817,3354222⟩,
  ⟨3021774,3354185⟩,
  ⟨3021731,3354148⟩,
  ⟨3021687,3354111⟩,
  ⟨3021644,3354074⟩,
  ⟨3021601,3354037⟩,
  ⟨3021558,3354000⟩
]

theorem screenA102700Block14944_14976 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14944 screenA102700Boundary14976 screenA102700Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14944 screenA102700Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14976_15008 : List CellEndpoint := [
  ⟨3021514,3353963⟩,
  ⟨3021471,3353926⟩,
  ⟨3021428,3353889⟩,
  ⟨3021385,3353852⟩,
  ⟨3021341,3353815⟩,
  ⟨3021298,3353778⟩,
  ⟨3021255,3353741⟩,
  ⟨3021212,3353704⟩,
  ⟨3021169,3353667⟩,
  ⟨3021125,3353630⟩,
  ⟨3021082,3353594⟩,
  ⟨3021039,3353557⟩,
  ⟨3020996,3353520⟩,
  ⟨3020953,3353483⟩,
  ⟨3020909,3353446⟩,
  ⟨3020866,3353409⟩,
  ⟨3020823,3353372⟩,
  ⟨3020780,3353335⟩,
  ⟨3020737,3353298⟩,
  ⟨3020693,3353261⟩,
  ⟨3020650,3353224⟩,
  ⟨3020607,3353187⟩,
  ⟨3020564,3353151⟩,
  ⟨3020521,3353114⟩,
  ⟨3020477,3353077⟩,
  ⟨3020434,3353040⟩,
  ⟨3020391,3353003⟩,
  ⟨3020348,3352966⟩,
  ⟨3020305,3352929⟩,
  ⟨3020262,3352892⟩,
  ⟨3020218,3352855⟩,
  ⟨3020175,3352818⟩
]

theorem screenA102700Block14976_15008 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14976 screenA102700Boundary15008 screenA102700Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 14976 screenA102700Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15008_15040 : List CellEndpoint := [
  ⟨3020132,3352782⟩,
  ⟨3020089,3352745⟩,
  ⟨3020046,3352708⟩,
  ⟨3020002,3352671⟩,
  ⟨3019959,3352634⟩,
  ⟨3019916,3352597⟩,
  ⟨3019873,3352560⟩,
  ⟨3019830,3352523⟩,
  ⟨3019787,3352487⟩,
  ⟨3019744,3352450⟩,
  ⟨3019700,3352413⟩,
  ⟨3019657,3352376⟩,
  ⟨3019614,3352339⟩,
  ⟨3019571,3352302⟩,
  ⟨3019528,3352265⟩,
  ⟨3019485,3352229⟩,
  ⟨3019442,3352192⟩,
  ⟨3019398,3352155⟩,
  ⟨3019355,3352118⟩,
  ⟨3019312,3352081⟩,
  ⟨3019269,3352044⟩,
  ⟨3019226,3352007⟩,
  ⟨3019183,3351971⟩,
  ⟨3019140,3351934⟩,
  ⟨3019097,3351897⟩,
  ⟨3019053,3351860⟩,
  ⟨3019010,3351823⟩,
  ⟨3018967,3351786⟩,
  ⟨3018924,3351750⟩,
  ⟨3018881,3351713⟩,
  ⟨3018838,3351676⟩,
  ⟨3018795,3351639⟩
]

theorem screenA102700Block15008_15040 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15008 screenA102700Boundary15040 screenA102700Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15008 screenA102700Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15040_15072 : List CellEndpoint := [
  ⟨3018752,3351602⟩,
  ⟨3018709,3351565⟩,
  ⟨3018665,3351529⟩,
  ⟨3018622,3351492⟩,
  ⟨3018579,3351455⟩,
  ⟨3018536,3351418⟩,
  ⟨3018493,3351381⟩,
  ⟨3018450,3351345⟩,
  ⟨3018407,3351308⟩,
  ⟨3018364,3351271⟩,
  ⟨3018321,3351234⟩,
  ⟨3018278,3351197⟩,
  ⟨3018235,3351161⟩,
  ⟨3018192,3351124⟩,
  ⟨3018148,3351087⟩,
  ⟨3018105,3351050⟩,
  ⟨3018062,3351013⟩,
  ⟨3018019,3350977⟩,
  ⟨3017976,3350940⟩,
  ⟨3017933,3350903⟩,
  ⟨3017890,3350866⟩,
  ⟨3017847,3350830⟩,
  ⟨3017804,3350793⟩,
  ⟨3017761,3350756⟩,
  ⟨3017718,3350719⟩,
  ⟨3017675,3350682⟩,
  ⟨3017632,3350646⟩,
  ⟨3017589,3350609⟩,
  ⟨3017546,3350572⟩,
  ⟨3017502,3350535⟩,
  ⟨3017459,3350499⟩,
  ⟨3017416,3350462⟩
]

theorem screenA102700Block15040_15072 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15040 screenA102700Boundary15072 screenA102700Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15040 screenA102700Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15072_15104 : List CellEndpoint := [
  ⟨3017373,3350425⟩,
  ⟨3017330,3350388⟩,
  ⟨3017287,3350352⟩,
  ⟨3017244,3350315⟩,
  ⟨3017201,3350278⟩,
  ⟨3017158,3350241⟩,
  ⟨3017115,3350205⟩,
  ⟨3017072,3350168⟩,
  ⟨3017029,3350131⟩,
  ⟨3016986,3350094⟩,
  ⟨3016943,3350058⟩,
  ⟨3016900,3350021⟩,
  ⟨3016857,3349984⟩,
  ⟨3016814,3349948⟩,
  ⟨3016771,3349911⟩,
  ⟨3016728,3349874⟩,
  ⟨3016685,3349837⟩,
  ⟨3016642,3349801⟩,
  ⟨3016599,3349764⟩,
  ⟨3016556,3349727⟩,
  ⟨3016513,3349691⟩,
  ⟨3016470,3349654⟩,
  ⟨3016427,3349617⟩,
  ⟨3016384,3349580⟩,
  ⟨3016341,3349544⟩,
  ⟨3016298,3349507⟩,
  ⟨3016255,3349470⟩,
  ⟨3016212,3349434⟩,
  ⟨3016169,3349397⟩,
  ⟨3016126,3349360⟩,
  ⟨3016083,3349324⟩,
  ⟨3016040,3349287⟩
]

theorem screenA102700Block15072_15104 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15072 screenA102700Boundary15104 screenA102700Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15072 screenA102700Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15104_15136 : List CellEndpoint := [
  ⟨3015997,3349250⟩,
  ⟨3015954,3349213⟩,
  ⟨3015911,3349177⟩,
  ⟨3015868,3349140⟩,
  ⟨3015825,3349103⟩,
  ⟨3015782,3349067⟩,
  ⟨3015739,3349030⟩,
  ⟨3015696,3348993⟩,
  ⟨3015653,3348957⟩,
  ⟨3015610,3348920⟩,
  ⟨3015567,3348883⟩,
  ⟨3015524,3348847⟩,
  ⟨3015481,3348810⟩,
  ⟨3015438,3348773⟩,
  ⟨3015395,3348737⟩,
  ⟨3015353,3348700⟩,
  ⟨3015310,3348663⟩,
  ⟨3015267,3348627⟩,
  ⟨3015224,3348590⟩,
  ⟨3015181,3348554⟩,
  ⟨3015138,3348517⟩,
  ⟨3015095,3348480⟩,
  ⟨3015052,3348444⟩,
  ⟨3015009,3348407⟩,
  ⟨3014966,3348370⟩,
  ⟨3014923,3348334⟩,
  ⟨3014880,3348297⟩,
  ⟨3014837,3348260⟩,
  ⟨3014794,3348224⟩,
  ⟨3014751,3348187⟩,
  ⟨3014708,3348151⟩,
  ⟨3014666,3348114⟩
]

theorem screenA102700Block15104_15136 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15104 screenA102700Boundary15136 screenA102700Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15104 screenA102700Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15136_15168 : List CellEndpoint := [
  ⟨3014623,3348077⟩,
  ⟨3014580,3348041⟩,
  ⟨3014537,3348004⟩,
  ⟨3014494,3347967⟩,
  ⟨3014451,3347931⟩,
  ⟨3014408,3347894⟩,
  ⟨3014365,3347858⟩,
  ⟨3014322,3347821⟩,
  ⟨3014279,3347784⟩,
  ⟨3014236,3347748⟩,
  ⟨3014194,3347711⟩,
  ⟨3014151,3347675⟩,
  ⟨3014108,3347638⟩,
  ⟨3014065,3347601⟩,
  ⟨3014022,3347565⟩,
  ⟨3013979,3347528⟩,
  ⟨3013936,3347492⟩,
  ⟨3013893,3347455⟩,
  ⟨3013850,3347418⟩,
  ⟨3013808,3347382⟩,
  ⟨3013765,3347345⟩,
  ⟨3013722,3347309⟩,
  ⟨3013679,3347272⟩,
  ⟨3013636,3347236⟩,
  ⟨3013593,3347199⟩,
  ⟨3013550,3347162⟩,
  ⟨3013507,3347126⟩,
  ⟨3013465,3347089⟩,
  ⟨3013422,3347053⟩,
  ⟨3013379,3347016⟩,
  ⟨3013336,3346980⟩,
  ⟨3013293,3346943⟩
]

theorem screenA102700Block15136_15168 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15136 screenA102700Boundary15168 screenA102700Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15136 screenA102700Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15168_15200 : List CellEndpoint := [
  ⟨3013250,3346907⟩,
  ⟨3013208,3346870⟩,
  ⟨3013165,3346833⟩,
  ⟨3013122,3346797⟩,
  ⟨3013079,3346760⟩,
  ⟨3013036,3346724⟩,
  ⟨3012993,3346687⟩,
  ⟨3012950,3346651⟩,
  ⟨3012908,3346614⟩,
  ⟨3012865,3346578⟩,
  ⟨3012822,3346541⟩,
  ⟨3012779,3346505⟩,
  ⟨3012736,3346468⟩,
  ⟨3012693,3346432⟩,
  ⟨3012651,3346395⟩,
  ⟨3012608,3346358⟩,
  ⟨3012565,3346322⟩,
  ⟨3012522,3346285⟩,
  ⟨3012479,3346249⟩,
  ⟨3012437,3346212⟩,
  ⟨3012394,3346176⟩,
  ⟨3012351,3346139⟩,
  ⟨3012308,3346103⟩,
  ⟨3012265,3346066⟩,
  ⟨3012223,3346030⟩,
  ⟨3012180,3345993⟩,
  ⟨3012137,3345957⟩,
  ⟨3012094,3345920⟩,
  ⟨3012051,3345884⟩,
  ⟨3012009,3345847⟩,
  ⟨3011966,3345811⟩,
  ⟨3011923,3345774⟩
]

theorem screenA102700Block15168_15200 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15168 screenA102700Boundary15200 screenA102700Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15168 screenA102700Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15200_15232 : List CellEndpoint := [
  ⟨3011880,3345738⟩,
  ⟨3011837,3345701⟩,
  ⟨3011795,3345665⟩,
  ⟨3011752,3345628⟩,
  ⟨3011709,3345592⟩,
  ⟨3011666,3345556⟩,
  ⟨3011624,3345519⟩,
  ⟨3011581,3345483⟩,
  ⟨3011538,3345446⟩,
  ⟨3011495,3345410⟩,
  ⟨3011452,3345373⟩,
  ⟨3011410,3345337⟩,
  ⟨3011367,3345300⟩,
  ⟨3011324,3345264⟩,
  ⟨3011281,3345227⟩,
  ⟨3011239,3345191⟩,
  ⟨3011196,3345154⟩,
  ⟨3011153,3345118⟩,
  ⟨3011110,3345081⟩,
  ⟨3011068,3345045⟩,
  ⟨3011025,3345009⟩,
  ⟨3010982,3344972⟩,
  ⟨3010939,3344936⟩,
  ⟨3010897,3344899⟩,
  ⟨3010854,3344863⟩,
  ⟨3010811,3344826⟩,
  ⟨3010768,3344790⟩,
  ⟨3010726,3344754⟩,
  ⟨3010683,3344717⟩,
  ⟨3010640,3344681⟩,
  ⟨3010597,3344644⟩,
  ⟨3010555,3344608⟩
]

theorem screenA102700Block15200_15232 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15200 screenA102700Boundary15232 screenA102700Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15200 screenA102700Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15232_15264 : List CellEndpoint := [
  ⟨3010512,3344571⟩,
  ⟨3010469,3344535⟩,
  ⟨3010426,3344499⟩,
  ⟨3010384,3344462⟩,
  ⟨3010341,3344426⟩,
  ⟨3010298,3344389⟩,
  ⟨3010256,3344353⟩,
  ⟨3010213,3344316⟩,
  ⟨3010170,3344280⟩,
  ⟨3010127,3344244⟩,
  ⟨3010085,3344207⟩,
  ⟨3010042,3344171⟩,
  ⟨3009999,3344134⟩,
  ⟨3009957,3344098⟩,
  ⟨3009914,3344062⟩,
  ⟨3009871,3344025⟩,
  ⟨3009828,3343989⟩,
  ⟨3009786,3343953⟩,
  ⟨3009743,3343916⟩,
  ⟨3009700,3343880⟩,
  ⟨3009658,3343843⟩,
  ⟨3009615,3343807⟩,
  ⟨3009572,3343771⟩,
  ⟨3009530,3343734⟩,
  ⟨3009487,3343698⟩,
  ⟨3009444,3343661⟩,
  ⟨3009402,3343625⟩,
  ⟨3009359,3343589⟩,
  ⟨3009316,3343552⟩,
  ⟨3009274,3343516⟩,
  ⟨3009231,3343480⟩,
  ⟨3009188,3343443⟩
]

theorem screenA102700Block15232_15264 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15232 screenA102700Boundary15264 screenA102700Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15232 screenA102700Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15264_15296 : List CellEndpoint := [
  ⟨3009145,3343407⟩,
  ⟨3009103,3343371⟩,
  ⟨3009060,3343334⟩,
  ⟨3009018,3343298⟩,
  ⟨3008975,3343262⟩,
  ⟨3008932,3343225⟩,
  ⟨3008890,3343189⟩,
  ⟨3008847,3343153⟩,
  ⟨3008804,3343116⟩,
  ⟨3008762,3343080⟩,
  ⟨3008719,3343043⟩,
  ⟨3008676,3343007⟩,
  ⟨3008634,3342971⟩,
  ⟨3008591,3342934⟩,
  ⟨3008548,3342898⟩,
  ⟨3008506,3342862⟩,
  ⟨3008463,3342826⟩,
  ⟨3008420,3342789⟩,
  ⟨3008378,3342753⟩,
  ⟨3008335,3342717⟩,
  ⟨3008293,3342680⟩,
  ⟨3008250,3342644⟩,
  ⟨3008207,3342608⟩,
  ⟨3008165,3342571⟩,
  ⟨3008122,3342535⟩,
  ⟨3008079,3342499⟩,
  ⟨3008037,3342462⟩,
  ⟨3007994,3342426⟩,
  ⟨3007952,3342390⟩,
  ⟨3007909,3342353⟩,
  ⟨3007866,3342317⟩,
  ⟨3007824,3342281⟩
]

theorem screenA102700Block15264_15296 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15264 screenA102700Boundary15296 screenA102700Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15264 screenA102700Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15296_15328 : List CellEndpoint := [
  ⟨3007781,3342245⟩,
  ⟨3007739,3342208⟩,
  ⟨3007696,3342172⟩,
  ⟨3007653,3342136⟩,
  ⟨3007611,3342099⟩,
  ⟨3007568,3342063⟩,
  ⟨3007526,3342027⟩,
  ⟨3007483,3341991⟩,
  ⟨3007440,3341954⟩,
  ⟨3007398,3341918⟩,
  ⟨3007355,3341882⟩,
  ⟨3007313,3341846⟩,
  ⟨3007270,3341809⟩,
  ⟨3007227,3341773⟩,
  ⟨3007185,3341737⟩,
  ⟨3007142,3341700⟩,
  ⟨3007100,3341664⟩,
  ⟨3007057,3341628⟩,
  ⟨3007015,3341592⟩,
  ⟨3006972,3341555⟩,
  ⟨3006930,3341519⟩,
  ⟨3006887,3341483⟩,
  ⟨3006844,3341447⟩,
  ⟨3006802,3341410⟩,
  ⟨3006759,3341374⟩,
  ⟨3006717,3341338⟩,
  ⟨3006674,3341302⟩,
  ⟨3006632,3341265⟩,
  ⟨3006589,3341229⟩,
  ⟨3006547,3341193⟩,
  ⟨3006504,3341157⟩,
  ⟨3006461,3341121⟩
]

theorem screenA102700Block15296_15328 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15296 screenA102700Boundary15328 screenA102700Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15296 screenA102700Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows15328_15360 : List CellEndpoint := [
  ⟨3006419,3341084⟩,
  ⟨3006376,3341048⟩,
  ⟨3006334,3341012⟩,
  ⟨3006291,3340976⟩,
  ⟨3006249,3340939⟩,
  ⟨3006206,3340903⟩,
  ⟨3006164,3340867⟩,
  ⟨3006121,3340831⟩,
  ⟨3006079,3340795⟩,
  ⟨3006036,3340758⟩,
  ⟨3005994,3340722⟩,
  ⟨3005951,3340686⟩,
  ⟨3005909,3340650⟩,
  ⟨3005866,3340614⟩,
  ⟨3005824,3340577⟩,
  ⟨3005781,3340541⟩,
  ⟨3005739,3340505⟩,
  ⟨3005696,3340469⟩,
  ⟨3005654,3340433⟩,
  ⟨3005611,3340396⟩,
  ⟨3005569,3340360⟩,
  ⟨3005526,3340324⟩,
  ⟨3005483,3340288⟩,
  ⟨3005441,3340252⟩,
  ⟨3005399,3340215⟩,
  ⟨3005356,3340179⟩,
  ⟨3005314,3340143⟩,
  ⟨3005271,3340107⟩,
  ⟨3005229,3340071⟩,
  ⟨3005186,3340035⟩,
  ⟨3005144,3339998⟩,
  ⟨3005101,3339962⟩
]

theorem screenA102700Block15328_15360 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15328 screenA102700Boundary15360 screenA102700Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 15328 screenA102700Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows14848_14912 : List CellEndpoint := screenA102700Rows14848_14880++screenA102700Rows14880_14912
theorem screenA102700Block14848_14912 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14848 screenA102700Boundary14912 screenA102700Rows14848_14912 :=
  screenA102700Block14848_14880.append screenA102700Block14880_14912

def screenA102700Rows14912_14976 : List CellEndpoint := screenA102700Rows14912_14944++screenA102700Rows14944_14976
theorem screenA102700Block14912_14976 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14912 screenA102700Boundary14976 screenA102700Rows14912_14976 :=
  screenA102700Block14912_14944.append screenA102700Block14944_14976

def screenA102700Rows14848_14976 : List CellEndpoint := screenA102700Rows14848_14912++screenA102700Rows14912_14976
theorem screenA102700Block14848_14976 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14848 screenA102700Boundary14976 screenA102700Rows14848_14976 :=
  screenA102700Block14848_14912.append screenA102700Block14912_14976

def screenA102700Rows14976_15040 : List CellEndpoint := screenA102700Rows14976_15008++screenA102700Rows15008_15040
theorem screenA102700Block14976_15040 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14976 screenA102700Boundary15040 screenA102700Rows14976_15040 :=
  screenA102700Block14976_15008.append screenA102700Block15008_15040

def screenA102700Rows15040_15104 : List CellEndpoint := screenA102700Rows15040_15072++screenA102700Rows15072_15104
theorem screenA102700Block15040_15104 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15040 screenA102700Boundary15104 screenA102700Rows15040_15104 :=
  screenA102700Block15040_15072.append screenA102700Block15072_15104

def screenA102700Rows14976_15104 : List CellEndpoint := screenA102700Rows14976_15040++screenA102700Rows15040_15104
theorem screenA102700Block14976_15104 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14976 screenA102700Boundary15104 screenA102700Rows14976_15104 :=
  screenA102700Block14976_15040.append screenA102700Block15040_15104

def screenA102700Rows14848_15104 : List CellEndpoint := screenA102700Rows14848_14976++screenA102700Rows14976_15104
theorem screenA102700Block14848_15104 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14848 screenA102700Boundary15104 screenA102700Rows14848_15104 :=
  screenA102700Block14848_14976.append screenA102700Block14976_15104

def screenA102700Rows15104_15168 : List CellEndpoint := screenA102700Rows15104_15136++screenA102700Rows15136_15168
theorem screenA102700Block15104_15168 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15104 screenA102700Boundary15168 screenA102700Rows15104_15168 :=
  screenA102700Block15104_15136.append screenA102700Block15136_15168

def screenA102700Rows15168_15232 : List CellEndpoint := screenA102700Rows15168_15200++screenA102700Rows15200_15232
theorem screenA102700Block15168_15232 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15168 screenA102700Boundary15232 screenA102700Rows15168_15232 :=
  screenA102700Block15168_15200.append screenA102700Block15200_15232

def screenA102700Rows15104_15232 : List CellEndpoint := screenA102700Rows15104_15168++screenA102700Rows15168_15232
theorem screenA102700Block15104_15232 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15104 screenA102700Boundary15232 screenA102700Rows15104_15232 :=
  screenA102700Block15104_15168.append screenA102700Block15168_15232

def screenA102700Rows15232_15296 : List CellEndpoint := screenA102700Rows15232_15264++screenA102700Rows15264_15296
theorem screenA102700Block15232_15296 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15232 screenA102700Boundary15296 screenA102700Rows15232_15296 :=
  screenA102700Block15232_15264.append screenA102700Block15264_15296

def screenA102700Rows15296_15360 : List CellEndpoint := screenA102700Rows15296_15328++screenA102700Rows15328_15360
theorem screenA102700Block15296_15360 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15296 screenA102700Boundary15360 screenA102700Rows15296_15360 :=
  screenA102700Block15296_15328.append screenA102700Block15328_15360

def screenA102700Rows15232_15360 : List CellEndpoint := screenA102700Rows15232_15296++screenA102700Rows15296_15360
theorem screenA102700Block15232_15360 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15232 screenA102700Boundary15360 screenA102700Rows15232_15360 :=
  screenA102700Block15232_15296.append screenA102700Block15296_15360

def screenA102700Rows15104_15360 : List CellEndpoint := screenA102700Rows15104_15232++screenA102700Rows15232_15360
theorem screenA102700Block15104_15360 : GridCertificateBlock screenA102700Parameters screenA102700Boundary15104 screenA102700Boundary15360 screenA102700Rows15104_15360 :=
  screenA102700Block15104_15232.append screenA102700Block15232_15360

def screenA102700Rows14848_15360 : List CellEndpoint := screenA102700Rows14848_15104++screenA102700Rows15104_15360
theorem screenA102700Block14848_15360 : GridCertificateBlock screenA102700Parameters screenA102700Boundary14848 screenA102700Boundary15360 screenA102700Rows14848_15360 :=
  screenA102700Block14848_15104.append screenA102700Block15104_15360

end V8.RealModel.ScreenGrid
