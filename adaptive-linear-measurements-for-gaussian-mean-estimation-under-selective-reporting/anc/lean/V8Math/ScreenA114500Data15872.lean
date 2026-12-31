import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows15872_15904 : List CellEndpoint := [
  ⟨3020125,3352774⟩,
  ⟨3020084,3352739⟩,
  ⟨3020044,3352704⟩,
  ⟨3020003,3352669⟩,
  ⟨3019962,3352634⟩,
  ⟨3019921,3352599⟩,
  ⟨3019880,3352564⟩,
  ⟨3019839,3352530⟩,
  ⟨3019799,3352495⟩,
  ⟨3019758,3352460⟩,
  ⟨3019717,3352425⟩,
  ⟨3019676,3352390⟩,
  ⟨3019635,3352355⟩,
  ⟨3019595,3352320⟩,
  ⟨3019554,3352286⟩,
  ⟨3019513,3352251⟩,
  ⟨3019472,3352216⟩,
  ⟨3019431,3352181⟩,
  ⟨3019391,3352146⟩,
  ⟨3019350,3352111⟩,
  ⟨3019309,3352077⟩,
  ⟨3019268,3352042⟩,
  ⟨3019228,3352007⟩,
  ⟨3019187,3351972⟩,
  ⟨3019146,3351937⟩,
  ⟨3019105,3351902⟩,
  ⟨3019064,3351868⟩,
  ⟨3019024,3351833⟩,
  ⟨3018983,3351798⟩,
  ⟨3018942,3351763⟩,
  ⟨3018901,3351728⟩,
  ⟨3018861,3351693⟩
]

theorem screenA114500Block15872_15904 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15872 screenA114500Boundary15904 screenA114500Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15872 screenA114500Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15904_15936 : List CellEndpoint := [
  ⟨3018820,3351659⟩,
  ⟨3018779,3351624⟩,
  ⟨3018738,3351589⟩,
  ⟨3018698,3351554⟩,
  ⟨3018657,3351519⟩,
  ⟨3018616,3351484⟩,
  ⟨3018575,3351450⟩,
  ⟨3018535,3351415⟩,
  ⟨3018494,3351380⟩,
  ⟨3018453,3351345⟩,
  ⟨3018412,3351310⟩,
  ⟨3018372,3351276⟩,
  ⟨3018331,3351241⟩,
  ⟨3018290,3351206⟩,
  ⟨3018249,3351171⟩,
  ⟨3018209,3351136⟩,
  ⟨3018168,3351102⟩,
  ⟨3018127,3351067⟩,
  ⟨3018087,3351032⟩,
  ⟨3018046,3350997⟩,
  ⟨3018005,3350963⟩,
  ⟨3017964,3350928⟩,
  ⟨3017924,3350893⟩,
  ⟨3017883,3350858⟩,
  ⟨3017842,3350823⟩,
  ⟨3017801,3350789⟩,
  ⟨3017761,3350754⟩,
  ⟨3017720,3350719⟩,
  ⟨3017679,3350684⟩,
  ⟨3017639,3350650⟩,
  ⟨3017598,3350615⟩,
  ⟨3017557,3350580⟩
]

theorem screenA114500Block15904_15936 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15904 screenA114500Boundary15936 screenA114500Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15904 screenA114500Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15936_15968 : List CellEndpoint := [
  ⟨3017516,3350545⟩,
  ⟨3017476,3350511⟩,
  ⟨3017435,3350476⟩,
  ⟨3017394,3350441⟩,
  ⟨3017354,3350406⟩,
  ⟨3017313,3350372⟩,
  ⟨3017272,3350337⟩,
  ⟨3017232,3350302⟩,
  ⟨3017191,3350267⟩,
  ⟨3017150,3350233⟩,
  ⟨3017109,3350198⟩,
  ⟨3017069,3350163⟩,
  ⟨3017028,3350128⟩,
  ⟨3016987,3350094⟩,
  ⟨3016947,3350059⟩,
  ⟨3016906,3350024⟩,
  ⟨3016865,3349989⟩,
  ⟨3016825,3349955⟩,
  ⟨3016784,3349920⟩,
  ⟨3016743,3349885⟩,
  ⟨3016703,3349851⟩,
  ⟨3016662,3349816⟩,
  ⟨3016621,3349781⟩,
  ⟨3016581,3349746⟩,
  ⟨3016540,3349712⟩,
  ⟨3016499,3349677⟩,
  ⟨3016459,3349642⟩,
  ⟨3016418,3349608⟩,
  ⟨3016377,3349573⟩,
  ⟨3016337,3349538⟩,
  ⟨3016296,3349503⟩,
  ⟨3016255,3349469⟩
]

theorem screenA114500Block15936_15968 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15936 screenA114500Boundary15968 screenA114500Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15936 screenA114500Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15968_16000 : List CellEndpoint := [
  ⟨3016215,3349434⟩,
  ⟨3016174,3349399⟩,
  ⟨3016133,3349365⟩,
  ⟨3016093,3349330⟩,
  ⟨3016052,3349295⟩,
  ⟨3016012,3349261⟩,
  ⟨3015971,3349226⟩,
  ⟨3015930,3349191⟩,
  ⟨3015890,3349157⟩,
  ⟨3015849,3349122⟩,
  ⟨3015808,3349087⟩,
  ⟨3015768,3349052⟩,
  ⟨3015727,3349018⟩,
  ⟨3015686,3348983⟩,
  ⟨3015646,3348948⟩,
  ⟨3015605,3348914⟩,
  ⟨3015565,3348879⟩,
  ⟨3015524,3348844⟩,
  ⟨3015483,3348810⟩,
  ⟨3015443,3348775⟩,
  ⟨3015402,3348740⟩,
  ⟨3015361,3348706⟩,
  ⟨3015321,3348671⟩,
  ⟨3015280,3348636⟩,
  ⟨3015240,3348602⟩,
  ⟨3015199,3348567⟩,
  ⟨3015158,3348532⟩,
  ⟨3015118,3348498⟩,
  ⟨3015077,3348463⟩,
  ⟨3015037,3348429⟩,
  ⟨3014996,3348394⟩,
  ⟨3014955,3348359⟩
]

theorem screenA114500Block15968_16000 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15968 screenA114500Boundary16000 screenA114500Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 15968 screenA114500Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows16000_16032 : List CellEndpoint := [
  ⟨3014915,3348325⟩,
  ⟨3014874,3348290⟩,
  ⟨3014834,3348255⟩,
  ⟨3014793,3348221⟩,
  ⟨3014752,3348186⟩,
  ⟨3014712,3348151⟩,
  ⟨3014671,3348117⟩,
  ⟨3014631,3348082⟩,
  ⟨3014590,3348048⟩,
  ⟨3014550,3348013⟩,
  ⟨3014509,3347978⟩,
  ⟨3014468,3347944⟩,
  ⟨3014428,3347909⟩,
  ⟨3014387,3347874⟩,
  ⟨3014347,3347840⟩,
  ⟨3014306,3347805⟩,
  ⟨3014266,3347771⟩,
  ⟨3014225,3347736⟩,
  ⟨3014184,3347701⟩,
  ⟨3014144,3347667⟩,
  ⟨3014103,3347632⟩,
  ⟨3014063,3347598⟩,
  ⟨3014022,3347563⟩,
  ⟨3013982,3347528⟩,
  ⟨3013941,3347494⟩,
  ⟨3013901,3347459⟩,
  ⟨3013860,3347425⟩,
  ⟨3013819,3347390⟩,
  ⟨3013779,3347355⟩,
  ⟨3013738,3347321⟩,
  ⟨3013698,3347286⟩,
  ⟨3013657,3347252⟩
]

theorem screenA114500Block16000_16032 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16000 screenA114500Boundary16032 screenA114500Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 16000 screenA114500Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows16032_16064 : List CellEndpoint := [
  ⟨3013617,3347217⟩,
  ⟨3013576,3347183⟩,
  ⟨3013536,3347148⟩,
  ⟨3013495,3347113⟩,
  ⟨3013455,3347079⟩,
  ⟨3013414,3347044⟩,
  ⟨3013374,3347010⟩,
  ⟨3013333,3346975⟩,
  ⟨3013293,3346941⟩,
  ⟨3013252,3346906⟩,
  ⟨3013211,3346871⟩,
  ⟨3013171,3346837⟩,
  ⟨3013130,3346802⟩,
  ⟨3013090,3346768⟩,
  ⟨3013049,3346733⟩,
  ⟨3013009,3346699⟩,
  ⟨3012968,3346664⟩,
  ⟨3012928,3346630⟩,
  ⟨3012887,3346595⟩,
  ⟨3012847,3346560⟩,
  ⟨3012806,3346526⟩,
  ⟨3012766,3346491⟩,
  ⟨3012725,3346457⟩,
  ⟨3012685,3346422⟩,
  ⟨3012644,3346388⟩,
  ⟨3012604,3346353⟩,
  ⟨3012563,3346319⟩,
  ⟨3012523,3346284⟩,
  ⟨3012482,3346250⟩,
  ⟨3012442,3346215⟩,
  ⟨3012402,3346181⟩,
  ⟨3012361,3346146⟩
]

theorem screenA114500Block16032_16064 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16032 screenA114500Boundary16064 screenA114500Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 16032 screenA114500Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows16064_16096 : List CellEndpoint := [
  ⟨3012321,3346112⟩,
  ⟨3012280,3346077⟩,
  ⟨3012240,3346042⟩,
  ⟨3012199,3346008⟩,
  ⟨3012159,3345973⟩,
  ⟨3012118,3345939⟩,
  ⟨3012078,3345904⟩,
  ⟨3012037,3345870⟩,
  ⟨3011997,3345835⟩,
  ⟨3011956,3345801⟩,
  ⟨3011916,3345766⟩,
  ⟨3011875,3345732⟩,
  ⟨3011835,3345697⟩,
  ⟨3011795,3345663⟩,
  ⟨3011754,3345628⟩,
  ⟨3011714,3345594⟩,
  ⟨3011673,3345559⟩,
  ⟨3011633,3345525⟩,
  ⟨3011592,3345490⟩,
  ⟨3011552,3345456⟩,
  ⟨3011511,3345421⟩,
  ⟨3011471,3345387⟩,
  ⟨3011431,3345352⟩,
  ⟨3011390,3345318⟩,
  ⟨3011350,3345284⟩,
  ⟨3011309,3345249⟩,
  ⟨3011269,3345215⟩,
  ⟨3011228,3345180⟩,
  ⟨3011188,3345146⟩,
  ⟨3011147,3345111⟩,
  ⟨3011107,3345077⟩,
  ⟨3011067,3345042⟩
]

theorem screenA114500Block16064_16096 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16064 screenA114500Boundary16096 screenA114500Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 16064 screenA114500Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows16096_16128 : List CellEndpoint := [
  ⟨3011026,3345008⟩,
  ⟨3010986,3344973⟩,
  ⟨3010945,3344939⟩,
  ⟨3010905,3344904⟩,
  ⟨3010865,3344870⟩,
  ⟨3010824,3344835⟩,
  ⟨3010784,3344801⟩,
  ⟨3010743,3344767⟩,
  ⟨3010703,3344732⟩,
  ⟨3010662,3344698⟩,
  ⟨3010622,3344663⟩,
  ⟨3010582,3344629⟩,
  ⟨3010541,3344594⟩,
  ⟨3010501,3344560⟩,
  ⟨3010460,3344525⟩,
  ⟨3010420,3344491⟩,
  ⟨3010380,3344457⟩,
  ⟨3010339,3344422⟩,
  ⟨3010299,3344388⟩,
  ⟨3010258,3344353⟩,
  ⟨3010218,3344319⟩,
  ⟨3010178,3344284⟩,
  ⟨3010137,3344250⟩,
  ⟨3010097,3344216⟩,
  ⟨3010056,3344181⟩,
  ⟨3010016,3344147⟩,
  ⟨3009976,3344112⟩,
  ⟨3009935,3344078⟩,
  ⟨3009895,3344044⟩,
  ⟨3009855,3344009⟩,
  ⟨3009814,3343975⟩,
  ⟨3009774,3343940⟩
]

theorem screenA114500Block16096_16128 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16096 screenA114500Boundary16128 screenA114500Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 16096 screenA114500Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows16128_16160 : List CellEndpoint := [
  ⟨3009733,3343906⟩,
  ⟨3009693,3343872⟩,
  ⟨3009653,3343837⟩,
  ⟨3009612,3343803⟩,
  ⟨3009572,3343768⟩,
  ⟨3009532,3343734⟩,
  ⟨3009491,3343700⟩,
  ⟨3009451,3343665⟩,
  ⟨3009410,3343631⟩,
  ⟨3009370,3343596⟩,
  ⟨3009330,3343562⟩,
  ⟨3009289,3343528⟩,
  ⟨3009249,3343493⟩,
  ⟨3009209,3343459⟩,
  ⟨3009168,3343424⟩,
  ⟨3009128,3343390⟩,
  ⟨3009088,3343356⟩,
  ⟨3009047,3343321⟩,
  ⟨3009007,3343287⟩,
  ⟨3008967,3343253⟩,
  ⟨3008926,3343218⟩,
  ⟨3008886,3343184⟩,
  ⟨3008846,3343149⟩,
  ⟨3008805,3343115⟩,
  ⟨3008765,3343081⟩,
  ⟨3008725,3343046⟩,
  ⟨3008684,3343012⟩,
  ⟨3008644,3342978⟩,
  ⟨3008604,3342943⟩,
  ⟨3008563,3342909⟩,
  ⟨3008523,3342875⟩,
  ⟨3008483,3342840⟩
]

theorem screenA114500Block16128_16160 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16128 screenA114500Boundary16160 screenA114500Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 16128 screenA114500Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows16160_16192 : List CellEndpoint := [
  ⟨3008442,3342806⟩,
  ⟨3008402,3342772⟩,
  ⟨3008362,3342737⟩,
  ⟨3008321,3342703⟩,
  ⟨3008281,3342669⟩,
  ⟨3008241,3342634⟩,
  ⟨3008201,3342600⟩,
  ⟨3008160,3342566⟩,
  ⟨3008120,3342531⟩,
  ⟨3008080,3342497⟩,
  ⟨3008039,3342463⟩,
  ⟨3007999,3342428⟩,
  ⟨3007959,3342394⟩,
  ⟨3007918,3342360⟩,
  ⟨3007878,3342325⟩,
  ⟨3007838,3342291⟩,
  ⟨3007798,3342257⟩,
  ⟨3007757,3342222⟩,
  ⟨3007717,3342188⟩,
  ⟨3007677,3342154⟩,
  ⟨3007636,3342119⟩,
  ⟨3007596,3342085⟩,
  ⟨3007556,3342051⟩,
  ⟨3007516,3342016⟩,
  ⟨3007475,3341982⟩,
  ⟨3007435,3341948⟩,
  ⟨3007395,3341914⟩,
  ⟨3007355,3341879⟩,
  ⟨3007314,3341845⟩,
  ⟨3007274,3341811⟩,
  ⟨3007234,3341776⟩,
  ⟨3007194,3341742⟩
]

theorem screenA114500Block16160_16192 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16160 screenA114500Boundary16192 screenA114500Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 16160 screenA114500Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows16192_16224 : List CellEndpoint := [
  ⟨3007153,3341708⟩,
  ⟨3007113,3341674⟩,
  ⟨3007073,3341639⟩,
  ⟨3007033,3341605⟩,
  ⟨3006992,3341571⟩,
  ⟨3006952,3341536⟩,
  ⟨3006912,3341502⟩,
  ⟨3006872,3341468⟩,
  ⟨3006831,3341434⟩,
  ⟨3006791,3341399⟩,
  ⟨3006751,3341365⟩,
  ⟨3006711,3341331⟩,
  ⟨3006670,3341296⟩,
  ⟨3006630,3341262⟩,
  ⟨3006590,3341228⟩,
  ⟨3006550,3341194⟩,
  ⟨3006509,3341159⟩,
  ⟨3006469,3341125⟩,
  ⟨3006429,3341091⟩,
  ⟨3006389,3341057⟩,
  ⟨3006349,3341022⟩,
  ⟨3006308,3340988⟩,
  ⟨3006268,3340954⟩,
  ⟨3006228,3340920⟩,
  ⟨3006188,3340885⟩,
  ⟨3006147,3340851⟩,
  ⟨3006107,3340817⟩,
  ⟨3006067,3340783⟩,
  ⟨3006027,3340748⟩,
  ⟨3005987,3340714⟩,
  ⟨3005946,3340680⟩,
  ⟨3005906,3340646⟩
]

theorem screenA114500Block16192_16224 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16192 screenA114500Boundary16224 screenA114500Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 16192 screenA114500Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows16224_16256 : List CellEndpoint := [
  ⟨3005866,3340612⟩,
  ⟨3005826,3340577⟩,
  ⟨3005786,3340543⟩,
  ⟨3005745,3340509⟩,
  ⟨3005705,3340475⟩,
  ⟨3005665,3340440⟩,
  ⟨3005625,3340406⟩,
  ⟨3005585,3340372⟩,
  ⟨3005544,3340338⟩,
  ⟨3005504,3340304⟩,
  ⟨3005464,3340269⟩,
  ⟨3005424,3340235⟩,
  ⟨3005384,3340201⟩,
  ⟨3005343,3340167⟩,
  ⟨3005303,3340132⟩,
  ⟨3005263,3340098⟩,
  ⟨3005223,3340064⟩,
  ⟨3005183,3340030⟩,
  ⟨3005143,3339996⟩,
  ⟨3005102,3339961⟩,
  ⟨3005062,3339927⟩,
  ⟨3005022,3339893⟩,
  ⟨3004982,3339859⟩,
  ⟨3004942,3339825⟩,
  ⟨3004902,3339791⟩,
  ⟨3004861,3339756⟩,
  ⟨3004821,3339722⟩,
  ⟨3004781,3339688⟩,
  ⟨3004741,3339654⟩,
  ⟨3004701,3339620⟩,
  ⟨3004661,3339585⟩,
  ⟨3004620,3339551⟩
]

theorem screenA114500Block16224_16256 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16224 screenA114500Boundary16256 screenA114500Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 16224 screenA114500Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows16256_16288 : List CellEndpoint := [
  ⟨3004580,3339517⟩,
  ⟨3004540,3339483⟩,
  ⟨3004500,3339449⟩,
  ⟨3004460,3339415⟩,
  ⟨3004420,3339380⟩,
  ⟨3004380,3339346⟩,
  ⟨3004339,3339312⟩,
  ⟨3004299,3339278⟩,
  ⟨3004259,3339244⟩,
  ⟨3004219,3339210⟩,
  ⟨3004179,3339175⟩,
  ⟨3004139,3339141⟩,
  ⟨3004099,3339107⟩,
  ⟨3004058,3339073⟩,
  ⟨3004018,3339039⟩,
  ⟨3003978,3339005⟩,
  ⟨3003938,3338971⟩,
  ⟨3003898,3338936⟩,
  ⟨3003858,3338902⟩,
  ⟨3003818,3338868⟩,
  ⟨3003778,3338834⟩,
  ⟨3003737,3338800⟩,
  ⟨3003697,3338766⟩,
  ⟨3003657,3338732⟩,
  ⟨3003617,3338697⟩,
  ⟨3003577,3338663⟩,
  ⟨3003537,3338629⟩,
  ⟨3003497,3338595⟩,
  ⟨3003457,3338561⟩,
  ⟨3003417,3338527⟩,
  ⟨3003377,3338493⟩,
  ⟨3003336,3338459⟩
]

theorem screenA114500Block16256_16288 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16256 screenA114500Boundary16288 screenA114500Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 16256 screenA114500Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows16288_16320 : List CellEndpoint := [
  ⟨3003296,3338425⟩,
  ⟨3003256,3338390⟩,
  ⟨3003216,3338356⟩,
  ⟨3003176,3338322⟩,
  ⟨3003136,3338288⟩,
  ⟨3003096,3338254⟩,
  ⟨3003056,3338220⟩,
  ⟨3003016,3338186⟩,
  ⟨3002976,3338152⟩,
  ⟨3002936,3338118⟩,
  ⟨3002895,3338083⟩,
  ⟨3002855,3338049⟩,
  ⟨3002815,3338015⟩,
  ⟨3002775,3337981⟩,
  ⟨3002735,3337947⟩,
  ⟨3002695,3337913⟩,
  ⟨3002655,3337879⟩,
  ⟨3002615,3337845⟩,
  ⟨3002575,3337811⟩,
  ⟨3002535,3337777⟩,
  ⟨3002495,3337743⟩,
  ⟨3002455,3337708⟩,
  ⟨3002415,3337674⟩,
  ⟨3002375,3337640⟩,
  ⟨3002335,3337606⟩,
  ⟨3002294,3337572⟩,
  ⟨3002254,3337538⟩,
  ⟨3002214,3337504⟩,
  ⟨3002174,3337470⟩,
  ⟨3002134,3337436⟩,
  ⟨3002094,3337402⟩,
  ⟨3002054,3337368⟩
]

theorem screenA114500Block16288_16320 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16288 screenA114500Boundary16320 screenA114500Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 16288 screenA114500Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows16320_16352 : List CellEndpoint := [
  ⟨3002014,3337334⟩,
  ⟨3001974,3337300⟩,
  ⟨3001934,3337266⟩,
  ⟨3001894,3337232⟩,
  ⟨3001854,3337198⟩,
  ⟨3001814,3337163⟩,
  ⟨3001774,3337129⟩,
  ⟨3001734,3337095⟩,
  ⟨3001694,3337061⟩,
  ⟨3001654,3337027⟩,
  ⟨3001614,3336993⟩,
  ⟨3001574,3336959⟩,
  ⟨3001534,3336925⟩,
  ⟨3001494,3336891⟩,
  ⟨3001454,3336857⟩,
  ⟨3001414,3336823⟩,
  ⟨3001374,3336789⟩,
  ⟨3001334,3336755⟩,
  ⟨3001294,3336721⟩,
  ⟨3001254,3336687⟩,
  ⟨3001214,3336653⟩,
  ⟨3001174,3336619⟩,
  ⟨3001134,3336585⟩,
  ⟨3001094,3336551⟩,
  ⟨3001054,3336517⟩,
  ⟨3001014,3336483⟩,
  ⟨3000974,3336449⟩,
  ⟨3000934,3336415⟩,
  ⟨3000894,3336381⟩,
  ⟨3000854,3336347⟩,
  ⟨3000814,3336313⟩,
  ⟨3000774,3336279⟩
]

theorem screenA114500Block16320_16352 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16320 screenA114500Boundary16352 screenA114500Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 16320 screenA114500Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows16352_16384 : List CellEndpoint := [
  ⟨3000734,3336245⟩,
  ⟨3000694,3336211⟩,
  ⟨3000654,3336177⟩,
  ⟨3000614,3336143⟩,
  ⟨3000574,3336109⟩,
  ⟨3000534,3336075⟩,
  ⟨3000494,3336041⟩,
  ⟨3000454,3336007⟩,
  ⟨3000414,3335973⟩,
  ⟨3000374,3335939⟩,
  ⟨3000334,3335905⟩,
  ⟨3000294,3335871⟩,
  ⟨3000254,3335837⟩,
  ⟨3000214,3335803⟩,
  ⟨3000174,3335769⟩,
  ⟨3000134,3335735⟩,
  ⟨3000094,3335701⟩,
  ⟨3000054,3335667⟩,
  ⟨3000014,3335633⟩,
  ⟨2999974,3335599⟩,
  ⟨2999934,3335565⟩,
  ⟨2999894,3335531⟩,
  ⟨2999854,3335497⟩,
  ⟨2999815,3335463⟩,
  ⟨2999775,3335429⟩,
  ⟨2999735,3335395⟩,
  ⟨2999695,3335361⟩,
  ⟨2999655,3335327⟩,
  ⟨2999615,3335294⟩,
  ⟨2999575,3335260⟩,
  ⟨2999535,3335226⟩,
  ⟨2999495,3335192⟩
]

theorem screenA114500Block16352_16384 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16352 screenA114500Boundary16384 screenA114500Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 16352 screenA114500Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows15872_15936 : List CellEndpoint := screenA114500Rows15872_15904++screenA114500Rows15904_15936
theorem screenA114500Block15872_15936 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15872 screenA114500Boundary15936 screenA114500Rows15872_15936 :=
  screenA114500Block15872_15904.append screenA114500Block15904_15936

def screenA114500Rows15936_16000 : List CellEndpoint := screenA114500Rows15936_15968++screenA114500Rows15968_16000
theorem screenA114500Block15936_16000 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15936 screenA114500Boundary16000 screenA114500Rows15936_16000 :=
  screenA114500Block15936_15968.append screenA114500Block15968_16000

def screenA114500Rows15872_16000 : List CellEndpoint := screenA114500Rows15872_15936++screenA114500Rows15936_16000
theorem screenA114500Block15872_16000 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15872 screenA114500Boundary16000 screenA114500Rows15872_16000 :=
  screenA114500Block15872_15936.append screenA114500Block15936_16000

def screenA114500Rows16000_16064 : List CellEndpoint := screenA114500Rows16000_16032++screenA114500Rows16032_16064
theorem screenA114500Block16000_16064 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16000 screenA114500Boundary16064 screenA114500Rows16000_16064 :=
  screenA114500Block16000_16032.append screenA114500Block16032_16064

def screenA114500Rows16064_16128 : List CellEndpoint := screenA114500Rows16064_16096++screenA114500Rows16096_16128
theorem screenA114500Block16064_16128 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16064 screenA114500Boundary16128 screenA114500Rows16064_16128 :=
  screenA114500Block16064_16096.append screenA114500Block16096_16128

def screenA114500Rows16000_16128 : List CellEndpoint := screenA114500Rows16000_16064++screenA114500Rows16064_16128
theorem screenA114500Block16000_16128 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16000 screenA114500Boundary16128 screenA114500Rows16000_16128 :=
  screenA114500Block16000_16064.append screenA114500Block16064_16128

def screenA114500Rows15872_16128 : List CellEndpoint := screenA114500Rows15872_16000++screenA114500Rows16000_16128
theorem screenA114500Block15872_16128 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15872 screenA114500Boundary16128 screenA114500Rows15872_16128 :=
  screenA114500Block15872_16000.append screenA114500Block16000_16128

def screenA114500Rows16128_16192 : List CellEndpoint := screenA114500Rows16128_16160++screenA114500Rows16160_16192
theorem screenA114500Block16128_16192 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16128 screenA114500Boundary16192 screenA114500Rows16128_16192 :=
  screenA114500Block16128_16160.append screenA114500Block16160_16192

def screenA114500Rows16192_16256 : List CellEndpoint := screenA114500Rows16192_16224++screenA114500Rows16224_16256
theorem screenA114500Block16192_16256 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16192 screenA114500Boundary16256 screenA114500Rows16192_16256 :=
  screenA114500Block16192_16224.append screenA114500Block16224_16256

def screenA114500Rows16128_16256 : List CellEndpoint := screenA114500Rows16128_16192++screenA114500Rows16192_16256
theorem screenA114500Block16128_16256 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16128 screenA114500Boundary16256 screenA114500Rows16128_16256 :=
  screenA114500Block16128_16192.append screenA114500Block16192_16256

def screenA114500Rows16256_16320 : List CellEndpoint := screenA114500Rows16256_16288++screenA114500Rows16288_16320
theorem screenA114500Block16256_16320 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16256 screenA114500Boundary16320 screenA114500Rows16256_16320 :=
  screenA114500Block16256_16288.append screenA114500Block16288_16320

def screenA114500Rows16320_16384 : List CellEndpoint := screenA114500Rows16320_16352++screenA114500Rows16352_16384
theorem screenA114500Block16320_16384 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16320 screenA114500Boundary16384 screenA114500Rows16320_16384 :=
  screenA114500Block16320_16352.append screenA114500Block16352_16384

def screenA114500Rows16256_16384 : List CellEndpoint := screenA114500Rows16256_16320++screenA114500Rows16320_16384
theorem screenA114500Block16256_16384 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16256 screenA114500Boundary16384 screenA114500Rows16256_16384 :=
  screenA114500Block16256_16320.append screenA114500Block16320_16384

def screenA114500Rows16128_16384 : List CellEndpoint := screenA114500Rows16128_16256++screenA114500Rows16256_16384
theorem screenA114500Block16128_16384 : GridCertificateBlock screenA114500Parameters screenA114500Boundary16128 screenA114500Boundary16384 screenA114500Rows16128_16384 :=
  screenA114500Block16128_16256.append screenA114500Block16256_16384

def screenA114500Rows15872_16384 : List CellEndpoint := screenA114500Rows15872_16128++screenA114500Rows16128_16384
theorem screenA114500Block15872_16384 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15872 screenA114500Boundary16384 screenA114500Rows15872_16384 :=
  screenA114500Block15872_16128.append screenA114500Block16128_16384

end V8.RealModel.ScreenGrid
