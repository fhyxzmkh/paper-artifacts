import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows13312_13344 : List CellEndpoint := [
  ⟨3184422,3497869⟩,
  ⟨3184377,3497829⟩,
  ⟨3184331,3497789⟩,
  ⟨3184285,3497749⟩,
  ⟨3184240,3497709⟩,
  ⟨3184194,3497669⟩,
  ⟨3184149,3497629⟩,
  ⟨3184103,3497588⟩,
  ⟨3184058,3497548⟩,
  ⟨3184012,3497508⟩,
  ⟨3183967,3497468⟩,
  ⟨3183921,3497428⟩,
  ⟨3183876,3497388⟩,
  ⟨3183830,3497348⟩,
  ⟨3183784,3497308⟩,
  ⟨3183739,3497268⟩,
  ⟨3183693,3497228⟩,
  ⟨3183648,3497188⟩,
  ⟨3183602,3497148⟩,
  ⟨3183557,3497108⟩,
  ⟨3183511,3497068⟩,
  ⟨3183466,3497028⟩,
  ⟨3183420,3496988⟩,
  ⟨3183375,3496948⟩,
  ⟨3183329,3496908⟩,
  ⟨3183284,3496868⟩,
  ⟨3183238,3496828⟩,
  ⟨3183193,3496788⟩,
  ⟨3183147,3496748⟩,
  ⟨3183102,3496708⟩,
  ⟨3183056,3496668⟩,
  ⟨3183011,3496628⟩
]

theorem screenA135500Block13312_13344 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13312 screenA135500Boundary13344 screenA135500Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13312 screenA135500Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13344_13376 : List CellEndpoint := [
  ⟨3182965,3496588⟩,
  ⟨3182920,3496548⟩,
  ⟨3182874,3496508⟩,
  ⟨3182829,3496468⟩,
  ⟨3182784,3496428⟩,
  ⟨3182738,3496388⟩,
  ⟨3182693,3496348⟩,
  ⟨3182647,3496308⟩,
  ⟨3182602,3496268⟩,
  ⟨3182556,3496228⟩,
  ⟨3182511,3496188⟩,
  ⟨3182465,3496148⟩,
  ⟨3182420,3496108⟩,
  ⟨3182374,3496068⟩,
  ⟨3182329,3496028⟩,
  ⟨3182284,3495988⟩,
  ⟨3182238,3495949⟩,
  ⟨3182193,3495909⟩,
  ⟨3182147,3495869⟩,
  ⟨3182102,3495829⟩,
  ⟨3182056,3495789⟩,
  ⟨3182011,3495749⟩,
  ⟨3181966,3495709⟩,
  ⟨3181920,3495669⟩,
  ⟨3181875,3495629⟩,
  ⟨3181829,3495589⟩,
  ⟨3181784,3495549⟩,
  ⟨3181738,3495509⟩,
  ⟨3181693,3495469⟩,
  ⟨3181648,3495429⟩,
  ⟨3181602,3495390⟩,
  ⟨3181557,3495350⟩
]

theorem screenA135500Block13344_13376 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13344 screenA135500Boundary13376 screenA135500Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13344 screenA135500Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13376_13408 : List CellEndpoint := [
  ⟨3181511,3495310⟩,
  ⟨3181466,3495270⟩,
  ⟨3181421,3495230⟩,
  ⟨3181375,3495190⟩,
  ⟨3181330,3495150⟩,
  ⟨3181284,3495110⟩,
  ⟨3181239,3495070⟩,
  ⟨3181194,3495030⟩,
  ⟨3181148,3494991⟩,
  ⟨3181103,3494951⟩,
  ⟨3181058,3494911⟩,
  ⟨3181012,3494871⟩,
  ⟨3180967,3494831⟩,
  ⟨3180922,3494791⟩,
  ⟨3180876,3494751⟩,
  ⟨3180831,3494711⟩,
  ⟨3180785,3494672⟩,
  ⟨3180740,3494632⟩,
  ⟨3180695,3494592⟩,
  ⟨3180649,3494552⟩,
  ⟨3180604,3494512⟩,
  ⟨3180559,3494472⟩,
  ⟨3180513,3494432⟩,
  ⟨3180468,3494393⟩,
  ⟨3180423,3494353⟩,
  ⟨3180377,3494313⟩,
  ⟨3180332,3494273⟩,
  ⟨3180287,3494233⟩,
  ⟨3180241,3494193⟩,
  ⟨3180196,3494154⟩,
  ⟨3180151,3494114⟩,
  ⟨3180105,3494074⟩
]

theorem screenA135500Block13376_13408 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13376 screenA135500Boundary13408 screenA135500Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13376 screenA135500Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13408_13440 : List CellEndpoint := [
  ⟨3180060,3494034⟩,
  ⟨3180015,3493994⟩,
  ⟨3179969,3493954⟩,
  ⟨3179924,3493915⟩,
  ⟨3179879,3493875⟩,
  ⟨3179834,3493835⟩,
  ⟨3179788,3493795⟩,
  ⟨3179743,3493755⟩,
  ⟨3179698,3493716⟩,
  ⟨3179652,3493676⟩,
  ⟨3179607,3493636⟩,
  ⟨3179562,3493596⟩,
  ⟨3179516,3493556⟩,
  ⟨3179471,3493517⟩,
  ⟨3179426,3493477⟩,
  ⟨3179381,3493437⟩,
  ⟨3179335,3493397⟩,
  ⟨3179290,3493357⟩,
  ⟨3179245,3493318⟩,
  ⟨3179200,3493278⟩,
  ⟨3179154,3493238⟩,
  ⟨3179109,3493198⟩,
  ⟨3179064,3493159⟩,
  ⟨3179018,3493119⟩,
  ⟨3178973,3493079⟩,
  ⟨3178928,3493039⟩,
  ⟨3178883,3493000⟩,
  ⟨3178837,3492960⟩,
  ⟨3178792,3492920⟩,
  ⟨3178747,3492880⟩,
  ⟨3178702,3492841⟩,
  ⟨3178656,3492801⟩
]

theorem screenA135500Block13408_13440 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13408 screenA135500Boundary13440 screenA135500Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13408 screenA135500Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13440_13472 : List CellEndpoint := [
  ⟨3178611,3492761⟩,
  ⟨3178566,3492721⟩,
  ⟨3178521,3492682⟩,
  ⟨3178476,3492642⟩,
  ⟨3178430,3492602⟩,
  ⟨3178385,3492562⟩,
  ⟨3178340,3492523⟩,
  ⟨3178295,3492483⟩,
  ⟨3178249,3492443⟩,
  ⟨3178204,3492404⟩,
  ⟨3178159,3492364⟩,
  ⟨3178114,3492324⟩,
  ⟨3178069,3492284⟩,
  ⟨3178023,3492245⟩,
  ⟨3177978,3492205⟩,
  ⟨3177933,3492165⟩,
  ⟨3177888,3492126⟩,
  ⟨3177843,3492086⟩,
  ⟨3177797,3492046⟩,
  ⟨3177752,3492006⟩,
  ⟨3177707,3491967⟩,
  ⟨3177662,3491927⟩,
  ⟨3177617,3491887⟩,
  ⟨3177571,3491848⟩,
  ⟨3177526,3491808⟩,
  ⟨3177481,3491768⟩,
  ⟨3177436,3491729⟩,
  ⟨3177391,3491689⟩,
  ⟨3177346,3491649⟩,
  ⟨3177300,3491610⟩,
  ⟨3177255,3491570⟩,
  ⟨3177210,3491530⟩
]

theorem screenA135500Block13440_13472 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13440 screenA135500Boundary13472 screenA135500Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13440 screenA135500Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13472_13504 : List CellEndpoint := [
  ⟨3177165,3491491⟩,
  ⟨3177120,3491451⟩,
  ⟨3177075,3491411⟩,
  ⟨3177029,3491372⟩,
  ⟨3176984,3491332⟩,
  ⟨3176939,3491292⟩,
  ⟨3176894,3491253⟩,
  ⟨3176849,3491213⟩,
  ⟨3176804,3491174⟩,
  ⟨3176759,3491134⟩,
  ⟨3176713,3491094⟩,
  ⟨3176668,3491055⟩,
  ⟨3176623,3491015⟩,
  ⟨3176578,3490975⟩,
  ⟨3176533,3490936⟩,
  ⟨3176488,3490896⟩,
  ⟨3176443,3490857⟩,
  ⟨3176398,3490817⟩,
  ⟨3176352,3490777⟩,
  ⟨3176307,3490738⟩,
  ⟨3176262,3490698⟩,
  ⟨3176217,3490658⟩,
  ⟨3176172,3490619⟩,
  ⟨3176127,3490579⟩,
  ⟨3176082,3490540⟩,
  ⟨3176037,3490500⟩,
  ⟨3175992,3490460⟩,
  ⟨3175947,3490421⟩,
  ⟨3175901,3490381⟩,
  ⟨3175856,3490342⟩,
  ⟨3175811,3490302⟩,
  ⟨3175766,3490263⟩
]

theorem screenA135500Block13472_13504 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13472 screenA135500Boundary13504 screenA135500Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13472 screenA135500Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13504_13536 : List CellEndpoint := [
  ⟨3175721,3490223⟩,
  ⟨3175676,3490183⟩,
  ⟨3175631,3490144⟩,
  ⟨3175586,3490104⟩,
  ⟨3175541,3490065⟩,
  ⟨3175496,3490025⟩,
  ⟨3175451,3489986⟩,
  ⟨3175406,3489946⟩,
  ⟨3175361,3489906⟩,
  ⟨3175315,3489867⟩,
  ⟨3175270,3489827⟩,
  ⟨3175225,3489788⟩,
  ⟨3175180,3489748⟩,
  ⟨3175135,3489709⟩,
  ⟨3175090,3489669⟩,
  ⟨3175045,3489630⟩,
  ⟨3175000,3489590⟩,
  ⟨3174955,3489551⟩,
  ⟨3174910,3489511⟩,
  ⟨3174865,3489471⟩,
  ⟨3174820,3489432⟩,
  ⟨3174775,3489392⟩,
  ⟨3174730,3489353⟩,
  ⟨3174685,3489313⟩,
  ⟨3174640,3489274⟩,
  ⟨3174595,3489234⟩,
  ⟨3174550,3489195⟩,
  ⟨3174505,3489155⟩,
  ⟨3174460,3489116⟩,
  ⟨3174415,3489076⟩,
  ⟨3174370,3489037⟩,
  ⟨3174325,3488997⟩
]

theorem screenA135500Block13504_13536 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13504 screenA135500Boundary13536 screenA135500Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13504 screenA135500Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13536_13568 : List CellEndpoint := [
  ⟨3174280,3488958⟩,
  ⟨3174235,3488918⟩,
  ⟨3174190,3488879⟩,
  ⟨3174145,3488839⟩,
  ⟨3174100,3488800⟩,
  ⟨3174055,3488760⟩,
  ⟨3174010,3488721⟩,
  ⟨3173965,3488681⟩,
  ⟨3173920,3488642⟩,
  ⟨3173875,3488602⟩,
  ⟨3173830,3488563⟩,
  ⟨3173785,3488523⟩,
  ⟨3173740,3488484⟩,
  ⟨3173695,3488445⟩,
  ⟨3173650,3488405⟩,
  ⟨3173605,3488366⟩,
  ⟨3173560,3488326⟩,
  ⟨3173515,3488287⟩,
  ⟨3173470,3488247⟩,
  ⟨3173425,3488208⟩,
  ⟨3173380,3488168⟩,
  ⟨3173335,3488129⟩,
  ⟨3173290,3488089⟩,
  ⟨3173245,3488050⟩,
  ⟨3173200,3488011⟩,
  ⟨3173155,3487971⟩,
  ⟨3173110,3487932⟩,
  ⟨3173066,3487892⟩,
  ⟨3173021,3487853⟩,
  ⟨3172976,3487813⟩,
  ⟨3172931,3487774⟩,
  ⟨3172886,3487735⟩
]

theorem screenA135500Block13536_13568 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13536 screenA135500Boundary13568 screenA135500Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13536 screenA135500Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13568_13600 : List CellEndpoint := [
  ⟨3172841,3487695⟩,
  ⟨3172796,3487656⟩,
  ⟨3172751,3487616⟩,
  ⟨3172706,3487577⟩,
  ⟨3172661,3487538⟩,
  ⟨3172616,3487498⟩,
  ⟨3172571,3487459⟩,
  ⟨3172526,3487419⟩,
  ⟨3172482,3487380⟩,
  ⟨3172437,3487341⟩,
  ⟨3172392,3487301⟩,
  ⟨3172347,3487262⟩,
  ⟨3172302,3487222⟩,
  ⟨3172257,3487183⟩,
  ⟨3172212,3487144⟩,
  ⟨3172167,3487104⟩,
  ⟨3172122,3487065⟩,
  ⟨3172077,3487025⟩,
  ⟨3172033,3486986⟩,
  ⟨3171988,3486947⟩,
  ⟨3171943,3486907⟩,
  ⟨3171898,3486868⟩,
  ⟨3171853,3486829⟩,
  ⟨3171808,3486789⟩,
  ⟨3171763,3486750⟩,
  ⟨3171719,3486711⟩,
  ⟨3171674,3486671⟩,
  ⟨3171629,3486632⟩,
  ⟨3171584,3486593⟩,
  ⟨3171539,3486553⟩,
  ⟨3171494,3486514⟩,
  ⟨3171449,3486475⟩
]

theorem screenA135500Block13568_13600 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13568 screenA135500Boundary13600 screenA135500Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13568 screenA135500Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13600_13632 : List CellEndpoint := [
  ⟨3171405,3486435⟩,
  ⟨3171360,3486396⟩,
  ⟨3171315,3486357⟩,
  ⟨3171270,3486317⟩,
  ⟨3171225,3486278⟩,
  ⟨3171180,3486239⟩,
  ⟨3171135,3486199⟩,
  ⟨3171091,3486160⟩,
  ⟨3171046,3486121⟩,
  ⟨3171001,3486081⟩,
  ⟨3170956,3486042⟩,
  ⟨3170911,3486003⟩,
  ⟨3170867,3485963⟩,
  ⟨3170822,3485924⟩,
  ⟨3170777,3485885⟩,
  ⟨3170732,3485845⟩,
  ⟨3170687,3485806⟩,
  ⟨3170642,3485767⟩,
  ⟨3170598,3485728⟩,
  ⟨3170553,3485688⟩,
  ⟨3170508,3485649⟩,
  ⟨3170463,3485610⟩,
  ⟨3170418,3485570⟩,
  ⟨3170374,3485531⟩,
  ⟨3170329,3485492⟩,
  ⟨3170284,3485453⟩,
  ⟨3170239,3485413⟩,
  ⟨3170195,3485374⟩,
  ⟨3170150,3485335⟩,
  ⟨3170105,3485296⟩,
  ⟨3170060,3485256⟩,
  ⟨3170015,3485217⟩
]

theorem screenA135500Block13600_13632 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13600 screenA135500Boundary13632 screenA135500Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13600 screenA135500Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13632_13664 : List CellEndpoint := [
  ⟨3169971,3485178⟩,
  ⟨3169926,3485138⟩,
  ⟨3169881,3485099⟩,
  ⟨3169836,3485060⟩,
  ⟨3169792,3485021⟩,
  ⟨3169747,3484981⟩,
  ⟨3169702,3484942⟩,
  ⟨3169657,3484903⟩,
  ⟨3169613,3484864⟩,
  ⟨3169568,3484825⟩,
  ⟨3169523,3484785⟩,
  ⟨3169478,3484746⟩,
  ⟨3169434,3484707⟩,
  ⟨3169389,3484668⟩,
  ⟨3169344,3484628⟩,
  ⟨3169299,3484589⟩,
  ⟨3169255,3484550⟩,
  ⟨3169210,3484511⟩,
  ⟨3169165,3484472⟩,
  ⟨3169121,3484432⟩,
  ⟨3169076,3484393⟩,
  ⟨3169031,3484354⟩,
  ⟨3168986,3484315⟩,
  ⟨3168942,3484276⟩,
  ⟨3168897,3484236⟩,
  ⟨3168852,3484197⟩,
  ⟨3168808,3484158⟩,
  ⟨3168763,3484119⟩,
  ⟨3168718,3484080⟩,
  ⟨3168673,3484040⟩,
  ⟨3168629,3484001⟩,
  ⟨3168584,3483962⟩
]

theorem screenA135500Block13632_13664 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13632 screenA135500Boundary13664 screenA135500Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13632 screenA135500Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13664_13696 : List CellEndpoint := [
  ⟨3168539,3483923⟩,
  ⟨3168495,3483884⟩,
  ⟨3168450,3483844⟩,
  ⟨3168405,3483805⟩,
  ⟨3168361,3483766⟩,
  ⟨3168316,3483727⟩,
  ⟨3168271,3483688⟩,
  ⟨3168227,3483649⟩,
  ⟨3168182,3483610⟩,
  ⟨3168137,3483570⟩,
  ⟨3168093,3483531⟩,
  ⟨3168048,3483492⟩,
  ⟨3168003,3483453⟩,
  ⟨3167959,3483414⟩,
  ⟨3167914,3483375⟩,
  ⟨3167869,3483335⟩,
  ⟨3167825,3483296⟩,
  ⟨3167780,3483257⟩,
  ⟨3167735,3483218⟩,
  ⟨3167691,3483179⟩,
  ⟨3167646,3483140⟩,
  ⟨3167601,3483101⟩,
  ⟨3167557,3483062⟩,
  ⟨3167512,3483022⟩,
  ⟨3167467,3482983⟩,
  ⟨3167423,3482944⟩,
  ⟨3167378,3482905⟩,
  ⟨3167333,3482866⟩,
  ⟨3167289,3482827⟩,
  ⟨3167244,3482788⟩,
  ⟨3167200,3482749⟩,
  ⟨3167155,3482710⟩
]

theorem screenA135500Block13664_13696 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13664 screenA135500Boundary13696 screenA135500Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13664 screenA135500Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13696_13728 : List CellEndpoint := [
  ⟨3167110,3482670⟩,
  ⟨3167066,3482631⟩,
  ⟨3167021,3482592⟩,
  ⟨3166977,3482553⟩,
  ⟨3166932,3482514⟩,
  ⟨3166887,3482475⟩,
  ⟨3166843,3482436⟩,
  ⟨3166798,3482397⟩,
  ⟨3166753,3482358⟩,
  ⟨3166709,3482319⟩,
  ⟨3166664,3482280⟩,
  ⟨3166620,3482241⟩,
  ⟨3166575,3482201⟩,
  ⟨3166531,3482162⟩,
  ⟨3166486,3482123⟩,
  ⟨3166441,3482084⟩,
  ⟨3166397,3482045⟩,
  ⟨3166352,3482006⟩,
  ⟨3166308,3481967⟩,
  ⟨3166263,3481928⟩,
  ⟨3166218,3481889⟩,
  ⟨3166174,3481850⟩,
  ⟨3166129,3481811⟩,
  ⟨3166085,3481772⟩,
  ⟨3166040,3481733⟩,
  ⟨3165996,3481694⟩,
  ⟨3165951,3481655⟩,
  ⟨3165907,3481616⟩,
  ⟨3165862,3481577⟩,
  ⟨3165817,3481538⟩,
  ⟨3165773,3481499⟩,
  ⟨3165728,3481460⟩
]

theorem screenA135500Block13696_13728 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13696 screenA135500Boundary13728 screenA135500Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13696 screenA135500Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13728_13760 : List CellEndpoint := [
  ⟨3165684,3481421⟩,
  ⟨3165639,3481382⟩,
  ⟨3165595,3481343⟩,
  ⟨3165550,3481304⟩,
  ⟨3165506,3481265⟩,
  ⟨3165461,3481226⟩,
  ⟨3165417,3481187⟩,
  ⟨3165372,3481148⟩,
  ⟨3165327,3481109⟩,
  ⟨3165283,3481070⟩,
  ⟨3165238,3481031⟩,
  ⟨3165194,3480992⟩,
  ⟨3165149,3480953⟩,
  ⟨3165105,3480914⟩,
  ⟨3165060,3480875⟩,
  ⟨3165016,3480836⟩,
  ⟨3164971,3480797⟩,
  ⟨3164927,3480758⟩,
  ⟨3164882,3480719⟩,
  ⟨3164838,3480680⟩,
  ⟨3164793,3480641⟩,
  ⟨3164749,3480602⟩,
  ⟨3164704,3480563⟩,
  ⟨3164660,3480524⟩,
  ⟨3164615,3480485⟩,
  ⟨3164571,3480446⟩,
  ⟨3164526,3480407⟩,
  ⟨3164482,3480368⟩,
  ⟨3164437,3480329⟩,
  ⟨3164393,3480290⟩,
  ⟨3164349,3480251⟩,
  ⟨3164304,3480212⟩
]

theorem screenA135500Block13728_13760 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13728 screenA135500Boundary13760 screenA135500Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13728 screenA135500Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13760_13792 : List CellEndpoint := [
  ⟨3164260,3480173⟩,
  ⟨3164215,3480134⟩,
  ⟨3164171,3480095⟩,
  ⟨3164126,3480057⟩,
  ⟨3164082,3480018⟩,
  ⟨3164037,3479979⟩,
  ⟨3163993,3479940⟩,
  ⟨3163948,3479901⟩,
  ⟨3163904,3479862⟩,
  ⟨3163860,3479823⟩,
  ⟨3163815,3479784⟩,
  ⟨3163771,3479745⟩,
  ⟨3163726,3479706⟩,
  ⟨3163682,3479667⟩,
  ⟨3163637,3479628⟩,
  ⟨3163593,3479590⟩,
  ⟨3163548,3479551⟩,
  ⟨3163504,3479512⟩,
  ⟨3163460,3479473⟩,
  ⟨3163415,3479434⟩,
  ⟨3163371,3479395⟩,
  ⟨3163326,3479356⟩,
  ⟨3163282,3479317⟩,
  ⟨3163238,3479278⟩,
  ⟨3163193,3479239⟩,
  ⟨3163149,3479201⟩,
  ⟨3163104,3479162⟩,
  ⟨3163060,3479123⟩,
  ⟨3163016,3479084⟩,
  ⟨3162971,3479045⟩,
  ⟨3162927,3479006⟩,
  ⟨3162882,3478967⟩
]

theorem screenA135500Block13760_13792 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13760 screenA135500Boundary13792 screenA135500Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13760 screenA135500Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13792_13824 : List CellEndpoint := [
  ⟨3162838,3478929⟩,
  ⟨3162794,3478890⟩,
  ⟨3162749,3478851⟩,
  ⟨3162705,3478812⟩,
  ⟨3162660,3478773⟩,
  ⟨3162616,3478734⟩,
  ⟨3162572,3478695⟩,
  ⟨3162527,3478657⟩,
  ⟨3162483,3478618⟩,
  ⟨3162439,3478579⟩,
  ⟨3162394,3478540⟩,
  ⟨3162350,3478501⟩,
  ⟨3162306,3478462⟩,
  ⟨3162261,3478424⟩,
  ⟨3162217,3478385⟩,
  ⟨3162172,3478346⟩,
  ⟨3162128,3478307⟩,
  ⟨3162084,3478268⟩,
  ⟨3162039,3478229⟩,
  ⟨3161995,3478191⟩,
  ⟨3161951,3478152⟩,
  ⟨3161906,3478113⟩,
  ⟨3161862,3478074⟩,
  ⟨3161818,3478035⟩,
  ⟨3161773,3477997⟩,
  ⟨3161729,3477958⟩,
  ⟨3161685,3477919⟩,
  ⟨3161640,3477880⟩,
  ⟨3161596,3477841⟩,
  ⟨3161552,3477803⟩,
  ⟨3161507,3477764⟩,
  ⟨3161463,3477725⟩
]

theorem screenA135500Block13792_13824 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13792 screenA135500Boundary13824 screenA135500Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13792 screenA135500Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13312_13376 : List CellEndpoint := screenA135500Rows13312_13344++screenA135500Rows13344_13376
theorem screenA135500Block13312_13376 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13312 screenA135500Boundary13376 screenA135500Rows13312_13376 :=
  screenA135500Block13312_13344.append screenA135500Block13344_13376

def screenA135500Rows13376_13440 : List CellEndpoint := screenA135500Rows13376_13408++screenA135500Rows13408_13440
theorem screenA135500Block13376_13440 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13376 screenA135500Boundary13440 screenA135500Rows13376_13440 :=
  screenA135500Block13376_13408.append screenA135500Block13408_13440

def screenA135500Rows13312_13440 : List CellEndpoint := screenA135500Rows13312_13376++screenA135500Rows13376_13440
theorem screenA135500Block13312_13440 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13312 screenA135500Boundary13440 screenA135500Rows13312_13440 :=
  screenA135500Block13312_13376.append screenA135500Block13376_13440

def screenA135500Rows13440_13504 : List CellEndpoint := screenA135500Rows13440_13472++screenA135500Rows13472_13504
theorem screenA135500Block13440_13504 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13440 screenA135500Boundary13504 screenA135500Rows13440_13504 :=
  screenA135500Block13440_13472.append screenA135500Block13472_13504

def screenA135500Rows13504_13568 : List CellEndpoint := screenA135500Rows13504_13536++screenA135500Rows13536_13568
theorem screenA135500Block13504_13568 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13504 screenA135500Boundary13568 screenA135500Rows13504_13568 :=
  screenA135500Block13504_13536.append screenA135500Block13536_13568

def screenA135500Rows13440_13568 : List CellEndpoint := screenA135500Rows13440_13504++screenA135500Rows13504_13568
theorem screenA135500Block13440_13568 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13440 screenA135500Boundary13568 screenA135500Rows13440_13568 :=
  screenA135500Block13440_13504.append screenA135500Block13504_13568

def screenA135500Rows13312_13568 : List CellEndpoint := screenA135500Rows13312_13440++screenA135500Rows13440_13568
theorem screenA135500Block13312_13568 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13312 screenA135500Boundary13568 screenA135500Rows13312_13568 :=
  screenA135500Block13312_13440.append screenA135500Block13440_13568

def screenA135500Rows13568_13632 : List CellEndpoint := screenA135500Rows13568_13600++screenA135500Rows13600_13632
theorem screenA135500Block13568_13632 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13568 screenA135500Boundary13632 screenA135500Rows13568_13632 :=
  screenA135500Block13568_13600.append screenA135500Block13600_13632

def screenA135500Rows13632_13696 : List CellEndpoint := screenA135500Rows13632_13664++screenA135500Rows13664_13696
theorem screenA135500Block13632_13696 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13632 screenA135500Boundary13696 screenA135500Rows13632_13696 :=
  screenA135500Block13632_13664.append screenA135500Block13664_13696

def screenA135500Rows13568_13696 : List CellEndpoint := screenA135500Rows13568_13632++screenA135500Rows13632_13696
theorem screenA135500Block13568_13696 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13568 screenA135500Boundary13696 screenA135500Rows13568_13696 :=
  screenA135500Block13568_13632.append screenA135500Block13632_13696

def screenA135500Rows13696_13760 : List CellEndpoint := screenA135500Rows13696_13728++screenA135500Rows13728_13760
theorem screenA135500Block13696_13760 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13696 screenA135500Boundary13760 screenA135500Rows13696_13760 :=
  screenA135500Block13696_13728.append screenA135500Block13728_13760

def screenA135500Rows13760_13824 : List CellEndpoint := screenA135500Rows13760_13792++screenA135500Rows13792_13824
theorem screenA135500Block13760_13824 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13760 screenA135500Boundary13824 screenA135500Rows13760_13824 :=
  screenA135500Block13760_13792.append screenA135500Block13792_13824

def screenA135500Rows13696_13824 : List CellEndpoint := screenA135500Rows13696_13760++screenA135500Rows13760_13824
theorem screenA135500Block13696_13824 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13696 screenA135500Boundary13824 screenA135500Rows13696_13824 :=
  screenA135500Block13696_13760.append screenA135500Block13760_13824

def screenA135500Rows13568_13824 : List CellEndpoint := screenA135500Rows13568_13696++screenA135500Rows13696_13824
theorem screenA135500Block13568_13824 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13568 screenA135500Boundary13824 screenA135500Rows13568_13824 :=
  screenA135500Block13568_13696.append screenA135500Block13696_13824

def screenA135500Rows13312_13824 : List CellEndpoint := screenA135500Rows13312_13568++screenA135500Rows13568_13824
theorem screenA135500Block13312_13824 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13312 screenA135500Boundary13824 screenA135500Rows13312_13824 :=
  screenA135500Block13312_13568.append screenA135500Block13568_13824

end V8.RealModel.ScreenGrid
