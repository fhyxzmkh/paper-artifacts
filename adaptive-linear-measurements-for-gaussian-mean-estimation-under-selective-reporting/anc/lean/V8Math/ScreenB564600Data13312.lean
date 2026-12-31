import V8Math.ScreenB564600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB564600Rows13312_13344 : List CellEndpoint := [
  ⟨3601081,3882135⟩,
  ⟨3601040,3882098⟩,
  ⟨3601000,3882062⟩,
  ⟨3600959,3882025⟩,
  ⟨3600919,3881989⟩,
  ⟨3600879,3881952⟩,
  ⟨3600838,3881915⟩,
  ⟨3600798,3881879⟩,
  ⟨3600757,3881842⟩,
  ⟨3600717,3881806⟩,
  ⟨3600676,3881769⟩,
  ⟨3600636,3881733⟩,
  ⟨3600595,3881696⟩,
  ⟨3600555,3881660⟩,
  ⟨3600515,3881623⟩,
  ⟨3600474,3881587⟩,
  ⟨3600434,3881551⟩,
  ⟨3600393,3881514⟩,
  ⟨3600353,3881478⟩,
  ⟨3600312,3881441⟩,
  ⟨3600272,3881405⟩,
  ⟨3600232,3881368⟩,
  ⟨3600191,3881332⟩,
  ⟨3600151,3881295⟩,
  ⟨3600110,3881259⟩,
  ⟨3600070,3881222⟩,
  ⟨3600029,3881186⟩,
  ⟨3599989,3881149⟩,
  ⟨3599949,3881113⟩,
  ⟨3599908,3881076⟩,
  ⟨3599868,3881040⟩,
  ⟨3599827,3881003⟩
]

theorem screenB564600Block13312_13344 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13312 screenB564600Boundary13344 screenB564600Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13312 screenB564600Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13344_13376 : List CellEndpoint := [
  ⟨3599787,3880967⟩,
  ⟨3599747,3880931⟩,
  ⟨3599706,3880894⟩,
  ⟨3599666,3880858⟩,
  ⟨3599625,3880821⟩,
  ⟨3599585,3880785⟩,
  ⟨3599545,3880748⟩,
  ⟨3599504,3880712⟩,
  ⟨3599464,3880676⟩,
  ⟨3599424,3880639⟩,
  ⟨3599383,3880603⟩,
  ⟨3599343,3880566⟩,
  ⟨3599302,3880530⟩,
  ⟨3599262,3880493⟩,
  ⟨3599222,3880457⟩,
  ⟨3599181,3880421⟩,
  ⟨3599141,3880384⟩,
  ⟨3599101,3880348⟩,
  ⟨3599060,3880311⟩,
  ⟨3599020,3880275⟩,
  ⟨3598980,3880239⟩,
  ⟨3598939,3880202⟩,
  ⟨3598899,3880166⟩,
  ⟨3598859,3880129⟩,
  ⟨3598818,3880093⟩,
  ⟨3598778,3880057⟩,
  ⟨3598738,3880020⟩,
  ⟨3598697,3879984⟩,
  ⟨3598657,3879947⟩,
  ⟨3598617,3879911⟩,
  ⟨3598576,3879875⟩,
  ⟨3598536,3879838⟩
]

theorem screenB564600Block13344_13376 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13344 screenB564600Boundary13376 screenB564600Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13344 screenB564600Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13376_13408 : List CellEndpoint := [
  ⟨3598496,3879802⟩,
  ⟨3598455,3879766⟩,
  ⟨3598415,3879729⟩,
  ⟨3598375,3879693⟩,
  ⟨3598334,3879657⟩,
  ⟨3598294,3879620⟩,
  ⟨3598254,3879584⟩,
  ⟨3598214,3879547⟩,
  ⟨3598173,3879511⟩,
  ⟨3598133,3879475⟩,
  ⟨3598093,3879438⟩,
  ⟨3598052,3879402⟩,
  ⟨3598012,3879366⟩,
  ⟨3597972,3879329⟩,
  ⟨3597932,3879293⟩,
  ⟨3597891,3879257⟩,
  ⟨3597851,3879220⟩,
  ⟨3597811,3879184⟩,
  ⟨3597770,3879148⟩,
  ⟨3597730,3879111⟩,
  ⟨3597690,3879075⟩,
  ⟨3597650,3879039⟩,
  ⟨3597609,3879002⟩,
  ⟨3597569,3878966⟩,
  ⟨3597529,3878930⟩,
  ⟨3597489,3878893⟩,
  ⟨3597448,3878857⟩,
  ⟨3597408,3878821⟩,
  ⟨3597368,3878785⟩,
  ⟨3597328,3878748⟩,
  ⟨3597287,3878712⟩,
  ⟨3597247,3878676⟩
]

theorem screenB564600Block13376_13408 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13376 screenB564600Boundary13408 screenB564600Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13376 screenB564600Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13408_13440 : List CellEndpoint := [
  ⟨3597207,3878639⟩,
  ⟨3597167,3878603⟩,
  ⟨3597126,3878567⟩,
  ⟨3597086,3878531⟩,
  ⟨3597046,3878494⟩,
  ⟨3597006,3878458⟩,
  ⟨3596965,3878422⟩,
  ⟨3596925,3878385⟩,
  ⟨3596885,3878349⟩,
  ⟨3596845,3878313⟩,
  ⟨3596804,3878277⟩,
  ⟨3596764,3878240⟩,
  ⟨3596724,3878204⟩,
  ⟨3596684,3878168⟩,
  ⟨3596644,3878132⟩,
  ⟨3596603,3878095⟩,
  ⟨3596563,3878059⟩,
  ⟨3596523,3878023⟩,
  ⟨3596483,3877986⟩,
  ⟨3596443,3877950⟩,
  ⟨3596402,3877914⟩,
  ⟨3596362,3877878⟩,
  ⟨3596322,3877842⟩,
  ⟨3596282,3877805⟩,
  ⟨3596242,3877769⟩,
  ⟨3596201,3877733⟩,
  ⟨3596161,3877697⟩,
  ⟨3596121,3877660⟩,
  ⟨3596081,3877624⟩,
  ⟨3596041,3877588⟩,
  ⟨3596001,3877552⟩,
  ⟨3595960,3877515⟩
]

theorem screenB564600Block13408_13440 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13408 screenB564600Boundary13440 screenB564600Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13408 screenB564600Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13440_13472 : List CellEndpoint := [
  ⟨3595920,3877479⟩,
  ⟨3595880,3877443⟩,
  ⟨3595840,3877407⟩,
  ⟨3595800,3877371⟩,
  ⟨3595760,3877334⟩,
  ⟨3595719,3877298⟩,
  ⟨3595679,3877262⟩,
  ⟨3595639,3877226⟩,
  ⟨3595599,3877190⟩,
  ⟨3595559,3877153⟩,
  ⟨3595519,3877117⟩,
  ⟨3595479,3877081⟩,
  ⟨3595438,3877045⟩,
  ⟨3595398,3877009⟩,
  ⟨3595358,3876972⟩,
  ⟨3595318,3876936⟩,
  ⟨3595278,3876900⟩,
  ⟨3595238,3876864⟩,
  ⟨3595198,3876828⟩,
  ⟨3595158,3876792⟩,
  ⟨3595117,3876755⟩,
  ⟨3595077,3876719⟩,
  ⟨3595037,3876683⟩,
  ⟨3594997,3876647⟩,
  ⟨3594957,3876611⟩,
  ⟨3594917,3876575⟩,
  ⟨3594877,3876538⟩,
  ⟨3594837,3876502⟩,
  ⟨3594797,3876466⟩,
  ⟨3594756,3876430⟩,
  ⟨3594716,3876394⟩,
  ⟨3594676,3876358⟩
]

theorem screenB564600Block13440_13472 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13440 screenB564600Boundary13472 screenB564600Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13440 screenB564600Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13472_13504 : List CellEndpoint := [
  ⟨3594636,3876322⟩,
  ⟨3594596,3876285⟩,
  ⟨3594556,3876249⟩,
  ⟨3594516,3876213⟩,
  ⟨3594476,3876177⟩,
  ⟨3594436,3876141⟩,
  ⟨3594396,3876105⟩,
  ⟨3594356,3876069⟩,
  ⟨3594315,3876033⟩,
  ⟨3594275,3875996⟩,
  ⟨3594235,3875960⟩,
  ⟨3594195,3875924⟩,
  ⟨3594155,3875888⟩,
  ⟨3594115,3875852⟩,
  ⟨3594075,3875816⟩,
  ⟨3594035,3875780⟩,
  ⟨3593995,3875744⟩,
  ⟨3593955,3875708⟩,
  ⟨3593915,3875671⟩,
  ⟨3593875,3875635⟩,
  ⟨3593835,3875599⟩,
  ⟨3593795,3875563⟩,
  ⟨3593755,3875527⟩,
  ⟨3593715,3875491⟩,
  ⟨3593675,3875455⟩,
  ⟨3593635,3875419⟩,
  ⟨3593595,3875383⟩,
  ⟨3593555,3875347⟩,
  ⟨3593514,3875311⟩,
  ⟨3593474,3875274⟩,
  ⟨3593434,3875238⟩,
  ⟨3593394,3875202⟩
]

theorem screenB564600Block13472_13504 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13472 screenB564600Boundary13504 screenB564600Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13472 screenB564600Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13504_13536 : List CellEndpoint := [
  ⟨3593354,3875166⟩,
  ⟨3593314,3875130⟩,
  ⟨3593274,3875094⟩,
  ⟨3593234,3875058⟩,
  ⟨3593194,3875022⟩,
  ⟨3593154,3874986⟩,
  ⟨3593114,3874950⟩,
  ⟨3593074,3874914⟩,
  ⟨3593034,3874878⟩,
  ⟨3592994,3874842⟩,
  ⟨3592954,3874806⟩,
  ⟨3592914,3874770⟩,
  ⟨3592874,3874734⟩,
  ⟨3592834,3874698⟩,
  ⟨3592794,3874662⟩,
  ⟨3592754,3874626⟩,
  ⟨3592714,3874590⟩,
  ⟨3592674,3874554⟩,
  ⟨3592634,3874518⟩,
  ⟨3592595,3874482⟩,
  ⟨3592555,3874445⟩,
  ⟨3592515,3874409⟩,
  ⟨3592475,3874373⟩,
  ⟨3592435,3874337⟩,
  ⟨3592395,3874301⟩,
  ⟨3592355,3874265⟩,
  ⟨3592315,3874229⟩,
  ⟨3592275,3874193⟩,
  ⟨3592235,3874157⟩,
  ⟨3592195,3874121⟩,
  ⟨3592155,3874085⟩,
  ⟨3592115,3874049⟩
]

theorem screenB564600Block13504_13536 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13504 screenB564600Boundary13536 screenB564600Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13504 screenB564600Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13536_13568 : List CellEndpoint := [
  ⟨3592075,3874013⟩,
  ⟨3592035,3873977⟩,
  ⟨3591995,3873941⟩,
  ⟨3591955,3873906⟩,
  ⟨3591915,3873870⟩,
  ⟨3591875,3873834⟩,
  ⟨3591836,3873798⟩,
  ⟨3591796,3873762⟩,
  ⟨3591756,3873726⟩,
  ⟨3591716,3873690⟩,
  ⟨3591676,3873654⟩,
  ⟨3591636,3873618⟩,
  ⟨3591596,3873582⟩,
  ⟨3591556,3873546⟩,
  ⟨3591516,3873510⟩,
  ⟨3591476,3873474⟩,
  ⟨3591436,3873438⟩,
  ⟨3591396,3873402⟩,
  ⟨3591357,3873366⟩,
  ⟨3591317,3873330⟩,
  ⟨3591277,3873294⟩,
  ⟨3591237,3873258⟩,
  ⟨3591197,3873222⟩,
  ⟨3591157,3873186⟩,
  ⟨3591117,3873150⟩,
  ⟨3591077,3873114⟩,
  ⟨3591037,3873079⟩,
  ⟨3590998,3873043⟩,
  ⟨3590958,3873007⟩,
  ⟨3590918,3872971⟩,
  ⟨3590878,3872935⟩,
  ⟨3590838,3872899⟩
]

theorem screenB564600Block13536_13568 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13536 screenB564600Boundary13568 screenB564600Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13536 screenB564600Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13568_13600 : List CellEndpoint := [
  ⟨3590798,3872863⟩,
  ⟨3590758,3872827⟩,
  ⟨3590718,3872791⟩,
  ⟨3590679,3872755⟩,
  ⟨3590639,3872719⟩,
  ⟨3590599,3872684⟩,
  ⟨3590559,3872648⟩,
  ⟨3590519,3872612⟩,
  ⟨3590479,3872576⟩,
  ⟨3590439,3872540⟩,
  ⟨3590400,3872504⟩,
  ⟨3590360,3872468⟩,
  ⟨3590320,3872432⟩,
  ⟨3590280,3872396⟩,
  ⟨3590240,3872361⟩,
  ⟨3590200,3872325⟩,
  ⟨3590161,3872289⟩,
  ⟨3590121,3872253⟩,
  ⟨3590081,3872217⟩,
  ⟨3590041,3872181⟩,
  ⟨3590001,3872145⟩,
  ⟨3589961,3872109⟩,
  ⟨3589922,3872074⟩,
  ⟨3589882,3872038⟩,
  ⟨3589842,3872002⟩,
  ⟨3589802,3871966⟩,
  ⟨3589762,3871930⟩,
  ⟨3589723,3871894⟩,
  ⟨3589683,3871858⟩,
  ⟨3589643,3871823⟩,
  ⟨3589603,3871787⟩,
  ⟨3589563,3871751⟩
]

theorem screenB564600Block13568_13600 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13568 screenB564600Boundary13600 screenB564600Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13568 screenB564600Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13600_13632 : List CellEndpoint := [
  ⟨3589524,3871715⟩,
  ⟨3589484,3871679⟩,
  ⟨3589444,3871643⟩,
  ⟨3589404,3871608⟩,
  ⟨3589364,3871572⟩,
  ⟨3589325,3871536⟩,
  ⟨3589285,3871500⟩,
  ⟨3589245,3871464⟩,
  ⟨3589205,3871428⟩,
  ⟨3589165,3871393⟩,
  ⟨3589126,3871357⟩,
  ⟨3589086,3871321⟩,
  ⟨3589046,3871285⟩,
  ⟨3589006,3871249⟩,
  ⟨3588967,3871214⟩,
  ⟨3588927,3871178⟩,
  ⟨3588887,3871142⟩,
  ⟨3588847,3871106⟩,
  ⟨3588808,3871070⟩,
  ⟨3588768,3871035⟩,
  ⟨3588728,3870999⟩,
  ⟨3588688,3870963⟩,
  ⟨3588649,3870927⟩,
  ⟨3588609,3870891⟩,
  ⟨3588569,3870856⟩,
  ⟨3588529,3870820⟩,
  ⟨3588490,3870784⟩,
  ⟨3588450,3870748⟩,
  ⟨3588410,3870713⟩,
  ⟨3588370,3870677⟩,
  ⟨3588331,3870641⟩,
  ⟨3588291,3870605⟩
]

theorem screenB564600Block13600_13632 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13600 screenB564600Boundary13632 screenB564600Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13600 screenB564600Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13632_13664 : List CellEndpoint := [
  ⟨3588251,3870569⟩,
  ⟨3588211,3870534⟩,
  ⟨3588172,3870498⟩,
  ⟨3588132,3870462⟩,
  ⟨3588092,3870426⟩,
  ⟨3588053,3870391⟩,
  ⟨3588013,3870355⟩,
  ⟨3587973,3870319⟩,
  ⟨3587933,3870283⟩,
  ⟨3587894,3870248⟩,
  ⟨3587854,3870212⟩,
  ⟨3587814,3870176⟩,
  ⟨3587775,3870140⟩,
  ⟨3587735,3870105⟩,
  ⟨3587695,3870069⟩,
  ⟨3587656,3870033⟩,
  ⟨3587616,3869998⟩,
  ⟨3587576,3869962⟩,
  ⟨3587537,3869926⟩,
  ⟨3587497,3869890⟩,
  ⟨3587457,3869855⟩,
  ⟨3587418,3869819⟩,
  ⟨3587378,3869783⟩,
  ⟨3587338,3869747⟩,
  ⟨3587299,3869712⟩,
  ⟨3587259,3869676⟩,
  ⟨3587219,3869640⟩,
  ⟨3587180,3869605⟩,
  ⟨3587140,3869569⟩,
  ⟨3587100,3869533⟩,
  ⟨3587061,3869498⟩,
  ⟨3587021,3869462⟩
]

theorem screenB564600Block13632_13664 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13632 screenB564600Boundary13664 screenB564600Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13632 screenB564600Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13664_13696 : List CellEndpoint := [
  ⟨3586981,3869426⟩,
  ⟨3586942,3869391⟩,
  ⟨3586902,3869355⟩,
  ⟨3586862,3869319⟩,
  ⟨3586823,3869283⟩,
  ⟨3586783,3869248⟩,
  ⟨3586743,3869212⟩,
  ⟨3586704,3869176⟩,
  ⟨3586664,3869141⟩,
  ⟨3586625,3869105⟩,
  ⟨3586585,3869069⟩,
  ⟨3586545,3869034⟩,
  ⟨3586506,3868998⟩,
  ⟨3586466,3868962⟩,
  ⟨3586426,3868927⟩,
  ⟨3586387,3868891⟩,
  ⟨3586347,3868855⟩,
  ⟨3586308,3868820⟩,
  ⟨3586268,3868784⟩,
  ⟨3586228,3868749⟩,
  ⟨3586189,3868713⟩,
  ⟨3586149,3868677⟩,
  ⟨3586110,3868642⟩,
  ⟨3586070,3868606⟩,
  ⟨3586030,3868570⟩,
  ⟨3585991,3868535⟩,
  ⟨3585951,3868499⟩,
  ⟨3585912,3868463⟩,
  ⟨3585872,3868428⟩,
  ⟨3585833,3868392⟩,
  ⟨3585793,3868357⟩,
  ⟨3585753,3868321⟩
]

theorem screenB564600Block13664_13696 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13664 screenB564600Boundary13696 screenB564600Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13664 screenB564600Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13696_13728 : List CellEndpoint := [
  ⟨3585714,3868285⟩,
  ⟨3585674,3868250⟩,
  ⟨3585635,3868214⟩,
  ⟨3585595,3868179⟩,
  ⟨3585555,3868143⟩,
  ⟨3585516,3868107⟩,
  ⟨3585476,3868072⟩,
  ⟨3585437,3868036⟩,
  ⟨3585397,3868000⟩,
  ⟨3585358,3867965⟩,
  ⟨3585318,3867929⟩,
  ⟨3585279,3867894⟩,
  ⟨3585239,3867858⟩,
  ⟨3585200,3867823⟩,
  ⟨3585160,3867787⟩,
  ⟨3585120,3867751⟩,
  ⟨3585081,3867716⟩,
  ⟨3585041,3867680⟩,
  ⟨3585002,3867645⟩,
  ⟨3584962,3867609⟩,
  ⟨3584923,3867574⟩,
  ⟨3584883,3867538⟩,
  ⟨3584844,3867502⟩,
  ⟨3584804,3867467⟩,
  ⟨3584765,3867431⟩,
  ⟨3584725,3867396⟩,
  ⟨3584686,3867360⟩,
  ⟨3584646,3867325⟩,
  ⟨3584607,3867289⟩,
  ⟨3584567,3867253⟩,
  ⟨3584528,3867218⟩,
  ⟨3584488,3867182⟩
]

theorem screenB564600Block13696_13728 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13696 screenB564600Boundary13728 screenB564600Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13696 screenB564600Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13728_13760 : List CellEndpoint := [
  ⟨3584449,3867147⟩,
  ⟨3584409,3867111⟩,
  ⟨3584370,3867076⟩,
  ⟨3584330,3867040⟩,
  ⟨3584291,3867005⟩,
  ⟨3584251,3866969⟩,
  ⟨3584212,3866934⟩,
  ⟨3584172,3866898⟩,
  ⟨3584133,3866863⟩,
  ⟨3584093,3866827⟩,
  ⟨3584054,3866792⟩,
  ⟨3584014,3866756⟩,
  ⟨3583975,3866721⟩,
  ⟨3583935,3866685⟩,
  ⟨3583896,3866649⟩,
  ⟨3583856,3866614⟩,
  ⟨3583817,3866578⟩,
  ⟨3583777,3866543⟩,
  ⟨3583738,3866507⟩,
  ⟨3583698,3866472⟩,
  ⟨3583659,3866436⟩,
  ⟨3583619,3866401⟩,
  ⟨3583580,3866365⟩,
  ⟨3583541,3866330⟩,
  ⟨3583501,3866295⟩,
  ⟨3583462,3866259⟩,
  ⟨3583422,3866224⟩,
  ⟨3583383,3866188⟩,
  ⟨3583343,3866153⟩,
  ⟨3583304,3866117⟩,
  ⟨3583264,3866082⟩,
  ⟨3583225,3866046⟩
]

theorem screenB564600Block13728_13760 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13728 screenB564600Boundary13760 screenB564600Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13728 screenB564600Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13760_13792 : List CellEndpoint := [
  ⟨3583186,3866011⟩,
  ⟨3583146,3865975⟩,
  ⟨3583107,3865940⟩,
  ⟨3583067,3865904⟩,
  ⟨3583028,3865869⟩,
  ⟨3582988,3865833⟩,
  ⟨3582949,3865798⟩,
  ⟨3582910,3865762⟩,
  ⟨3582870,3865727⟩,
  ⟨3582831,3865692⟩,
  ⟨3582791,3865656⟩,
  ⟨3582752,3865621⟩,
  ⟨3582712,3865585⟩,
  ⟨3582673,3865550⟩,
  ⟨3582634,3865514⟩,
  ⟨3582594,3865479⟩,
  ⟨3582555,3865444⟩,
  ⟨3582515,3865408⟩,
  ⟨3582476,3865373⟩,
  ⟨3582437,3865337⟩,
  ⟨3582397,3865302⟩,
  ⟨3582358,3865266⟩,
  ⟨3582318,3865231⟩,
  ⟨3582279,3865196⟩,
  ⟨3582240,3865160⟩,
  ⟨3582200,3865125⟩,
  ⟨3582161,3865089⟩,
  ⟨3582122,3865054⟩,
  ⟨3582082,3865018⟩,
  ⟨3582043,3864983⟩,
  ⟨3582003,3864948⟩,
  ⟨3581964,3864912⟩
]

theorem screenB564600Block13760_13792 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13760 screenB564600Boundary13792 screenB564600Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13760 screenB564600Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13792_13824 : List CellEndpoint := [
  ⟨3581925,3864877⟩,
  ⟨3581885,3864841⟩,
  ⟨3581846,3864806⟩,
  ⟨3581807,3864771⟩,
  ⟨3581767,3864735⟩,
  ⟨3581728,3864700⟩,
  ⟨3581689,3864665⟩,
  ⟨3581649,3864629⟩,
  ⟨3581610,3864594⟩,
  ⟨3581571,3864558⟩,
  ⟨3581531,3864523⟩,
  ⟨3581492,3864488⟩,
  ⟨3581453,3864452⟩,
  ⟨3581413,3864417⟩,
  ⟨3581374,3864382⟩,
  ⟨3581335,3864346⟩,
  ⟨3581295,3864311⟩,
  ⟨3581256,3864276⟩,
  ⟨3581217,3864240⟩,
  ⟨3581177,3864205⟩,
  ⟨3581138,3864169⟩,
  ⟨3581099,3864134⟩,
  ⟨3581059,3864099⟩,
  ⟨3581020,3864063⟩,
  ⟨3580981,3864028⟩,
  ⟨3580941,3863993⟩,
  ⟨3580902,3863957⟩,
  ⟨3580863,3863922⟩,
  ⟨3580824,3863887⟩,
  ⟨3580784,3863851⟩,
  ⟨3580745,3863816⟩,
  ⟨3580706,3863781⟩
]

theorem screenB564600Block13792_13824 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13792 screenB564600Boundary13824 screenB564600Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13792 screenB564600Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13824_13856 : List CellEndpoint := [
  ⟨3580666,3863745⟩,
  ⟨3580627,3863710⟩,
  ⟨3580588,3863675⟩,
  ⟨3580549,3863639⟩,
  ⟨3580509,3863604⟩,
  ⟨3580470,3863569⟩,
  ⟨3580431,3863534⟩,
  ⟨3580391,3863498⟩,
  ⟨3580352,3863463⟩,
  ⟨3580313,3863428⟩,
  ⟨3580274,3863392⟩,
  ⟨3580234,3863357⟩,
  ⟨3580195,3863322⟩,
  ⟨3580156,3863286⟩,
  ⟨3580117,3863251⟩,
  ⟨3580077,3863216⟩,
  ⟨3580038,3863181⟩,
  ⟨3579999,3863145⟩,
  ⟨3579960,3863110⟩,
  ⟨3579920,3863075⟩,
  ⟨3579881,3863039⟩,
  ⟨3579842,3863004⟩,
  ⟨3579803,3862969⟩,
  ⟨3579763,3862934⟩,
  ⟨3579724,3862898⟩,
  ⟨3579685,3862863⟩,
  ⟨3579646,3862828⟩,
  ⟨3579606,3862793⟩,
  ⟨3579567,3862757⟩,
  ⟨3579528,3862722⟩,
  ⟨3579489,3862687⟩,
  ⟨3579450,3862652⟩
]

theorem screenB564600Block13824_13856 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13824 screenB564600Boundary13856 screenB564600Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13824 screenB564600Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13856_13888 : List CellEndpoint := [
  ⟨3579410,3862616⟩,
  ⟨3579371,3862581⟩,
  ⟨3579332,3862546⟩,
  ⟨3579293,3862511⟩,
  ⟨3579254,3862475⟩,
  ⟨3579214,3862440⟩,
  ⟨3579175,3862405⟩,
  ⟨3579136,3862370⟩,
  ⟨3579097,3862334⟩,
  ⟨3579058,3862299⟩,
  ⟨3579018,3862264⟩,
  ⟨3578979,3862229⟩,
  ⟨3578940,3862193⟩,
  ⟨3578901,3862158⟩,
  ⟨3578862,3862123⟩,
  ⟨3578822,3862088⟩,
  ⟨3578783,3862053⟩,
  ⟨3578744,3862017⟩,
  ⟨3578705,3861982⟩,
  ⟨3578666,3861947⟩,
  ⟨3578627,3861912⟩,
  ⟨3578587,3861877⟩,
  ⟨3578548,3861841⟩,
  ⟨3578509,3861806⟩,
  ⟨3578470,3861771⟩,
  ⟨3578431,3861736⟩,
  ⟨3578392,3861701⟩,
  ⟨3578352,3861665⟩,
  ⟨3578313,3861630⟩,
  ⟨3578274,3861595⟩,
  ⟨3578235,3861560⟩,
  ⟨3578196,3861525⟩
]

theorem screenB564600Block13856_13888 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13856 screenB564600Boundary13888 screenB564600Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13856 screenB564600Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13888_13920 : List CellEndpoint := [
  ⟨3578157,3861489⟩,
  ⟨3578117,3861454⟩,
  ⟨3578078,3861419⟩,
  ⟨3578039,3861384⟩,
  ⟨3578000,3861349⟩,
  ⟨3577961,3861314⟩,
  ⟨3577922,3861278⟩,
  ⟨3577883,3861243⟩,
  ⟨3577843,3861208⟩,
  ⟨3577804,3861173⟩,
  ⟨3577765,3861138⟩,
  ⟨3577726,3861103⟩,
  ⟨3577687,3861067⟩,
  ⟨3577648,3861032⟩,
  ⟨3577609,3860997⟩,
  ⟨3577570,3860962⟩,
  ⟨3577530,3860927⟩,
  ⟨3577491,3860892⟩,
  ⟨3577452,3860857⟩,
  ⟨3577413,3860821⟩,
  ⟨3577374,3860786⟩,
  ⟨3577335,3860751⟩,
  ⟨3577296,3860716⟩,
  ⟨3577257,3860681⟩,
  ⟨3577218,3860646⟩,
  ⟨3577179,3860611⟩,
  ⟨3577139,3860576⟩,
  ⟨3577100,3860540⟩,
  ⟨3577061,3860505⟩,
  ⟨3577022,3860470⟩,
  ⟨3576983,3860435⟩,
  ⟨3576944,3860400⟩
]

theorem screenB564600Block13888_13920 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13888 screenB564600Boundary13920 screenB564600Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13888 screenB564600Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13920_13952 : List CellEndpoint := [
  ⟨3576905,3860365⟩,
  ⟨3576866,3860330⟩,
  ⟨3576827,3860295⟩,
  ⟨3576788,3860260⟩,
  ⟨3576749,3860224⟩,
  ⟨3576710,3860189⟩,
  ⟨3576671,3860154⟩,
  ⟨3576631,3860119⟩,
  ⟨3576592,3860084⟩,
  ⟨3576553,3860049⟩,
  ⟨3576514,3860014⟩,
  ⟨3576475,3859979⟩,
  ⟨3576436,3859944⟩,
  ⟨3576397,3859909⟩,
  ⟨3576358,3859874⟩,
  ⟨3576319,3859839⟩,
  ⟨3576280,3859803⟩,
  ⟨3576241,3859768⟩,
  ⟨3576202,3859733⟩,
  ⟨3576163,3859698⟩,
  ⟨3576124,3859663⟩,
  ⟨3576085,3859628⟩,
  ⟨3576046,3859593⟩,
  ⟨3576007,3859558⟩,
  ⟨3575968,3859523⟩,
  ⟨3575929,3859488⟩,
  ⟨3575890,3859453⟩,
  ⟨3575851,3859418⟩,
  ⟨3575812,3859383⟩,
  ⟨3575773,3859348⟩,
  ⟨3575734,3859313⟩,
  ⟨3575695,3859278⟩
]

theorem screenB564600Block13920_13952 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13920 screenB564600Boundary13952 screenB564600Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13920 screenB564600Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13952_13984 : List CellEndpoint := [
  ⟨3575656,3859243⟩,
  ⟨3575617,3859208⟩,
  ⟨3575578,3859173⟩,
  ⟨3575539,3859138⟩,
  ⟨3575500,3859102⟩,
  ⟨3575461,3859067⟩,
  ⟨3575422,3859032⟩,
  ⟨3575383,3858997⟩,
  ⟨3575344,3858962⟩,
  ⟨3575305,3858927⟩,
  ⟨3575266,3858892⟩,
  ⟨3575227,3858857⟩,
  ⟨3575188,3858822⟩,
  ⟨3575149,3858787⟩,
  ⟨3575110,3858752⟩,
  ⟨3575071,3858717⟩,
  ⟨3575032,3858682⟩,
  ⟨3574993,3858647⟩,
  ⟨3574954,3858612⟩,
  ⟨3574915,3858577⟩,
  ⟨3574876,3858542⟩,
  ⟨3574837,3858507⟩,
  ⟨3574798,3858472⟩,
  ⟨3574759,3858437⟩,
  ⟨3574720,3858402⟩,
  ⟨3574681,3858367⟩,
  ⟨3574642,3858332⟩,
  ⟨3574603,3858297⟩,
  ⟨3574564,3858263⟩,
  ⟨3574525,3858228⟩,
  ⟨3574486,3858193⟩,
  ⟨3574447,3858158⟩
]

theorem screenB564600Block13952_13984 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13952 screenB564600Boundary13984 screenB564600Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13952 screenB564600Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13984_14016 : List CellEndpoint := [
  ⟨3574408,3858123⟩,
  ⟨3574370,3858088⟩,
  ⟨3574331,3858053⟩,
  ⟨3574292,3858018⟩,
  ⟨3574253,3857983⟩,
  ⟨3574214,3857948⟩,
  ⟨3574175,3857913⟩,
  ⟨3574136,3857878⟩,
  ⟨3574097,3857843⟩,
  ⟨3574058,3857808⟩,
  ⟨3574019,3857773⟩,
  ⟨3573980,3857738⟩,
  ⟨3573941,3857703⟩,
  ⟨3573903,3857668⟩,
  ⟨3573864,3857633⟩,
  ⟨3573825,3857598⟩,
  ⟨3573786,3857563⟩,
  ⟨3573747,3857529⟩,
  ⟨3573708,3857494⟩,
  ⟨3573669,3857459⟩,
  ⟨3573630,3857424⟩,
  ⟨3573591,3857389⟩,
  ⟨3573552,3857354⟩,
  ⟨3573514,3857319⟩,
  ⟨3573475,3857284⟩,
  ⟨3573436,3857249⟩,
  ⟨3573397,3857214⟩,
  ⟨3573358,3857179⟩,
  ⟨3573319,3857145⟩,
  ⟨3573280,3857110⟩,
  ⟨3573241,3857075⟩,
  ⟨3573203,3857040⟩
]

theorem screenB564600Block13984_14016 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13984 screenB564600Boundary14016 screenB564600Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 13984 screenB564600Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14016_14048 : List CellEndpoint := [
  ⟨3573164,3857005⟩,
  ⟨3573125,3856970⟩,
  ⟨3573086,3856935⟩,
  ⟨3573047,3856900⟩,
  ⟨3573008,3856865⟩,
  ⟨3572969,3856830⟩,
  ⟨3572931,3856796⟩,
  ⟨3572892,3856761⟩,
  ⟨3572853,3856726⟩,
  ⟨3572814,3856691⟩,
  ⟨3572775,3856656⟩,
  ⟨3572736,3856621⟩,
  ⟨3572697,3856586⟩,
  ⟨3572659,3856552⟩,
  ⟨3572620,3856517⟩,
  ⟨3572581,3856482⟩,
  ⟨3572542,3856447⟩,
  ⟨3572503,3856412⟩,
  ⟨3572464,3856377⟩,
  ⟨3572426,3856342⟩,
  ⟨3572387,3856308⟩,
  ⟨3572348,3856273⟩,
  ⟨3572309,3856238⟩,
  ⟨3572270,3856203⟩,
  ⟨3572232,3856168⟩,
  ⟨3572193,3856133⟩,
  ⟨3572154,3856098⟩,
  ⟨3572115,3856064⟩,
  ⟨3572076,3856029⟩,
  ⟨3572038,3855994⟩,
  ⟨3571999,3855959⟩,
  ⟨3571960,3855924⟩
]

theorem screenB564600Block14016_14048 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14016 screenB564600Boundary14048 screenB564600Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14016 screenB564600Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14048_14080 : List CellEndpoint := [
  ⟨3571921,3855889⟩,
  ⟨3571882,3855855⟩,
  ⟨3571844,3855820⟩,
  ⟨3571805,3855785⟩,
  ⟨3571766,3855750⟩,
  ⟨3571727,3855715⟩,
  ⟨3571688,3855681⟩,
  ⟨3571650,3855646⟩,
  ⟨3571611,3855611⟩,
  ⟨3571572,3855576⟩,
  ⟨3571533,3855541⟩,
  ⟨3571494,3855507⟩,
  ⟨3571456,3855472⟩,
  ⟨3571417,3855437⟩,
  ⟨3571378,3855402⟩,
  ⟨3571339,3855367⟩,
  ⟨3571301,3855333⟩,
  ⟨3571262,3855298⟩,
  ⟨3571223,3855263⟩,
  ⟨3571184,3855228⟩,
  ⟨3571146,3855193⟩,
  ⟨3571107,3855159⟩,
  ⟨3571068,3855124⟩,
  ⟨3571029,3855089⟩,
  ⟨3570991,3855054⟩,
  ⟨3570952,3855020⟩,
  ⟨3570913,3854985⟩,
  ⟨3570874,3854950⟩,
  ⟨3570836,3854915⟩,
  ⟨3570797,3854881⟩,
  ⟨3570758,3854846⟩,
  ⟨3570719,3854811⟩
]

theorem screenB564600Block14048_14080 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14048 screenB564600Boundary14080 screenB564600Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14048 screenB564600Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14080_14112 : List CellEndpoint := [
  ⟨3570681,3854776⟩,
  ⟨3570642,3854742⟩,
  ⟨3570603,3854707⟩,
  ⟨3570564,3854672⟩,
  ⟨3570526,3854637⟩,
  ⟨3570487,3854603⟩,
  ⟨3570448,3854568⟩,
  ⟨3570410,3854533⟩,
  ⟨3570371,3854498⟩,
  ⟨3570332,3854464⟩,
  ⟨3570293,3854429⟩,
  ⟨3570255,3854394⟩,
  ⟨3570216,3854359⟩,
  ⟨3570177,3854325⟩,
  ⟨3570139,3854290⟩,
  ⟨3570100,3854255⟩,
  ⟨3570061,3854221⟩,
  ⟨3570022,3854186⟩,
  ⟨3569984,3854151⟩,
  ⟨3569945,3854116⟩,
  ⟨3569906,3854082⟩,
  ⟨3569868,3854047⟩,
  ⟨3569829,3854012⟩,
  ⟨3569790,3853978⟩,
  ⟨3569752,3853943⟩,
  ⟨3569713,3853908⟩,
  ⟨3569674,3853873⟩,
  ⟨3569636,3853839⟩,
  ⟨3569597,3853804⟩,
  ⟨3569558,3853769⟩,
  ⟨3569520,3853735⟩,
  ⟨3569481,3853700⟩
]

theorem screenB564600Block14080_14112 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14080 screenB564600Boundary14112 screenB564600Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14080 screenB564600Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14112_14144 : List CellEndpoint := [
  ⟨3569442,3853665⟩,
  ⟨3569404,3853631⟩,
  ⟨3569365,3853596⟩,
  ⟨3569326,3853561⟩,
  ⟨3569288,3853527⟩,
  ⟨3569249,3853492⟩,
  ⟨3569210,3853457⟩,
  ⟨3569172,3853423⟩,
  ⟨3569133,3853388⟩,
  ⟨3569094,3853353⟩,
  ⟨3569056,3853319⟩,
  ⟨3569017,3853284⟩,
  ⟨3568979,3853249⟩,
  ⟨3568940,3853215⟩,
  ⟨3568901,3853180⟩,
  ⟨3568863,3853145⟩,
  ⟨3568824,3853111⟩,
  ⟨3568785,3853076⟩,
  ⟨3568747,3853041⟩,
  ⟨3568708,3853007⟩,
  ⟨3568670,3852972⟩,
  ⟨3568631,3852937⟩,
  ⟨3568592,3852903⟩,
  ⟨3568554,3852868⟩,
  ⟨3568515,3852834⟩,
  ⟨3568477,3852799⟩,
  ⟨3568438,3852764⟩,
  ⟨3568399,3852730⟩,
  ⟨3568361,3852695⟩,
  ⟨3568322,3852660⟩,
  ⟨3568284,3852626⟩,
  ⟨3568245,3852591⟩
]

theorem screenB564600Block14112_14144 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14112 screenB564600Boundary14144 screenB564600Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14112 screenB564600Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14144_14176 : List CellEndpoint := [
  ⟨3568206,3852557⟩,
  ⟨3568168,3852522⟩,
  ⟨3568129,3852487⟩,
  ⟨3568091,3852453⟩,
  ⟨3568052,3852418⟩,
  ⟨3568013,3852384⟩,
  ⟨3567975,3852349⟩,
  ⟨3567936,3852314⟩,
  ⟨3567898,3852280⟩,
  ⟨3567859,3852245⟩,
  ⟨3567821,3852211⟩,
  ⟨3567782,3852176⟩,
  ⟨3567743,3852141⟩,
  ⟨3567705,3852107⟩,
  ⟨3567666,3852072⟩,
  ⟨3567628,3852038⟩,
  ⟨3567589,3852003⟩,
  ⟨3567551,3851968⟩,
  ⟨3567512,3851934⟩,
  ⟨3567474,3851899⟩,
  ⟨3567435,3851865⟩,
  ⟨3567396,3851830⟩,
  ⟨3567358,3851796⟩,
  ⟨3567319,3851761⟩,
  ⟨3567281,3851726⟩,
  ⟨3567242,3851692⟩,
  ⟨3567204,3851657⟩,
  ⟨3567165,3851623⟩,
  ⟨3567127,3851588⟩,
  ⟨3567088,3851554⟩,
  ⟨3567050,3851519⟩,
  ⟨3567011,3851485⟩
]

theorem screenB564600Block14144_14176 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14144 screenB564600Boundary14176 screenB564600Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14144 screenB564600Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14176_14208 : List CellEndpoint := [
  ⟨3566973,3851450⟩,
  ⟨3566934,3851416⟩,
  ⟨3566896,3851381⟩,
  ⟨3566857,3851346⟩,
  ⟨3566818,3851312⟩,
  ⟨3566780,3851277⟩,
  ⟨3566741,3851243⟩,
  ⟨3566703,3851208⟩,
  ⟨3566664,3851174⟩,
  ⟨3566626,3851139⟩,
  ⟨3566587,3851105⟩,
  ⟨3566549,3851070⟩,
  ⟨3566510,3851036⟩,
  ⟨3566472,3851001⟩,
  ⟨3566433,3850967⟩,
  ⟨3566395,3850932⟩,
  ⟨3566356,3850898⟩,
  ⟨3566318,3850863⟩,
  ⟨3566280,3850829⟩,
  ⟨3566241,3850794⟩,
  ⟨3566203,3850760⟩,
  ⟨3566164,3850725⟩,
  ⟨3566126,3850691⟩,
  ⟨3566087,3850656⟩,
  ⟨3566049,3850622⟩,
  ⟨3566010,3850587⟩,
  ⟨3565972,3850553⟩,
  ⟨3565933,3850518⟩,
  ⟨3565895,3850484⟩,
  ⟨3565856,3850449⟩,
  ⟨3565818,3850415⟩,
  ⟨3565779,3850380⟩
]

theorem screenB564600Block14176_14208 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14176 screenB564600Boundary14208 screenB564600Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14176 screenB564600Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14208_14240 : List CellEndpoint := [
  ⟨3565741,3850346⟩,
  ⟨3565702,3850311⟩,
  ⟨3565664,3850277⟩,
  ⟨3565626,3850242⟩,
  ⟨3565587,3850208⟩,
  ⟨3565549,3850173⟩,
  ⟨3565510,3850139⟩,
  ⟨3565472,3850105⟩,
  ⟨3565433,3850070⟩,
  ⟨3565395,3850036⟩,
  ⟨3565356,3850001⟩,
  ⟨3565318,3849967⟩,
  ⟨3565280,3849932⟩,
  ⟨3565241,3849898⟩,
  ⟨3565203,3849863⟩,
  ⟨3565164,3849829⟩,
  ⟨3565126,3849794⟩,
  ⟨3565087,3849760⟩,
  ⟨3565049,3849726⟩,
  ⟨3565011,3849691⟩,
  ⟨3564972,3849657⟩,
  ⟨3564934,3849622⟩,
  ⟨3564895,3849588⟩,
  ⟨3564857,3849553⟩,
  ⟨3564818,3849519⟩,
  ⟨3564780,3849485⟩,
  ⟨3564742,3849450⟩,
  ⟨3564703,3849416⟩,
  ⟨3564665,3849381⟩,
  ⟨3564626,3849347⟩,
  ⟨3564588,3849313⟩,
  ⟨3564550,3849278⟩
]

theorem screenB564600Block14208_14240 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14208 screenB564600Boundary14240 screenB564600Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14208 screenB564600Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14240_14272 : List CellEndpoint := [
  ⟨3564511,3849244⟩,
  ⟨3564473,3849209⟩,
  ⟨3564434,3849175⟩,
  ⟨3564396,3849140⟩,
  ⟨3564358,3849106⟩,
  ⟨3564319,3849072⟩,
  ⟨3564281,3849037⟩,
  ⟨3564243,3849003⟩,
  ⟨3564204,3848969⟩,
  ⟨3564166,3848934⟩,
  ⟨3564127,3848900⟩,
  ⟨3564089,3848865⟩,
  ⟨3564051,3848831⟩,
  ⟨3564012,3848797⟩,
  ⟨3563974,3848762⟩,
  ⟨3563936,3848728⟩,
  ⟨3563897,3848693⟩,
  ⟨3563859,3848659⟩,
  ⟨3563821,3848625⟩,
  ⟨3563782,3848590⟩,
  ⟨3563744,3848556⟩,
  ⟨3563706,3848522⟩,
  ⟨3563667,3848487⟩,
  ⟨3563629,3848453⟩,
  ⟨3563591,3848419⟩,
  ⟨3563552,3848384⟩,
  ⟨3563514,3848350⟩,
  ⟨3563475,3848315⟩,
  ⟨3563437,3848281⟩,
  ⟨3563399,3848247⟩,
  ⟨3563361,3848212⟩,
  ⟨3563322,3848178⟩
]

theorem screenB564600Block14240_14272 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14240 screenB564600Boundary14272 screenB564600Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14240 screenB564600Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14272_14304 : List CellEndpoint := [
  ⟨3563284,3848144⟩,
  ⟨3563246,3848109⟩,
  ⟨3563207,3848075⟩,
  ⟨3563169,3848041⟩,
  ⟨3563131,3848006⟩,
  ⟨3563092,3847972⟩,
  ⟨3563054,3847938⟩,
  ⟨3563016,3847903⟩,
  ⟨3562977,3847869⟩,
  ⟨3562939,3847835⟩,
  ⟨3562901,3847801⟩,
  ⟨3562862,3847766⟩,
  ⟨3562824,3847732⟩,
  ⟨3562786,3847698⟩,
  ⟨3562748,3847663⟩,
  ⟨3562709,3847629⟩,
  ⟨3562671,3847595⟩,
  ⟨3562633,3847560⟩,
  ⟨3562594,3847526⟩,
  ⟨3562556,3847492⟩,
  ⟨3562518,3847457⟩,
  ⟨3562480,3847423⟩,
  ⟨3562441,3847389⟩,
  ⟨3562403,3847355⟩,
  ⟨3562365,3847320⟩,
  ⟨3562327,3847286⟩,
  ⟨3562288,3847252⟩,
  ⟨3562250,3847217⟩,
  ⟨3562212,3847183⟩,
  ⟨3562174,3847149⟩,
  ⟨3562135,3847115⟩,
  ⟨3562097,3847080⟩
]

theorem screenB564600Block14272_14304 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14272 screenB564600Boundary14304 screenB564600Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14272 screenB564600Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows14304_14336 : List CellEndpoint := [
  ⟨3562059,3847046⟩,
  ⟨3562020,3847012⟩,
  ⟨3561982,3846978⟩,
  ⟨3561944,3846943⟩,
  ⟨3561906,3846909⟩,
  ⟨3561867,3846875⟩,
  ⟨3561829,3846840⟩,
  ⟨3561791,3846806⟩,
  ⟨3561753,3846772⟩,
  ⟨3561715,3846738⟩,
  ⟨3561676,3846703⟩,
  ⟨3561638,3846669⟩,
  ⟨3561600,3846635⟩,
  ⟨3561562,3846601⟩,
  ⟨3561523,3846566⟩,
  ⟨3561485,3846532⟩,
  ⟨3561447,3846498⟩,
  ⟨3561409,3846464⟩,
  ⟨3561371,3846430⟩,
  ⟨3561332,3846395⟩,
  ⟨3561294,3846361⟩,
  ⟨3561256,3846327⟩,
  ⟨3561218,3846293⟩,
  ⟨3561179,3846258⟩,
  ⟨3561141,3846224⟩,
  ⟨3561103,3846190⟩,
  ⟨3561065,3846156⟩,
  ⟨3561027,3846122⟩,
  ⟨3560988,3846087⟩,
  ⟨3560950,3846053⟩,
  ⟨3560912,3846019⟩,
  ⟨3560874,3845985⟩
]

theorem screenB564600Block14304_14336 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14304 screenB564600Boundary14336 screenB564600Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 14304 screenB564600Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows13312_13376 : List CellEndpoint := screenB564600Rows13312_13344++screenB564600Rows13344_13376
theorem screenB564600Block13312_13376 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13312 screenB564600Boundary13376 screenB564600Rows13312_13376 :=
  screenB564600Block13312_13344.append screenB564600Block13344_13376

def screenB564600Rows13376_13440 : List CellEndpoint := screenB564600Rows13376_13408++screenB564600Rows13408_13440
theorem screenB564600Block13376_13440 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13376 screenB564600Boundary13440 screenB564600Rows13376_13440 :=
  screenB564600Block13376_13408.append screenB564600Block13408_13440

def screenB564600Rows13312_13440 : List CellEndpoint := screenB564600Rows13312_13376++screenB564600Rows13376_13440
theorem screenB564600Block13312_13440 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13312 screenB564600Boundary13440 screenB564600Rows13312_13440 :=
  screenB564600Block13312_13376.append screenB564600Block13376_13440

def screenB564600Rows13440_13504 : List CellEndpoint := screenB564600Rows13440_13472++screenB564600Rows13472_13504
theorem screenB564600Block13440_13504 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13440 screenB564600Boundary13504 screenB564600Rows13440_13504 :=
  screenB564600Block13440_13472.append screenB564600Block13472_13504

def screenB564600Rows13504_13568 : List CellEndpoint := screenB564600Rows13504_13536++screenB564600Rows13536_13568
theorem screenB564600Block13504_13568 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13504 screenB564600Boundary13568 screenB564600Rows13504_13568 :=
  screenB564600Block13504_13536.append screenB564600Block13536_13568

def screenB564600Rows13440_13568 : List CellEndpoint := screenB564600Rows13440_13504++screenB564600Rows13504_13568
theorem screenB564600Block13440_13568 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13440 screenB564600Boundary13568 screenB564600Rows13440_13568 :=
  screenB564600Block13440_13504.append screenB564600Block13504_13568

def screenB564600Rows13312_13568 : List CellEndpoint := screenB564600Rows13312_13440++screenB564600Rows13440_13568
theorem screenB564600Block13312_13568 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13312 screenB564600Boundary13568 screenB564600Rows13312_13568 :=
  screenB564600Block13312_13440.append screenB564600Block13440_13568

def screenB564600Rows13568_13632 : List CellEndpoint := screenB564600Rows13568_13600++screenB564600Rows13600_13632
theorem screenB564600Block13568_13632 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13568 screenB564600Boundary13632 screenB564600Rows13568_13632 :=
  screenB564600Block13568_13600.append screenB564600Block13600_13632

def screenB564600Rows13632_13696 : List CellEndpoint := screenB564600Rows13632_13664++screenB564600Rows13664_13696
theorem screenB564600Block13632_13696 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13632 screenB564600Boundary13696 screenB564600Rows13632_13696 :=
  screenB564600Block13632_13664.append screenB564600Block13664_13696

def screenB564600Rows13568_13696 : List CellEndpoint := screenB564600Rows13568_13632++screenB564600Rows13632_13696
theorem screenB564600Block13568_13696 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13568 screenB564600Boundary13696 screenB564600Rows13568_13696 :=
  screenB564600Block13568_13632.append screenB564600Block13632_13696

def screenB564600Rows13696_13760 : List CellEndpoint := screenB564600Rows13696_13728++screenB564600Rows13728_13760
theorem screenB564600Block13696_13760 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13696 screenB564600Boundary13760 screenB564600Rows13696_13760 :=
  screenB564600Block13696_13728.append screenB564600Block13728_13760

def screenB564600Rows13760_13824 : List CellEndpoint := screenB564600Rows13760_13792++screenB564600Rows13792_13824
theorem screenB564600Block13760_13824 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13760 screenB564600Boundary13824 screenB564600Rows13760_13824 :=
  screenB564600Block13760_13792.append screenB564600Block13792_13824

def screenB564600Rows13696_13824 : List CellEndpoint := screenB564600Rows13696_13760++screenB564600Rows13760_13824
theorem screenB564600Block13696_13824 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13696 screenB564600Boundary13824 screenB564600Rows13696_13824 :=
  screenB564600Block13696_13760.append screenB564600Block13760_13824

def screenB564600Rows13568_13824 : List CellEndpoint := screenB564600Rows13568_13696++screenB564600Rows13696_13824
theorem screenB564600Block13568_13824 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13568 screenB564600Boundary13824 screenB564600Rows13568_13824 :=
  screenB564600Block13568_13696.append screenB564600Block13696_13824

def screenB564600Rows13312_13824 : List CellEndpoint := screenB564600Rows13312_13568++screenB564600Rows13568_13824
theorem screenB564600Block13312_13824 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13312 screenB564600Boundary13824 screenB564600Rows13312_13824 :=
  screenB564600Block13312_13568.append screenB564600Block13568_13824

def screenB564600Rows13824_13888 : List CellEndpoint := screenB564600Rows13824_13856++screenB564600Rows13856_13888
theorem screenB564600Block13824_13888 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13824 screenB564600Boundary13888 screenB564600Rows13824_13888 :=
  screenB564600Block13824_13856.append screenB564600Block13856_13888

def screenB564600Rows13888_13952 : List CellEndpoint := screenB564600Rows13888_13920++screenB564600Rows13920_13952
theorem screenB564600Block13888_13952 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13888 screenB564600Boundary13952 screenB564600Rows13888_13952 :=
  screenB564600Block13888_13920.append screenB564600Block13920_13952

def screenB564600Rows13824_13952 : List CellEndpoint := screenB564600Rows13824_13888++screenB564600Rows13888_13952
theorem screenB564600Block13824_13952 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13824 screenB564600Boundary13952 screenB564600Rows13824_13952 :=
  screenB564600Block13824_13888.append screenB564600Block13888_13952

def screenB564600Rows13952_14016 : List CellEndpoint := screenB564600Rows13952_13984++screenB564600Rows13984_14016
theorem screenB564600Block13952_14016 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13952 screenB564600Boundary14016 screenB564600Rows13952_14016 :=
  screenB564600Block13952_13984.append screenB564600Block13984_14016

def screenB564600Rows14016_14080 : List CellEndpoint := screenB564600Rows14016_14048++screenB564600Rows14048_14080
theorem screenB564600Block14016_14080 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14016 screenB564600Boundary14080 screenB564600Rows14016_14080 :=
  screenB564600Block14016_14048.append screenB564600Block14048_14080

def screenB564600Rows13952_14080 : List CellEndpoint := screenB564600Rows13952_14016++screenB564600Rows14016_14080
theorem screenB564600Block13952_14080 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13952 screenB564600Boundary14080 screenB564600Rows13952_14080 :=
  screenB564600Block13952_14016.append screenB564600Block14016_14080

def screenB564600Rows13824_14080 : List CellEndpoint := screenB564600Rows13824_13952++screenB564600Rows13952_14080
theorem screenB564600Block13824_14080 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13824 screenB564600Boundary14080 screenB564600Rows13824_14080 :=
  screenB564600Block13824_13952.append screenB564600Block13952_14080

def screenB564600Rows14080_14144 : List CellEndpoint := screenB564600Rows14080_14112++screenB564600Rows14112_14144
theorem screenB564600Block14080_14144 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14080 screenB564600Boundary14144 screenB564600Rows14080_14144 :=
  screenB564600Block14080_14112.append screenB564600Block14112_14144

def screenB564600Rows14144_14208 : List CellEndpoint := screenB564600Rows14144_14176++screenB564600Rows14176_14208
theorem screenB564600Block14144_14208 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14144 screenB564600Boundary14208 screenB564600Rows14144_14208 :=
  screenB564600Block14144_14176.append screenB564600Block14176_14208

def screenB564600Rows14080_14208 : List CellEndpoint := screenB564600Rows14080_14144++screenB564600Rows14144_14208
theorem screenB564600Block14080_14208 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14080 screenB564600Boundary14208 screenB564600Rows14080_14208 :=
  screenB564600Block14080_14144.append screenB564600Block14144_14208

def screenB564600Rows14208_14272 : List CellEndpoint := screenB564600Rows14208_14240++screenB564600Rows14240_14272
theorem screenB564600Block14208_14272 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14208 screenB564600Boundary14272 screenB564600Rows14208_14272 :=
  screenB564600Block14208_14240.append screenB564600Block14240_14272

def screenB564600Rows14272_14336 : List CellEndpoint := screenB564600Rows14272_14304++screenB564600Rows14304_14336
theorem screenB564600Block14272_14336 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14272 screenB564600Boundary14336 screenB564600Rows14272_14336 :=
  screenB564600Block14272_14304.append screenB564600Block14304_14336

def screenB564600Rows14208_14336 : List CellEndpoint := screenB564600Rows14208_14272++screenB564600Rows14272_14336
theorem screenB564600Block14208_14336 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14208 screenB564600Boundary14336 screenB564600Rows14208_14336 :=
  screenB564600Block14208_14272.append screenB564600Block14272_14336

def screenB564600Rows14080_14336 : List CellEndpoint := screenB564600Rows14080_14208++screenB564600Rows14208_14336
theorem screenB564600Block14080_14336 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14080 screenB564600Boundary14336 screenB564600Rows14080_14336 :=
  screenB564600Block14080_14208.append screenB564600Block14208_14336

def screenB564600Rows13824_14336 : List CellEndpoint := screenB564600Rows13824_14080++screenB564600Rows14080_14336
theorem screenB564600Block13824_14336 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13824 screenB564600Boundary14336 screenB564600Rows13824_14336 :=
  screenB564600Block13824_14080.append screenB564600Block14080_14336

def screenB564600Rows13312_14336 : List CellEndpoint := screenB564600Rows13312_13824++screenB564600Rows13824_14336
theorem screenB564600Block13312_14336 : GridCertificateBlock screenB564600Parameters screenB564600Boundary13312 screenB564600Boundary14336 screenB564600Rows13312_14336 :=
  screenB564600Block13312_13824.append screenB564600Block13824_14336

end V8.RealModel.ScreenGrid
