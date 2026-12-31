import V8Math.ScreenB570600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB570600Rows11264_11296 : List CellEndpoint := [
  ⟨3692321,3965179⟩,
  ⟨3692275,3965136⟩,
  ⟨3692229,3965094⟩,
  ⟨3692183,3965052⟩,
  ⟨3692137,3965009⟩,
  ⟨3692090,3964967⟩,
  ⟨3692044,3964925⟩,
  ⟨3691998,3964882⟩,
  ⟨3691952,3964840⟩,
  ⟨3691906,3964798⟩,
  ⟨3691860,3964755⟩,
  ⟨3691814,3964713⟩,
  ⟨3691768,3964671⟩,
  ⟨3691722,3964628⟩,
  ⟨3691675,3964586⟩,
  ⟨3691629,3964544⟩,
  ⟨3691583,3964502⟩,
  ⟨3691537,3964459⟩,
  ⟨3691491,3964417⟩,
  ⟨3691445,3964375⟩,
  ⟨3691399,3964332⟩,
  ⟨3691353,3964290⟩,
  ⟨3691307,3964248⟩,
  ⟨3691261,3964205⟩,
  ⟨3691214,3964163⟩,
  ⟨3691168,3964121⟩,
  ⟨3691122,3964079⟩,
  ⟨3691076,3964036⟩,
  ⟨3691030,3963994⟩,
  ⟨3690984,3963952⟩,
  ⟨3690938,3963910⟩,
  ⟨3690892,3963867⟩
]

theorem screenB570600Block11264_11296 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11264 screenB570600Boundary11296 screenB570600Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11264 screenB570600Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11296_11328 : List CellEndpoint := [
  ⟨3690846,3963825⟩,
  ⟨3690800,3963783⟩,
  ⟨3690754,3963741⟩,
  ⟨3690708,3963698⟩,
  ⟨3690662,3963656⟩,
  ⟨3690616,3963614⟩,
  ⟨3690570,3963572⟩,
  ⟨3690524,3963530⟩,
  ⟨3690478,3963487⟩,
  ⟨3690432,3963445⟩,
  ⟨3690386,3963403⟩,
  ⟨3690340,3963361⟩,
  ⟨3690294,3963318⟩,
  ⟨3690248,3963276⟩,
  ⟨3690202,3963234⟩,
  ⟨3690155,3963192⟩,
  ⟨3690109,3963150⟩,
  ⟨3690063,3963107⟩,
  ⟨3690017,3963065⟩,
  ⟨3689971,3963023⟩,
  ⟨3689926,3962981⟩,
  ⟨3689880,3962939⟩,
  ⟨3689834,3962897⟩,
  ⟨3689788,3962854⟩,
  ⟨3689742,3962812⟩,
  ⟨3689696,3962770⟩,
  ⟨3689650,3962728⟩,
  ⟨3689604,3962686⟩,
  ⟨3689558,3962644⟩,
  ⟨3689512,3962601⟩,
  ⟨3689466,3962559⟩,
  ⟨3689420,3962517⟩
]

theorem screenB570600Block11296_11328 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11296 screenB570600Boundary11328 screenB570600Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11296 screenB570600Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11328_11360 : List CellEndpoint := [
  ⟨3689374,3962475⟩,
  ⟨3689328,3962433⟩,
  ⟨3689282,3962391⟩,
  ⟨3689236,3962349⟩,
  ⟨3689190,3962307⟩,
  ⟨3689144,3962264⟩,
  ⟨3689098,3962222⟩,
  ⟨3689052,3962180⟩,
  ⟨3689006,3962138⟩,
  ⟨3688960,3962096⟩,
  ⟨3688915,3962054⟩,
  ⟨3688869,3962012⟩,
  ⟨3688823,3961970⟩,
  ⟨3688777,3961928⟩,
  ⟨3688731,3961885⟩,
  ⟨3688685,3961843⟩,
  ⟨3688639,3961801⟩,
  ⟨3688593,3961759⟩,
  ⟨3688547,3961717⟩,
  ⟨3688502,3961675⟩,
  ⟨3688456,3961633⟩,
  ⟨3688410,3961591⟩,
  ⟨3688364,3961549⟩,
  ⟨3688318,3961507⟩,
  ⟨3688272,3961465⟩,
  ⟨3688226,3961423⟩,
  ⟨3688180,3961381⟩,
  ⟨3688135,3961338⟩,
  ⟨3688089,3961296⟩,
  ⟨3688043,3961254⟩,
  ⟨3687997,3961212⟩,
  ⟨3687951,3961170⟩
]

theorem screenB570600Block11328_11360 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11328 screenB570600Boundary11360 screenB570600Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11328 screenB570600Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11360_11392 : List CellEndpoint := [
  ⟨3687905,3961128⟩,
  ⟨3687859,3961086⟩,
  ⟨3687814,3961044⟩,
  ⟨3687768,3961002⟩,
  ⟨3687722,3960960⟩,
  ⟨3687676,3960918⟩,
  ⟨3687630,3960876⟩,
  ⟨3687585,3960834⟩,
  ⟨3687539,3960792⟩,
  ⟨3687493,3960750⟩,
  ⟨3687447,3960708⟩,
  ⟨3687401,3960666⟩,
  ⟨3687356,3960624⟩,
  ⟨3687310,3960582⟩,
  ⟨3687264,3960540⟩,
  ⟨3687218,3960498⟩,
  ⟨3687172,3960456⟩,
  ⟨3687127,3960414⟩,
  ⟨3687081,3960372⟩,
  ⟨3687035,3960330⟩,
  ⟨3686989,3960288⟩,
  ⟨3686943,3960246⟩,
  ⟨3686898,3960204⟩,
  ⟨3686852,3960162⟩,
  ⟨3686806,3960120⟩,
  ⟨3686760,3960079⟩,
  ⟨3686715,3960037⟩,
  ⟨3686669,3959995⟩,
  ⟨3686623,3959953⟩,
  ⟨3686577,3959911⟩,
  ⟨3686532,3959869⟩,
  ⟨3686486,3959827⟩
]

theorem screenB570600Block11360_11392 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11360 screenB570600Boundary11392 screenB570600Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11360 screenB570600Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11392_11424 : List CellEndpoint := [
  ⟨3686440,3959785⟩,
  ⟨3686394,3959743⟩,
  ⟨3686349,3959701⟩,
  ⟨3686303,3959659⟩,
  ⟨3686257,3959617⟩,
  ⟨3686211,3959575⟩,
  ⟨3686166,3959533⟩,
  ⟨3686120,3959492⟩,
  ⟨3686074,3959450⟩,
  ⟨3686029,3959408⟩,
  ⟨3685983,3959366⟩,
  ⟨3685937,3959324⟩,
  ⟨3685891,3959282⟩,
  ⟨3685846,3959240⟩,
  ⟨3685800,3959198⟩,
  ⟨3685754,3959156⟩,
  ⟨3685709,3959115⟩,
  ⟨3685663,3959073⟩,
  ⟨3685617,3959031⟩,
  ⟨3685572,3958989⟩,
  ⟨3685526,3958947⟩,
  ⟨3685480,3958905⟩,
  ⟨3685435,3958863⟩,
  ⟨3685389,3958821⟩,
  ⟨3685343,3958780⟩,
  ⟨3685298,3958738⟩,
  ⟨3685252,3958696⟩,
  ⟨3685206,3958654⟩,
  ⟨3685161,3958612⟩,
  ⟨3685115,3958570⟩,
  ⟨3685069,3958529⟩,
  ⟨3685024,3958487⟩
]

theorem screenB570600Block11392_11424 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11392 screenB570600Boundary11424 screenB570600Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11392 screenB570600Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11424_11456 : List CellEndpoint := [
  ⟨3684978,3958445⟩,
  ⟨3684932,3958403⟩,
  ⟨3684887,3958361⟩,
  ⟨3684841,3958319⟩,
  ⟨3684796,3958278⟩,
  ⟨3684750,3958236⟩,
  ⟨3684704,3958194⟩,
  ⟨3684659,3958152⟩,
  ⟨3684613,3958110⟩,
  ⟨3684567,3958069⟩,
  ⟨3684522,3958027⟩,
  ⟨3684476,3957985⟩,
  ⟨3684431,3957943⟩,
  ⟨3684385,3957902⟩,
  ⟨3684339,3957860⟩,
  ⟨3684294,3957818⟩,
  ⟨3684248,3957776⟩,
  ⟨3684203,3957734⟩,
  ⟨3684157,3957693⟩,
  ⟨3684112,3957651⟩,
  ⟨3684066,3957609⟩,
  ⟨3684020,3957567⟩,
  ⟨3683975,3957526⟩,
  ⟨3683929,3957484⟩,
  ⟨3683884,3957442⟩,
  ⟨3683838,3957400⟩,
  ⟨3683793,3957359⟩,
  ⟨3683747,3957317⟩,
  ⟨3683701,3957275⟩,
  ⟨3683656,3957233⟩,
  ⟨3683610,3957192⟩,
  ⟨3683565,3957150⟩
]

theorem screenB570600Block11424_11456 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11424 screenB570600Boundary11456 screenB570600Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11424 screenB570600Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11456_11488 : List CellEndpoint := [
  ⟨3683519,3957108⟩,
  ⟨3683474,3957067⟩,
  ⟨3683428,3957025⟩,
  ⟨3683383,3956983⟩,
  ⟨3683337,3956941⟩,
  ⟨3683292,3956900⟩,
  ⟨3683246,3956858⟩,
  ⟨3683201,3956816⟩,
  ⟨3683155,3956775⟩,
  ⟨3683110,3956733⟩,
  ⟨3683064,3956691⟩,
  ⟨3683019,3956650⟩,
  ⟨3682973,3956608⟩,
  ⟨3682928,3956566⟩,
  ⟨3682882,3956525⟩,
  ⟨3682837,3956483⟩,
  ⟨3682791,3956441⟩,
  ⟨3682746,3956400⟩,
  ⟨3682700,3956358⟩,
  ⟨3682655,3956316⟩,
  ⟨3682609,3956275⟩,
  ⟨3682564,3956233⟩,
  ⟨3682518,3956191⟩,
  ⟨3682473,3956150⟩,
  ⟨3682427,3956108⟩,
  ⟨3682382,3956066⟩,
  ⟨3682337,3956025⟩,
  ⟨3682291,3955983⟩,
  ⟨3682246,3955941⟩,
  ⟨3682200,3955900⟩,
  ⟨3682155,3955858⟩,
  ⟨3682109,3955817⟩
]

theorem screenB570600Block11456_11488 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11456 screenB570600Boundary11488 screenB570600Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11456 screenB570600Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11488_11520 : List CellEndpoint := [
  ⟨3682064,3955775⟩,
  ⟨3682019,3955733⟩,
  ⟨3681973,3955692⟩,
  ⟨3681928,3955650⟩,
  ⟨3681882,3955609⟩,
  ⟨3681837,3955567⟩,
  ⟨3681791,3955525⟩,
  ⟨3681746,3955484⟩,
  ⟨3681701,3955442⟩,
  ⟨3681655,3955401⟩,
  ⟨3681610,3955359⟩,
  ⟨3681564,3955317⟩,
  ⟨3681519,3955276⟩,
  ⟨3681474,3955234⟩,
  ⟨3681428,3955193⟩,
  ⟨3681383,3955151⟩,
  ⟨3681337,3955110⟩,
  ⟨3681292,3955068⟩,
  ⟨3681247,3955026⟩,
  ⟨3681201,3954985⟩,
  ⟨3681156,3954943⟩,
  ⟨3681111,3954902⟩,
  ⟨3681065,3954860⟩,
  ⟨3681020,3954819⟩,
  ⟨3680974,3954777⟩,
  ⟨3680929,3954736⟩,
  ⟨3680884,3954694⟩,
  ⟨3680838,3954653⟩,
  ⟨3680793,3954611⟩,
  ⟨3680748,3954569⟩,
  ⟨3680702,3954528⟩,
  ⟨3680657,3954486⟩
]

theorem screenB570600Block11488_11520 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11488 screenB570600Boundary11520 screenB570600Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11488 screenB570600Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11520_11552 : List CellEndpoint := [
  ⟨3680612,3954445⟩,
  ⟨3680566,3954403⟩,
  ⟨3680521,3954362⟩,
  ⟨3680476,3954320⟩,
  ⟨3680430,3954279⟩,
  ⟨3680385,3954237⟩,
  ⟨3680340,3954196⟩,
  ⟨3680294,3954154⟩,
  ⟨3680249,3954113⟩,
  ⟨3680204,3954071⟩,
  ⟨3680158,3954030⟩,
  ⟨3680113,3953988⟩,
  ⟨3680068,3953947⟩,
  ⟨3680023,3953906⟩,
  ⟨3679977,3953864⟩,
  ⟨3679932,3953823⟩,
  ⟨3679887,3953781⟩,
  ⟨3679841,3953740⟩,
  ⟨3679796,3953698⟩,
  ⟨3679751,3953657⟩,
  ⟨3679706,3953615⟩,
  ⟨3679660,3953574⟩,
  ⟨3679615,3953532⟩,
  ⟨3679570,3953491⟩,
  ⟨3679525,3953450⟩,
  ⟨3679479,3953408⟩,
  ⟨3679434,3953367⟩,
  ⟨3679389,3953325⟩,
  ⟨3679344,3953284⟩,
  ⟨3679298,3953242⟩,
  ⟨3679253,3953201⟩,
  ⟨3679208,3953160⟩
]

theorem screenB570600Block11520_11552 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11520 screenB570600Boundary11552 screenB570600Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11520 screenB570600Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11552_11584 : List CellEndpoint := [
  ⟨3679163,3953118⟩,
  ⟨3679117,3953077⟩,
  ⟨3679072,3953035⟩,
  ⟨3679027,3952994⟩,
  ⟨3678982,3952953⟩,
  ⟨3678936,3952911⟩,
  ⟨3678891,3952870⟩,
  ⟨3678846,3952828⟩,
  ⟨3678801,3952787⟩,
  ⟨3678756,3952746⟩,
  ⟨3678710,3952704⟩,
  ⟨3678665,3952663⟩,
  ⟨3678620,3952621⟩,
  ⟨3678575,3952580⟩,
  ⟨3678530,3952539⟩,
  ⟨3678485,3952497⟩,
  ⟨3678439,3952456⟩,
  ⟨3678394,3952415⟩,
  ⟨3678349,3952373⟩,
  ⟨3678304,3952332⟩,
  ⟨3678259,3952291⟩,
  ⟨3678213,3952249⟩,
  ⟨3678168,3952208⟩,
  ⟨3678123,3952167⟩,
  ⟨3678078,3952125⟩,
  ⟨3678033,3952084⟩,
  ⟨3677988,3952043⟩,
  ⟨3677943,3952001⟩,
  ⟨3677897,3951960⟩,
  ⟨3677852,3951919⟩,
  ⟨3677807,3951877⟩,
  ⟨3677762,3951836⟩
]

theorem screenB570600Block11552_11584 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11552 screenB570600Boundary11584 screenB570600Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11552 screenB570600Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11584_11616 : List CellEndpoint := [
  ⟨3677717,3951795⟩,
  ⟨3677672,3951753⟩,
  ⟨3677627,3951712⟩,
  ⟨3677581,3951671⟩,
  ⟨3677536,3951629⟩,
  ⟨3677491,3951588⟩,
  ⟨3677446,3951547⟩,
  ⟨3677401,3951506⟩,
  ⟨3677356,3951464⟩,
  ⟨3677311,3951423⟩,
  ⟨3677266,3951382⟩,
  ⟨3677221,3951341⟩,
  ⟨3677176,3951299⟩,
  ⟨3677130,3951258⟩,
  ⟨3677085,3951217⟩,
  ⟨3677040,3951175⟩,
  ⟨3676995,3951134⟩,
  ⟨3676950,3951093⟩,
  ⟨3676905,3951052⟩,
  ⟨3676860,3951010⟩,
  ⟨3676815,3950969⟩,
  ⟨3676770,3950928⟩,
  ⟨3676725,3950887⟩,
  ⟨3676680,3950845⟩,
  ⟨3676635,3950804⟩,
  ⟨3676590,3950763⟩,
  ⟨3676545,3950722⟩,
  ⟨3676500,3950681⟩,
  ⟨3676455,3950639⟩,
  ⟨3676409,3950598⟩,
  ⟨3676364,3950557⟩,
  ⟨3676319,3950516⟩
]

theorem screenB570600Block11584_11616 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11584 screenB570600Boundary11616 screenB570600Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11584 screenB570600Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11616_11648 : List CellEndpoint := [
  ⟨3676274,3950474⟩,
  ⟨3676229,3950433⟩,
  ⟨3676184,3950392⟩,
  ⟨3676139,3950351⟩,
  ⟨3676094,3950310⟩,
  ⟨3676049,3950268⟩,
  ⟨3676004,3950227⟩,
  ⟨3675959,3950186⟩,
  ⟨3675914,3950145⟩,
  ⟨3675869,3950104⟩,
  ⟨3675824,3950063⟩,
  ⟨3675779,3950021⟩,
  ⟨3675734,3949980⟩,
  ⟨3675689,3949939⟩,
  ⟨3675644,3949898⟩,
  ⟨3675599,3949857⟩,
  ⟨3675554,3949816⟩,
  ⟨3675509,3949774⟩,
  ⟨3675464,3949733⟩,
  ⟨3675419,3949692⟩,
  ⟨3675374,3949651⟩,
  ⟨3675329,3949610⟩,
  ⟨3675284,3949569⟩,
  ⟨3675239,3949528⟩,
  ⟨3675194,3949486⟩,
  ⟨3675149,3949445⟩,
  ⟨3675105,3949404⟩,
  ⟨3675060,3949363⟩,
  ⟨3675015,3949322⟩,
  ⟨3674970,3949281⟩,
  ⟨3674925,3949240⟩,
  ⟨3674880,3949199⟩
]

theorem screenB570600Block11616_11648 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11616 screenB570600Boundary11648 screenB570600Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11616 screenB570600Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11648_11680 : List CellEndpoint := [
  ⟨3674835,3949157⟩,
  ⟨3674790,3949116⟩,
  ⟨3674745,3949075⟩,
  ⟨3674700,3949034⟩,
  ⟨3674655,3948993⟩,
  ⟨3674610,3948952⟩,
  ⟨3674565,3948911⟩,
  ⟨3674520,3948870⟩,
  ⟨3674475,3948829⟩,
  ⟨3674431,3948788⟩,
  ⟨3674386,3948747⟩,
  ⟨3674341,3948706⟩,
  ⟨3674296,3948664⟩,
  ⟨3674251,3948623⟩,
  ⟨3674206,3948582⟩,
  ⟨3674161,3948541⟩,
  ⟨3674116,3948500⟩,
  ⟨3674071,3948459⟩,
  ⟨3674026,3948418⟩,
  ⟨3673982,3948377⟩,
  ⟨3673937,3948336⟩,
  ⟨3673892,3948295⟩,
  ⟨3673847,3948254⟩,
  ⟨3673802,3948213⟩,
  ⟨3673757,3948172⟩,
  ⟨3673712,3948131⟩,
  ⟨3673668,3948090⟩,
  ⟨3673623,3948049⟩,
  ⟨3673578,3948008⟩,
  ⟨3673533,3947967⟩,
  ⟨3673488,3947926⟩,
  ⟨3673443,3947885⟩
]

theorem screenB570600Block11648_11680 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11648 screenB570600Boundary11680 screenB570600Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11648 screenB570600Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11680_11712 : List CellEndpoint := [
  ⟨3673399,3947844⟩,
  ⟨3673354,3947803⟩,
  ⟨3673309,3947762⟩,
  ⟨3673264,3947721⟩,
  ⟨3673219,3947680⟩,
  ⟨3673174,3947639⟩,
  ⟨3673130,3947598⟩,
  ⟨3673085,3947557⟩,
  ⟨3673040,3947516⟩,
  ⟨3672995,3947475⟩,
  ⟨3672950,3947434⟩,
  ⟨3672906,3947393⟩,
  ⟨3672861,3947352⟩,
  ⟨3672816,3947311⟩,
  ⟨3672771,3947270⟩,
  ⟨3672726,3947229⟩,
  ⟨3672682,3947188⟩,
  ⟨3672637,3947147⟩,
  ⟨3672592,3947106⟩,
  ⟨3672547,3947065⟩,
  ⟨3672503,3947024⟩,
  ⟨3672458,3946983⟩,
  ⟨3672413,3946942⟩,
  ⟨3672368,3946901⟩,
  ⟨3672323,3946861⟩,
  ⟨3672279,3946820⟩,
  ⟨3672234,3946779⟩,
  ⟨3672189,3946738⟩,
  ⟨3672144,3946697⟩,
  ⟨3672100,3946656⟩,
  ⟨3672055,3946615⟩,
  ⟨3672010,3946574⟩
]

theorem screenB570600Block11680_11712 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11680 screenB570600Boundary11712 screenB570600Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11680 screenB570600Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11712_11744 : List CellEndpoint := [
  ⟨3671966,3946533⟩,
  ⟨3671921,3946492⟩,
  ⟨3671876,3946451⟩,
  ⟨3671831,3946410⟩,
  ⟨3671787,3946370⟩,
  ⟨3671742,3946329⟩,
  ⟨3671697,3946288⟩,
  ⟨3671652,3946247⟩,
  ⟨3671608,3946206⟩,
  ⟨3671563,3946165⟩,
  ⟨3671518,3946124⟩,
  ⟨3671474,3946083⟩,
  ⟨3671429,3946043⟩,
  ⟨3671384,3946002⟩,
  ⟨3671340,3945961⟩,
  ⟨3671295,3945920⟩,
  ⟨3671250,3945879⟩,
  ⟨3671205,3945838⟩,
  ⟨3671161,3945797⟩,
  ⟨3671116,3945757⟩,
  ⟨3671071,3945716⟩,
  ⟨3671027,3945675⟩,
  ⟨3670982,3945634⟩,
  ⟨3670937,3945593⟩,
  ⟨3670893,3945552⟩,
  ⟨3670848,3945512⟩,
  ⟨3670803,3945471⟩,
  ⟨3670759,3945430⟩,
  ⟨3670714,3945389⟩,
  ⟨3670669,3945348⟩,
  ⟨3670625,3945307⟩,
  ⟨3670580,3945267⟩
]

theorem screenB570600Block11712_11744 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11712 screenB570600Boundary11744 screenB570600Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11712 screenB570600Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11744_11776 : List CellEndpoint := [
  ⟨3670536,3945226⟩,
  ⟨3670491,3945185⟩,
  ⟨3670446,3945144⟩,
  ⟨3670402,3945103⟩,
  ⟨3670357,3945063⟩,
  ⟨3670312,3945022⟩,
  ⟨3670268,3944981⟩,
  ⟨3670223,3944940⟩,
  ⟨3670178,3944899⟩,
  ⟨3670134,3944859⟩,
  ⟨3670089,3944818⟩,
  ⟨3670045,3944777⟩,
  ⟨3670000,3944736⟩,
  ⟨3669955,3944696⟩,
  ⟨3669911,3944655⟩,
  ⟨3669866,3944614⟩,
  ⟨3669822,3944573⟩,
  ⟨3669777,3944533⟩,
  ⟨3669732,3944492⟩,
  ⟨3669688,3944451⟩,
  ⟨3669643,3944410⟩,
  ⟨3669599,3944370⟩,
  ⟨3669554,3944329⟩,
  ⟨3669510,3944288⟩,
  ⟨3669465,3944247⟩,
  ⟨3669420,3944207⟩,
  ⟨3669376,3944166⟩,
  ⟨3669331,3944125⟩,
  ⟨3669287,3944084⟩,
  ⟨3669242,3944044⟩,
  ⟨3669198,3944003⟩,
  ⟨3669153,3943962⟩
]

theorem screenB570600Block11744_11776 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11744 screenB570600Boundary11776 screenB570600Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11744 screenB570600Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11776_11808 : List CellEndpoint := [
  ⟨3669108,3943922⟩,
  ⟨3669064,3943881⟩,
  ⟨3669019,3943840⟩,
  ⟨3668975,3943799⟩,
  ⟨3668930,3943759⟩,
  ⟨3668886,3943718⟩,
  ⟨3668841,3943677⟩,
  ⟨3668797,3943637⟩,
  ⟨3668752,3943596⟩,
  ⟨3668708,3943555⟩,
  ⟨3668663,3943515⟩,
  ⟨3668619,3943474⟩,
  ⟨3668574,3943433⟩,
  ⟨3668530,3943393⟩,
  ⟨3668485,3943352⟩,
  ⟨3668441,3943311⟩,
  ⟨3668396,3943271⟩,
  ⟨3668352,3943230⟩,
  ⟨3668307,3943189⟩,
  ⟨3668263,3943149⟩,
  ⟨3668218,3943108⟩,
  ⟨3668174,3943067⟩,
  ⟨3668129,3943027⟩,
  ⟨3668085,3942986⟩,
  ⟨3668040,3942946⟩,
  ⟨3667996,3942905⟩,
  ⟨3667951,3942864⟩,
  ⟨3667907,3942824⟩,
  ⟨3667863,3942783⟩,
  ⟨3667818,3942742⟩,
  ⟨3667774,3942702⟩,
  ⟨3667729,3942661⟩
]

theorem screenB570600Block11776_11808 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11776 screenB570600Boundary11808 screenB570600Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11776 screenB570600Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11808_11840 : List CellEndpoint := [
  ⟨3667685,3942621⟩,
  ⟨3667640,3942580⟩,
  ⟨3667596,3942539⟩,
  ⟨3667551,3942499⟩,
  ⟨3667507,3942458⟩,
  ⟨3667463,3942418⟩,
  ⟨3667418,3942377⟩,
  ⟨3667374,3942336⟩,
  ⟨3667329,3942296⟩,
  ⟨3667285,3942255⟩,
  ⟨3667240,3942215⟩,
  ⟨3667196,3942174⟩,
  ⟨3667152,3942133⟩,
  ⟨3667107,3942093⟩,
  ⟨3667063,3942052⟩,
  ⟨3667018,3942012⟩,
  ⟨3666974,3941971⟩,
  ⟨3666930,3941931⟩,
  ⟨3666885,3941890⟩,
  ⟨3666841,3941850⟩,
  ⟨3666796,3941809⟩,
  ⟨3666752,3941768⟩,
  ⟨3666708,3941728⟩,
  ⟨3666663,3941687⟩,
  ⟨3666619,3941647⟩,
  ⟨3666575,3941606⟩,
  ⟨3666530,3941566⟩,
  ⟨3666486,3941525⟩,
  ⟨3666441,3941485⟩,
  ⟨3666397,3941444⟩,
  ⟨3666353,3941404⟩,
  ⟨3666308,3941363⟩
]

theorem screenB570600Block11808_11840 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11808 screenB570600Boundary11840 screenB570600Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11808 screenB570600Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11840_11872 : List CellEndpoint := [
  ⟨3666264,3941323⟩,
  ⟨3666220,3941282⟩,
  ⟨3666175,3941242⟩,
  ⟨3666131,3941201⟩,
  ⟨3666087,3941161⟩,
  ⟨3666042,3941120⟩,
  ⟨3665998,3941080⟩,
  ⟨3665954,3941039⟩,
  ⟨3665909,3940999⟩,
  ⟨3665865,3940958⟩,
  ⟨3665821,3940918⟩,
  ⟨3665776,3940877⟩,
  ⟨3665732,3940837⟩,
  ⟨3665688,3940796⟩,
  ⟨3665643,3940756⟩,
  ⟨3665599,3940715⟩,
  ⟨3665555,3940675⟩,
  ⟨3665511,3940634⟩,
  ⟨3665466,3940594⟩,
  ⟨3665422,3940553⟩,
  ⟨3665378,3940513⟩,
  ⟨3665333,3940473⟩,
  ⟨3665289,3940432⟩,
  ⟨3665245,3940392⟩,
  ⟨3665200,3940351⟩,
  ⟨3665156,3940311⟩,
  ⟨3665112,3940270⟩,
  ⟨3665068,3940230⟩,
  ⟨3665023,3940190⟩,
  ⟨3664979,3940149⟩,
  ⟨3664935,3940109⟩,
  ⟨3664891,3940068⟩
]

theorem screenB570600Block11840_11872 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11840 screenB570600Boundary11872 screenB570600Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11840 screenB570600Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11872_11904 : List CellEndpoint := [
  ⟨3664846,3940028⟩,
  ⟨3664802,3939987⟩,
  ⟨3664758,3939947⟩,
  ⟨3664714,3939907⟩,
  ⟨3664669,3939866⟩,
  ⟨3664625,3939826⟩,
  ⟨3664581,3939785⟩,
  ⟨3664537,3939745⟩,
  ⟨3664492,3939705⟩,
  ⟨3664448,3939664⟩,
  ⟨3664404,3939624⟩,
  ⟨3664360,3939583⟩,
  ⟨3664315,3939543⟩,
  ⟨3664271,3939503⟩,
  ⟨3664227,3939462⟩,
  ⟨3664183,3939422⟩,
  ⟨3664139,3939382⟩,
  ⟨3664094,3939341⟩,
  ⟨3664050,3939301⟩,
  ⟨3664006,3939261⟩,
  ⟨3663962,3939220⟩,
  ⟨3663918,3939180⟩,
  ⟨3663873,3939139⟩,
  ⟨3663829,3939099⟩,
  ⟨3663785,3939059⟩,
  ⟨3663741,3939018⟩,
  ⟨3663697,3938978⟩,
  ⟨3663652,3938938⟩,
  ⟨3663608,3938897⟩,
  ⟨3663564,3938857⟩,
  ⟨3663520,3938817⟩,
  ⟨3663476,3938776⟩
]

theorem screenB570600Block11872_11904 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11872 screenB570600Boundary11904 screenB570600Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11872 screenB570600Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11904_11936 : List CellEndpoint := [
  ⟨3663432,3938736⟩,
  ⟨3663387,3938696⟩,
  ⟨3663343,3938656⟩,
  ⟨3663299,3938615⟩,
  ⟨3663255,3938575⟩,
  ⟨3663211,3938535⟩,
  ⟨3663167,3938494⟩,
  ⟨3663123,3938454⟩,
  ⟨3663078,3938414⟩,
  ⟨3663034,3938373⟩,
  ⟨3662990,3938333⟩,
  ⟨3662946,3938293⟩,
  ⟨3662902,3938253⟩,
  ⟨3662858,3938212⟩,
  ⟨3662814,3938172⟩,
  ⟨3662769,3938132⟩,
  ⟨3662725,3938091⟩,
  ⟨3662681,3938051⟩,
  ⟨3662637,3938011⟩,
  ⟨3662593,3937971⟩,
  ⟨3662549,3937930⟩,
  ⟨3662505,3937890⟩,
  ⟨3662461,3937850⟩,
  ⟨3662417,3937810⟩,
  ⟨3662373,3937769⟩,
  ⟨3662328,3937729⟩,
  ⟨3662284,3937689⟩,
  ⟨3662240,3937649⟩,
  ⟨3662196,3937608⟩,
  ⟨3662152,3937568⟩,
  ⟨3662108,3937528⟩,
  ⟨3662064,3937488⟩
]

theorem screenB570600Block11904_11936 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11904 screenB570600Boundary11936 screenB570600Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11904 screenB570600Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11936_11968 : List CellEndpoint := [
  ⟨3662020,3937448⟩,
  ⟨3661976,3937407⟩,
  ⟨3661932,3937367⟩,
  ⟨3661888,3937327⟩,
  ⟨3661844,3937287⟩,
  ⟨3661800,3937246⟩,
  ⟨3661756,3937206⟩,
  ⟨3661712,3937166⟩,
  ⟨3661668,3937126⟩,
  ⟨3661624,3937086⟩,
  ⟨3661580,3937045⟩,
  ⟨3661536,3937005⟩,
  ⟨3661491,3936965⟩,
  ⟨3661447,3936925⟩,
  ⟨3661403,3936885⟩,
  ⟨3661359,3936845⟩,
  ⟨3661315,3936804⟩,
  ⟨3661271,3936764⟩,
  ⟨3661227,3936724⟩,
  ⟨3661183,3936684⟩,
  ⟨3661139,3936644⟩,
  ⟨3661095,3936604⟩,
  ⟨3661051,3936563⟩,
  ⟨3661007,3936523⟩,
  ⟨3660963,3936483⟩,
  ⟨3660919,3936443⟩,
  ⟨3660875,3936403⟩,
  ⟨3660831,3936363⟩,
  ⟨3660787,3936323⟩,
  ⟨3660743,3936282⟩,
  ⟨3660700,3936242⟩,
  ⟨3660656,3936202⟩
]

theorem screenB570600Block11936_11968 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11936 screenB570600Boundary11968 screenB570600Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11936 screenB570600Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11968_12000 : List CellEndpoint := [
  ⟨3660612,3936162⟩,
  ⟨3660568,3936122⟩,
  ⟨3660524,3936082⟩,
  ⟨3660480,3936042⟩,
  ⟨3660436,3936002⟩,
  ⟨3660392,3935961⟩,
  ⟨3660348,3935921⟩,
  ⟨3660304,3935881⟩,
  ⟨3660260,3935841⟩,
  ⟨3660216,3935801⟩,
  ⟨3660172,3935761⟩,
  ⟨3660128,3935721⟩,
  ⟨3660084,3935681⟩,
  ⟨3660040,3935641⟩,
  ⟨3659996,3935601⟩,
  ⟨3659952,3935560⟩,
  ⟨3659908,3935520⟩,
  ⟨3659864,3935480⟩,
  ⟨3659821,3935440⟩,
  ⟨3659777,3935400⟩,
  ⟨3659733,3935360⟩,
  ⟨3659689,3935320⟩,
  ⟨3659645,3935280⟩,
  ⟨3659601,3935240⟩,
  ⟨3659557,3935200⟩,
  ⟨3659513,3935160⟩,
  ⟨3659469,3935120⟩,
  ⟨3659425,3935080⟩,
  ⟨3659381,3935040⟩,
  ⟨3659338,3935000⟩,
  ⟨3659294,3934960⟩,
  ⟨3659250,3934920⟩
]

theorem screenB570600Block11968_12000 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11968 screenB570600Boundary12000 screenB570600Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 11968 screenB570600Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12000_12032 : List CellEndpoint := [
  ⟨3659206,3934880⟩,
  ⟨3659162,3934839⟩,
  ⟨3659118,3934799⟩,
  ⟨3659074,3934759⟩,
  ⟨3659030,3934719⟩,
  ⟨3658987,3934679⟩,
  ⟨3658943,3934639⟩,
  ⟨3658899,3934599⟩,
  ⟨3658855,3934559⟩,
  ⟨3658811,3934519⟩,
  ⟨3658767,3934479⟩,
  ⟨3658723,3934439⟩,
  ⟨3658680,3934399⟩,
  ⟨3658636,3934359⟩,
  ⟨3658592,3934319⟩,
  ⟨3658548,3934279⟩,
  ⟨3658504,3934239⟩,
  ⟨3658460,3934199⟩,
  ⟨3658416,3934159⟩,
  ⟨3658373,3934119⟩,
  ⟨3658329,3934080⟩,
  ⟨3658285,3934040⟩,
  ⟨3658241,3934000⟩,
  ⟨3658197,3933960⟩,
  ⟨3658154,3933920⟩,
  ⟨3658110,3933880⟩,
  ⟨3658066,3933840⟩,
  ⟨3658022,3933800⟩,
  ⟨3657978,3933760⟩,
  ⟨3657934,3933720⟩,
  ⟨3657891,3933680⟩,
  ⟨3657847,3933640⟩
]

theorem screenB570600Block12000_12032 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12000 screenB570600Boundary12032 screenB570600Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12000 screenB570600Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12032_12064 : List CellEndpoint := [
  ⟨3657803,3933600⟩,
  ⟨3657759,3933560⟩,
  ⟨3657716,3933520⟩,
  ⟨3657672,3933480⟩,
  ⟨3657628,3933440⟩,
  ⟨3657584,3933400⟩,
  ⟨3657540,3933361⟩,
  ⟨3657497,3933321⟩,
  ⟨3657453,3933281⟩,
  ⟨3657409,3933241⟩,
  ⟨3657365,3933201⟩,
  ⟨3657322,3933161⟩,
  ⟨3657278,3933121⟩,
  ⟨3657234,3933081⟩,
  ⟨3657190,3933041⟩,
  ⟨3657147,3933001⟩,
  ⟨3657103,3932962⟩,
  ⟨3657059,3932922⟩,
  ⟨3657015,3932882⟩,
  ⟨3656972,3932842⟩,
  ⟨3656928,3932802⟩,
  ⟨3656884,3932762⟩,
  ⟨3656841,3932722⟩,
  ⟨3656797,3932682⟩,
  ⟨3656753,3932642⟩,
  ⟨3656709,3932603⟩,
  ⟨3656666,3932563⟩,
  ⟨3656622,3932523⟩,
  ⟨3656578,3932483⟩,
  ⟨3656535,3932443⟩,
  ⟨3656491,3932403⟩,
  ⟨3656447,3932364⟩
]

theorem screenB570600Block12032_12064 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12032 screenB570600Boundary12064 screenB570600Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12032 screenB570600Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12064_12096 : List CellEndpoint := [
  ⟨3656403,3932324⟩,
  ⟨3656360,3932284⟩,
  ⟨3656316,3932244⟩,
  ⟨3656272,3932204⟩,
  ⟨3656229,3932164⟩,
  ⟨3656185,3932125⟩,
  ⟨3656141,3932085⟩,
  ⟨3656098,3932045⟩,
  ⟨3656054,3932005⟩,
  ⟨3656010,3931965⟩,
  ⟨3655967,3931925⟩,
  ⟨3655923,3931886⟩,
  ⟨3655879,3931846⟩,
  ⟨3655836,3931806⟩,
  ⟨3655792,3931766⟩,
  ⟨3655748,3931726⟩,
  ⟨3655705,3931687⟩,
  ⟨3655661,3931647⟩,
  ⟨3655617,3931607⟩,
  ⟨3655574,3931567⟩,
  ⟨3655530,3931527⟩,
  ⟨3655487,3931488⟩,
  ⟨3655443,3931448⟩,
  ⟨3655399,3931408⟩,
  ⟨3655356,3931368⟩,
  ⟨3655312,3931329⟩,
  ⟨3655268,3931289⟩,
  ⟨3655225,3931249⟩,
  ⟨3655181,3931209⟩,
  ⟨3655138,3931170⟩,
  ⟨3655094,3931130⟩,
  ⟨3655050,3931090⟩
]

theorem screenB570600Block12064_12096 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12064 screenB570600Boundary12096 screenB570600Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12064 screenB570600Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12096_12128 : List CellEndpoint := [
  ⟨3655007,3931050⟩,
  ⟨3654963,3931011⟩,
  ⟨3654920,3930971⟩,
  ⟨3654876,3930931⟩,
  ⟨3654832,3930891⟩,
  ⟨3654789,3930852⟩,
  ⟨3654745,3930812⟩,
  ⟨3654702,3930772⟩,
  ⟨3654658,3930732⟩,
  ⟨3654615,3930693⟩,
  ⟨3654571,3930653⟩,
  ⟨3654527,3930613⟩,
  ⟨3654484,3930574⟩,
  ⟨3654440,3930534⟩,
  ⟨3654397,3930494⟩,
  ⟨3654353,3930454⟩,
  ⟨3654310,3930415⟩,
  ⟨3654266,3930375⟩,
  ⟨3654222,3930335⟩,
  ⟨3654179,3930296⟩,
  ⟨3654135,3930256⟩,
  ⟨3654092,3930216⟩,
  ⟨3654048,3930177⟩,
  ⟨3654005,3930137⟩,
  ⟨3653961,3930097⟩,
  ⟨3653918,3930058⟩,
  ⟨3653874,3930018⟩,
  ⟨3653831,3929978⟩,
  ⟨3653787,3929939⟩,
  ⟨3653744,3929899⟩,
  ⟨3653700,3929859⟩,
  ⟨3653657,3929820⟩
]

theorem screenB570600Block12096_12128 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12096 screenB570600Boundary12128 screenB570600Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12096 screenB570600Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12128_12160 : List CellEndpoint := [
  ⟨3653613,3929780⟩,
  ⟨3653570,3929740⟩,
  ⟨3653526,3929701⟩,
  ⟨3653483,3929661⟩,
  ⟨3653439,3929621⟩,
  ⟨3653396,3929582⟩,
  ⟨3653352,3929542⟩,
  ⟨3653309,3929502⟩,
  ⟨3653265,3929463⟩,
  ⟨3653222,3929423⟩,
  ⟨3653178,3929383⟩,
  ⟨3653135,3929344⟩,
  ⟨3653091,3929304⟩,
  ⟨3653048,3929265⟩,
  ⟨3653004,3929225⟩,
  ⟨3652961,3929185⟩,
  ⟨3652917,3929146⟩,
  ⟨3652874,3929106⟩,
  ⟨3652830,3929067⟩,
  ⟨3652787,3929027⟩,
  ⟨3652743,3928987⟩,
  ⟨3652700,3928948⟩,
  ⟨3652657,3928908⟩,
  ⟨3652613,3928869⟩,
  ⟨3652570,3928829⟩,
  ⟨3652526,3928789⟩,
  ⟨3652483,3928750⟩,
  ⟨3652439,3928710⟩,
  ⟨3652396,3928671⟩,
  ⟨3652352,3928631⟩,
  ⟨3652309,3928592⟩,
  ⟨3652266,3928552⟩
]

theorem screenB570600Block12128_12160 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12128 screenB570600Boundary12160 screenB570600Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12128 screenB570600Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12160_12192 : List CellEndpoint := [
  ⟨3652222,3928512⟩,
  ⟨3652179,3928473⟩,
  ⟨3652135,3928433⟩,
  ⟨3652092,3928394⟩,
  ⟨3652049,3928354⟩,
  ⟨3652005,3928315⟩,
  ⟨3651962,3928275⟩,
  ⟨3651918,3928236⟩,
  ⟨3651875,3928196⟩,
  ⟨3651831,3928157⟩,
  ⟨3651788,3928117⟩,
  ⟨3651745,3928077⟩,
  ⟨3651701,3928038⟩,
  ⟨3651658,3927998⟩,
  ⟨3651615,3927959⟩,
  ⟨3651571,3927919⟩,
  ⟨3651528,3927880⟩,
  ⟨3651484,3927840⟩,
  ⟨3651441,3927801⟩,
  ⟨3651398,3927761⟩,
  ⟨3651354,3927722⟩,
  ⟨3651311,3927682⟩,
  ⟨3651268,3927643⟩,
  ⟨3651224,3927603⟩,
  ⟨3651181,3927564⟩,
  ⟨3651138,3927524⟩,
  ⟨3651094,3927485⟩,
  ⟨3651051,3927445⟩,
  ⟨3651007,3927406⟩,
  ⟨3650964,3927366⟩,
  ⟨3650921,3927327⟩,
  ⟨3650877,3927287⟩
]

theorem screenB570600Block12160_12192 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12160 screenB570600Boundary12192 screenB570600Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12160 screenB570600Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12192_12224 : List CellEndpoint := [
  ⟨3650834,3927248⟩,
  ⟨3650791,3927209⟩,
  ⟨3650747,3927169⟩,
  ⟨3650704,3927130⟩,
  ⟨3650661,3927090⟩,
  ⟨3650618,3927051⟩,
  ⟨3650574,3927011⟩,
  ⟨3650531,3926972⟩,
  ⟨3650488,3926932⟩,
  ⟨3650444,3926893⟩,
  ⟨3650401,3926853⟩,
  ⟨3650358,3926814⟩,
  ⟨3650314,3926775⟩,
  ⟨3650271,3926735⟩,
  ⟨3650228,3926696⟩,
  ⟨3650184,3926656⟩,
  ⟨3650141,3926617⟩,
  ⟨3650098,3926577⟩,
  ⟨3650055,3926538⟩,
  ⟨3650011,3926499⟩,
  ⟨3649968,3926459⟩,
  ⟨3649925,3926420⟩,
  ⟨3649882,3926380⟩,
  ⟨3649838,3926341⟩,
  ⟨3649795,3926302⟩,
  ⟨3649752,3926262⟩,
  ⟨3649709,3926223⟩,
  ⟨3649665,3926183⟩,
  ⟨3649622,3926144⟩,
  ⟨3649579,3926105⟩,
  ⟨3649536,3926065⟩,
  ⟨3649492,3926026⟩
]

theorem screenB570600Block12192_12224 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12192 screenB570600Boundary12224 screenB570600Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12192 screenB570600Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12224_12256 : List CellEndpoint := [
  ⟨3649449,3925986⟩,
  ⟨3649406,3925947⟩,
  ⟨3649363,3925908⟩,
  ⟨3649319,3925868⟩,
  ⟨3649276,3925829⟩,
  ⟨3649233,3925790⟩,
  ⟨3649190,3925750⟩,
  ⟨3649146,3925711⟩,
  ⟨3649103,3925672⟩,
  ⟨3649060,3925632⟩,
  ⟨3649017,3925593⟩,
  ⟨3648974,3925553⟩,
  ⟨3648930,3925514⟩,
  ⟨3648887,3925475⟩,
  ⟨3648844,3925435⟩,
  ⟨3648801,3925396⟩,
  ⟨3648758,3925357⟩,
  ⟨3648714,3925317⟩,
  ⟨3648671,3925278⟩,
  ⟨3648628,3925239⟩,
  ⟨3648585,3925200⟩,
  ⟨3648542,3925160⟩,
  ⟨3648499,3925121⟩,
  ⟨3648455,3925082⟩,
  ⟨3648412,3925042⟩,
  ⟨3648369,3925003⟩,
  ⟨3648326,3924964⟩,
  ⟨3648283,3924924⟩,
  ⟨3648240,3924885⟩,
  ⟨3648196,3924846⟩,
  ⟨3648153,3924806⟩,
  ⟨3648110,3924767⟩
]

theorem screenB570600Block12224_12256 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12224 screenB570600Boundary12256 screenB570600Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12224 screenB570600Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12256_12288 : List CellEndpoint := [
  ⟨3648067,3924728⟩,
  ⟨3648024,3924689⟩,
  ⟨3647981,3924649⟩,
  ⟨3647938,3924610⟩,
  ⟨3647894,3924571⟩,
  ⟨3647851,3924531⟩,
  ⟨3647808,3924492⟩,
  ⟨3647765,3924453⟩,
  ⟨3647722,3924414⟩,
  ⟨3647679,3924374⟩,
  ⟨3647636,3924335⟩,
  ⟨3647593,3924296⟩,
  ⟨3647549,3924257⟩,
  ⟨3647506,3924217⟩,
  ⟨3647463,3924178⟩,
  ⟨3647420,3924139⟩,
  ⟨3647377,3924100⟩,
  ⟨3647334,3924060⟩,
  ⟨3647291,3924021⟩,
  ⟨3647248,3923982⟩,
  ⟨3647205,3923943⟩,
  ⟨3647162,3923904⟩,
  ⟨3647118,3923864⟩,
  ⟨3647075,3923825⟩,
  ⟨3647032,3923786⟩,
  ⟨3646989,3923747⟩,
  ⟨3646946,3923707⟩,
  ⟨3646903,3923668⟩,
  ⟨3646860,3923629⟩,
  ⟨3646817,3923590⟩,
  ⟨3646774,3923551⟩,
  ⟨3646731,3923511⟩
]

theorem screenB570600Block12256_12288 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12256 screenB570600Boundary12288 screenB570600Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12256 screenB570600Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows11264_11328 : List CellEndpoint := screenB570600Rows11264_11296++screenB570600Rows11296_11328
theorem screenB570600Block11264_11328 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11264 screenB570600Boundary11328 screenB570600Rows11264_11328 :=
  screenB570600Block11264_11296.append screenB570600Block11296_11328

def screenB570600Rows11328_11392 : List CellEndpoint := screenB570600Rows11328_11360++screenB570600Rows11360_11392
theorem screenB570600Block11328_11392 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11328 screenB570600Boundary11392 screenB570600Rows11328_11392 :=
  screenB570600Block11328_11360.append screenB570600Block11360_11392

def screenB570600Rows11264_11392 : List CellEndpoint := screenB570600Rows11264_11328++screenB570600Rows11328_11392
theorem screenB570600Block11264_11392 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11264 screenB570600Boundary11392 screenB570600Rows11264_11392 :=
  screenB570600Block11264_11328.append screenB570600Block11328_11392

def screenB570600Rows11392_11456 : List CellEndpoint := screenB570600Rows11392_11424++screenB570600Rows11424_11456
theorem screenB570600Block11392_11456 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11392 screenB570600Boundary11456 screenB570600Rows11392_11456 :=
  screenB570600Block11392_11424.append screenB570600Block11424_11456

def screenB570600Rows11456_11520 : List CellEndpoint := screenB570600Rows11456_11488++screenB570600Rows11488_11520
theorem screenB570600Block11456_11520 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11456 screenB570600Boundary11520 screenB570600Rows11456_11520 :=
  screenB570600Block11456_11488.append screenB570600Block11488_11520

def screenB570600Rows11392_11520 : List CellEndpoint := screenB570600Rows11392_11456++screenB570600Rows11456_11520
theorem screenB570600Block11392_11520 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11392 screenB570600Boundary11520 screenB570600Rows11392_11520 :=
  screenB570600Block11392_11456.append screenB570600Block11456_11520

def screenB570600Rows11264_11520 : List CellEndpoint := screenB570600Rows11264_11392++screenB570600Rows11392_11520
theorem screenB570600Block11264_11520 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11264 screenB570600Boundary11520 screenB570600Rows11264_11520 :=
  screenB570600Block11264_11392.append screenB570600Block11392_11520

def screenB570600Rows11520_11584 : List CellEndpoint := screenB570600Rows11520_11552++screenB570600Rows11552_11584
theorem screenB570600Block11520_11584 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11520 screenB570600Boundary11584 screenB570600Rows11520_11584 :=
  screenB570600Block11520_11552.append screenB570600Block11552_11584

def screenB570600Rows11584_11648 : List CellEndpoint := screenB570600Rows11584_11616++screenB570600Rows11616_11648
theorem screenB570600Block11584_11648 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11584 screenB570600Boundary11648 screenB570600Rows11584_11648 :=
  screenB570600Block11584_11616.append screenB570600Block11616_11648

def screenB570600Rows11520_11648 : List CellEndpoint := screenB570600Rows11520_11584++screenB570600Rows11584_11648
theorem screenB570600Block11520_11648 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11520 screenB570600Boundary11648 screenB570600Rows11520_11648 :=
  screenB570600Block11520_11584.append screenB570600Block11584_11648

def screenB570600Rows11648_11712 : List CellEndpoint := screenB570600Rows11648_11680++screenB570600Rows11680_11712
theorem screenB570600Block11648_11712 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11648 screenB570600Boundary11712 screenB570600Rows11648_11712 :=
  screenB570600Block11648_11680.append screenB570600Block11680_11712

def screenB570600Rows11712_11776 : List CellEndpoint := screenB570600Rows11712_11744++screenB570600Rows11744_11776
theorem screenB570600Block11712_11776 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11712 screenB570600Boundary11776 screenB570600Rows11712_11776 :=
  screenB570600Block11712_11744.append screenB570600Block11744_11776

def screenB570600Rows11648_11776 : List CellEndpoint := screenB570600Rows11648_11712++screenB570600Rows11712_11776
theorem screenB570600Block11648_11776 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11648 screenB570600Boundary11776 screenB570600Rows11648_11776 :=
  screenB570600Block11648_11712.append screenB570600Block11712_11776

def screenB570600Rows11520_11776 : List CellEndpoint := screenB570600Rows11520_11648++screenB570600Rows11648_11776
theorem screenB570600Block11520_11776 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11520 screenB570600Boundary11776 screenB570600Rows11520_11776 :=
  screenB570600Block11520_11648.append screenB570600Block11648_11776

def screenB570600Rows11264_11776 : List CellEndpoint := screenB570600Rows11264_11520++screenB570600Rows11520_11776
theorem screenB570600Block11264_11776 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11264 screenB570600Boundary11776 screenB570600Rows11264_11776 :=
  screenB570600Block11264_11520.append screenB570600Block11520_11776

def screenB570600Rows11776_11840 : List CellEndpoint := screenB570600Rows11776_11808++screenB570600Rows11808_11840
theorem screenB570600Block11776_11840 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11776 screenB570600Boundary11840 screenB570600Rows11776_11840 :=
  screenB570600Block11776_11808.append screenB570600Block11808_11840

def screenB570600Rows11840_11904 : List CellEndpoint := screenB570600Rows11840_11872++screenB570600Rows11872_11904
theorem screenB570600Block11840_11904 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11840 screenB570600Boundary11904 screenB570600Rows11840_11904 :=
  screenB570600Block11840_11872.append screenB570600Block11872_11904

def screenB570600Rows11776_11904 : List CellEndpoint := screenB570600Rows11776_11840++screenB570600Rows11840_11904
theorem screenB570600Block11776_11904 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11776 screenB570600Boundary11904 screenB570600Rows11776_11904 :=
  screenB570600Block11776_11840.append screenB570600Block11840_11904

def screenB570600Rows11904_11968 : List CellEndpoint := screenB570600Rows11904_11936++screenB570600Rows11936_11968
theorem screenB570600Block11904_11968 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11904 screenB570600Boundary11968 screenB570600Rows11904_11968 :=
  screenB570600Block11904_11936.append screenB570600Block11936_11968

def screenB570600Rows11968_12032 : List CellEndpoint := screenB570600Rows11968_12000++screenB570600Rows12000_12032
theorem screenB570600Block11968_12032 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11968 screenB570600Boundary12032 screenB570600Rows11968_12032 :=
  screenB570600Block11968_12000.append screenB570600Block12000_12032

def screenB570600Rows11904_12032 : List CellEndpoint := screenB570600Rows11904_11968++screenB570600Rows11968_12032
theorem screenB570600Block11904_12032 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11904 screenB570600Boundary12032 screenB570600Rows11904_12032 :=
  screenB570600Block11904_11968.append screenB570600Block11968_12032

def screenB570600Rows11776_12032 : List CellEndpoint := screenB570600Rows11776_11904++screenB570600Rows11904_12032
theorem screenB570600Block11776_12032 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11776 screenB570600Boundary12032 screenB570600Rows11776_12032 :=
  screenB570600Block11776_11904.append screenB570600Block11904_12032

def screenB570600Rows12032_12096 : List CellEndpoint := screenB570600Rows12032_12064++screenB570600Rows12064_12096
theorem screenB570600Block12032_12096 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12032 screenB570600Boundary12096 screenB570600Rows12032_12096 :=
  screenB570600Block12032_12064.append screenB570600Block12064_12096

def screenB570600Rows12096_12160 : List CellEndpoint := screenB570600Rows12096_12128++screenB570600Rows12128_12160
theorem screenB570600Block12096_12160 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12096 screenB570600Boundary12160 screenB570600Rows12096_12160 :=
  screenB570600Block12096_12128.append screenB570600Block12128_12160

def screenB570600Rows12032_12160 : List CellEndpoint := screenB570600Rows12032_12096++screenB570600Rows12096_12160
theorem screenB570600Block12032_12160 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12032 screenB570600Boundary12160 screenB570600Rows12032_12160 :=
  screenB570600Block12032_12096.append screenB570600Block12096_12160

def screenB570600Rows12160_12224 : List CellEndpoint := screenB570600Rows12160_12192++screenB570600Rows12192_12224
theorem screenB570600Block12160_12224 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12160 screenB570600Boundary12224 screenB570600Rows12160_12224 :=
  screenB570600Block12160_12192.append screenB570600Block12192_12224

def screenB570600Rows12224_12288 : List CellEndpoint := screenB570600Rows12224_12256++screenB570600Rows12256_12288
theorem screenB570600Block12224_12288 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12224 screenB570600Boundary12288 screenB570600Rows12224_12288 :=
  screenB570600Block12224_12256.append screenB570600Block12256_12288

def screenB570600Rows12160_12288 : List CellEndpoint := screenB570600Rows12160_12224++screenB570600Rows12224_12288
theorem screenB570600Block12160_12288 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12160 screenB570600Boundary12288 screenB570600Rows12160_12288 :=
  screenB570600Block12160_12224.append screenB570600Block12224_12288

def screenB570600Rows12032_12288 : List CellEndpoint := screenB570600Rows12032_12160++screenB570600Rows12160_12288
theorem screenB570600Block12032_12288 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12032 screenB570600Boundary12288 screenB570600Rows12032_12288 :=
  screenB570600Block12032_12160.append screenB570600Block12160_12288

def screenB570600Rows11776_12288 : List CellEndpoint := screenB570600Rows11776_12032++screenB570600Rows12032_12288
theorem screenB570600Block11776_12288 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11776 screenB570600Boundary12288 screenB570600Rows11776_12288 :=
  screenB570600Block11776_12032.append screenB570600Block12032_12288

def screenB570600Rows11264_12288 : List CellEndpoint := screenB570600Rows11264_11776++screenB570600Rows11776_12288
theorem screenB570600Block11264_12288 : GridCertificateBlock screenB570600Parameters screenB570600Boundary11264 screenB570600Boundary12288 screenB570600Rows11264_12288 :=
  screenB570600Block11264_11776.append screenB570600Block11776_12288

end V8.RealModel.ScreenGrid
