import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows13824_13856 : List CellEndpoint := [
  ⟨3506548,3795421⟩,
  ⟨3506508,3795385⟩,
  ⟨3506468,3795349⟩,
  ⟨3506428,3795313⟩,
  ⟨3506388,3795277⟩,
  ⟨3506347,3795241⟩,
  ⟨3506307,3795205⟩,
  ⟨3506267,3795169⟩,
  ⟨3506227,3795134⟩,
  ⟨3506187,3795098⟩,
  ⟨3506147,3795062⟩,
  ⟨3506106,3795026⟩,
  ⟨3506066,3794990⟩,
  ⟨3506026,3794954⟩,
  ⟨3505986,3794918⟩,
  ⟨3505946,3794883⟩,
  ⟨3505906,3794847⟩,
  ⟨3505865,3794811⟩,
  ⟨3505825,3794775⟩,
  ⟨3505785,3794739⟩,
  ⟨3505745,3794703⟩,
  ⟨3505705,3794667⟩,
  ⟨3505665,3794632⟩,
  ⟨3505625,3794596⟩,
  ⟨3505585,3794560⟩,
  ⟨3505544,3794524⟩,
  ⟨3505504,3794488⟩,
  ⟨3505464,3794452⟩,
  ⟨3505424,3794417⟩,
  ⟨3505384,3794381⟩,
  ⟨3505344,3794345⟩,
  ⟨3505304,3794309⟩
]

theorem screenA433200Block13824_13856 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13824 screenA433200Boundary13856 screenA433200Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13824 screenA433200Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13856_13888 : List CellEndpoint := [
  ⟨3505264,3794273⟩,
  ⟨3505223,3794238⟩,
  ⟨3505183,3794202⟩,
  ⟨3505143,3794166⟩,
  ⟨3505103,3794130⟩,
  ⟨3505063,3794094⟩,
  ⟨3505023,3794058⟩,
  ⟨3504983,3794023⟩,
  ⟨3504943,3793987⟩,
  ⟨3504903,3793951⟩,
  ⟨3504863,3793915⟩,
  ⟨3504823,3793879⟩,
  ⟨3504782,3793844⟩,
  ⟨3504742,3793808⟩,
  ⟨3504702,3793772⟩,
  ⟨3504662,3793736⟩,
  ⟨3504622,3793701⟩,
  ⟨3504582,3793665⟩,
  ⟨3504542,3793629⟩,
  ⟨3504502,3793593⟩,
  ⟨3504462,3793557⟩,
  ⟨3504422,3793522⟩,
  ⟨3504382,3793486⟩,
  ⟨3504342,3793450⟩,
  ⟨3504302,3793414⟩,
  ⟨3504262,3793379⟩,
  ⟨3504222,3793343⟩,
  ⟨3504182,3793307⟩,
  ⟨3504141,3793271⟩,
  ⟨3504101,3793236⟩,
  ⟨3504061,3793200⟩,
  ⟨3504021,3793164⟩
]

theorem screenA433200Block13856_13888 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13856 screenA433200Boundary13888 screenA433200Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13856 screenA433200Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13888_13920 : List CellEndpoint := [
  ⟨3503981,3793128⟩,
  ⟨3503941,3793093⟩,
  ⟨3503901,3793057⟩,
  ⟨3503861,3793021⟩,
  ⟨3503821,3792985⟩,
  ⟨3503781,3792950⟩,
  ⟨3503741,3792914⟩,
  ⟨3503701,3792878⟩,
  ⟨3503661,3792842⟩,
  ⟨3503621,3792807⟩,
  ⟨3503581,3792771⟩,
  ⟨3503541,3792735⟩,
  ⟨3503501,3792700⟩,
  ⟨3503461,3792664⟩,
  ⟨3503421,3792628⟩,
  ⟨3503381,3792592⟩,
  ⟨3503341,3792557⟩,
  ⟨3503301,3792521⟩,
  ⟨3503261,3792485⟩,
  ⟨3503221,3792450⟩,
  ⟨3503181,3792414⟩,
  ⟨3503141,3792378⟩,
  ⟨3503101,3792342⟩,
  ⟨3503061,3792307⟩,
  ⟨3503021,3792271⟩,
  ⟨3502981,3792235⟩,
  ⟨3502941,3792200⟩,
  ⟨3502901,3792164⟩,
  ⟨3502861,3792128⟩,
  ⟨3502821,3792093⟩,
  ⟨3502781,3792057⟩,
  ⟨3502741,3792021⟩
]

theorem screenA433200Block13888_13920 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13888 screenA433200Boundary13920 screenA433200Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13888 screenA433200Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13920_13952 : List CellEndpoint := [
  ⟨3502701,3791986⟩,
  ⟨3502661,3791950⟩,
  ⟨3502621,3791914⟩,
  ⟨3502581,3791879⟩,
  ⟨3502542,3791843⟩,
  ⟨3502502,3791807⟩,
  ⟨3502462,3791772⟩,
  ⟨3502422,3791736⟩,
  ⟨3502382,3791700⟩,
  ⟨3502342,3791665⟩,
  ⟨3502302,3791629⟩,
  ⟨3502262,3791593⟩,
  ⟨3502222,3791558⟩,
  ⟨3502182,3791522⟩,
  ⟨3502142,3791486⟩,
  ⟨3502102,3791451⟩,
  ⟨3502062,3791415⟩,
  ⟨3502022,3791380⟩,
  ⟨3501982,3791344⟩,
  ⟨3501942,3791308⟩,
  ⟨3501903,3791273⟩,
  ⟨3501863,3791237⟩,
  ⟨3501823,3791201⟩,
  ⟨3501783,3791166⟩,
  ⟨3501743,3791130⟩,
  ⟨3501703,3791095⟩,
  ⟨3501663,3791059⟩,
  ⟨3501623,3791023⟩,
  ⟨3501583,3790988⟩,
  ⟨3501543,3790952⟩,
  ⟨3501503,3790916⟩,
  ⟨3501464,3790881⟩
]

theorem screenA433200Block13920_13952 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13920 screenA433200Boundary13952 screenA433200Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13920 screenA433200Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13952_13984 : List CellEndpoint := [
  ⟨3501424,3790845⟩,
  ⟨3501384,3790810⟩,
  ⟨3501344,3790774⟩,
  ⟨3501304,3790738⟩,
  ⟨3501264,3790703⟩,
  ⟨3501224,3790667⟩,
  ⟨3501184,3790632⟩,
  ⟨3501144,3790596⟩,
  ⟨3501105,3790561⟩,
  ⟨3501065,3790525⟩,
  ⟨3501025,3790489⟩,
  ⟨3500985,3790454⟩,
  ⟨3500945,3790418⟩,
  ⟨3500905,3790383⟩,
  ⟨3500865,3790347⟩,
  ⟨3500825,3790312⟩,
  ⟨3500786,3790276⟩,
  ⟨3500746,3790240⟩,
  ⟨3500706,3790205⟩,
  ⟨3500666,3790169⟩,
  ⟨3500626,3790134⟩,
  ⟨3500586,3790098⟩,
  ⟨3500546,3790063⟩,
  ⟨3500507,3790027⟩,
  ⟨3500467,3789992⟩,
  ⟨3500427,3789956⟩,
  ⟨3500387,3789920⟩,
  ⟨3500347,3789885⟩,
  ⟨3500307,3789849⟩,
  ⟨3500268,3789814⟩,
  ⟨3500228,3789778⟩,
  ⟨3500188,3789743⟩
]

theorem screenA433200Block13952_13984 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13952 screenA433200Boundary13984 screenA433200Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13952 screenA433200Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13984_14016 : List CellEndpoint := [
  ⟨3500148,3789707⟩,
  ⟨3500108,3789672⟩,
  ⟨3500068,3789636⟩,
  ⟨3500029,3789601⟩,
  ⟨3499989,3789565⟩,
  ⟨3499949,3789530⟩,
  ⟨3499909,3789494⟩,
  ⟨3499869,3789459⟩,
  ⟨3499830,3789423⟩,
  ⟨3499790,3789388⟩,
  ⟨3499750,3789352⟩,
  ⟨3499710,3789317⟩,
  ⟨3499670,3789281⟩,
  ⟨3499631,3789246⟩,
  ⟨3499591,3789210⟩,
  ⟨3499551,3789175⟩,
  ⟨3499511,3789139⟩,
  ⟨3499471,3789104⟩,
  ⟨3499432,3789068⟩,
  ⟨3499392,3789033⟩,
  ⟨3499352,3788997⟩,
  ⟨3499312,3788962⟩,
  ⟨3499273,3788926⟩,
  ⟨3499233,3788891⟩,
  ⟨3499193,3788855⟩,
  ⟨3499153,3788820⟩,
  ⟨3499113,3788784⟩,
  ⟨3499074,3788749⟩,
  ⟨3499034,3788713⟩,
  ⟨3498994,3788678⟩,
  ⟨3498954,3788642⟩,
  ⟨3498915,3788607⟩
]

theorem screenA433200Block13984_14016 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13984 screenA433200Boundary14016 screenA433200Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13984 screenA433200Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14016_14048 : List CellEndpoint := [
  ⟨3498875,3788571⟩,
  ⟨3498835,3788536⟩,
  ⟨3498795,3788501⟩,
  ⟨3498756,3788465⟩,
  ⟨3498716,3788430⟩,
  ⟨3498676,3788394⟩,
  ⟨3498636,3788359⟩,
  ⟨3498597,3788323⟩,
  ⟨3498557,3788288⟩,
  ⟨3498517,3788252⟩,
  ⟨3498477,3788217⟩,
  ⟨3498438,3788182⟩,
  ⟨3498398,3788146⟩,
  ⟨3498358,3788111⟩,
  ⟨3498319,3788075⟩,
  ⟨3498279,3788040⟩,
  ⟨3498239,3788004⟩,
  ⟨3498199,3787969⟩,
  ⟨3498160,3787934⟩,
  ⟨3498120,3787898⟩,
  ⟨3498080,3787863⟩,
  ⟨3498041,3787827⟩,
  ⟨3498001,3787792⟩,
  ⟨3497961,3787757⟩,
  ⟨3497922,3787721⟩,
  ⟨3497882,3787686⟩,
  ⟨3497842,3787650⟩,
  ⟨3497802,3787615⟩,
  ⟨3497763,3787580⟩,
  ⟨3497723,3787544⟩,
  ⟨3497683,3787509⟩,
  ⟨3497644,3787473⟩
]

theorem screenA433200Block14016_14048 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14016 screenA433200Boundary14048 screenA433200Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14016 screenA433200Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14048_14080 : List CellEndpoint := [
  ⟨3497604,3787438⟩,
  ⟨3497564,3787403⟩,
  ⟨3497525,3787367⟩,
  ⟨3497485,3787332⟩,
  ⟨3497445,3787296⟩,
  ⟨3497406,3787261⟩,
  ⟨3497366,3787226⟩,
  ⟨3497326,3787190⟩,
  ⟨3497287,3787155⟩,
  ⟨3497247,3787120⟩,
  ⟨3497207,3787084⟩,
  ⟨3497168,3787049⟩,
  ⟨3497128,3787014⟩,
  ⟨3497088,3786978⟩,
  ⟨3497049,3786943⟩,
  ⟨3497009,3786907⟩,
  ⟨3496969,3786872⟩,
  ⟨3496930,3786837⟩,
  ⟨3496890,3786801⟩,
  ⟨3496850,3786766⟩,
  ⟨3496811,3786731⟩,
  ⟨3496771,3786695⟩,
  ⟨3496732,3786660⟩,
  ⟨3496692,3786625⟩,
  ⟨3496652,3786589⟩,
  ⟨3496613,3786554⟩,
  ⟨3496573,3786519⟩,
  ⟨3496533,3786483⟩,
  ⟨3496494,3786448⟩,
  ⟨3496454,3786413⟩,
  ⟨3496415,3786377⟩,
  ⟨3496375,3786342⟩
]

theorem screenA433200Block14048_14080 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14048 screenA433200Boundary14080 screenA433200Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14048 screenA433200Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14080_14112 : List CellEndpoint := [
  ⟨3496335,3786307⟩,
  ⟨3496296,3786271⟩,
  ⟨3496256,3786236⟩,
  ⟨3496216,3786201⟩,
  ⟨3496177,3786166⟩,
  ⟨3496137,3786130⟩,
  ⟨3496098,3786095⟩,
  ⟨3496058,3786060⟩,
  ⟨3496018,3786024⟩,
  ⟨3495979,3785989⟩,
  ⟨3495939,3785954⟩,
  ⟨3495900,3785918⟩,
  ⟨3495860,3785883⟩,
  ⟨3495820,3785848⟩,
  ⟨3495781,3785813⟩,
  ⟨3495741,3785777⟩,
  ⟨3495702,3785742⟩,
  ⟨3495662,3785707⟩,
  ⟨3495623,3785671⟩,
  ⟨3495583,3785636⟩,
  ⟨3495543,3785601⟩,
  ⟨3495504,3785566⟩,
  ⟨3495464,3785530⟩,
  ⟨3495425,3785495⟩,
  ⟨3495385,3785460⟩,
  ⟨3495346,3785425⟩,
  ⟨3495306,3785389⟩,
  ⟨3495266,3785354⟩,
  ⟨3495227,3785319⟩,
  ⟨3495187,3785284⟩,
  ⟨3495148,3785248⟩,
  ⟨3495108,3785213⟩
]

theorem screenA433200Block14080_14112 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14080 screenA433200Boundary14112 screenA433200Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14080 screenA433200Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14112_14144 : List CellEndpoint := [
  ⟨3495069,3785178⟩,
  ⟨3495029,3785143⟩,
  ⟨3494990,3785107⟩,
  ⟨3494950,3785072⟩,
  ⟨3494911,3785037⟩,
  ⟨3494871,3785002⟩,
  ⟨3494831,3784966⟩,
  ⟨3494792,3784931⟩,
  ⟨3494752,3784896⟩,
  ⟨3494713,3784861⟩,
  ⟨3494673,3784826⟩,
  ⟨3494634,3784790⟩,
  ⟨3494594,3784755⟩,
  ⟨3494555,3784720⟩,
  ⟨3494515,3784685⟩,
  ⟨3494476,3784649⟩,
  ⟨3494436,3784614⟩,
  ⟨3494397,3784579⟩,
  ⟨3494357,3784544⟩,
  ⟨3494318,3784509⟩,
  ⟨3494278,3784473⟩,
  ⟨3494239,3784438⟩,
  ⟨3494199,3784403⟩,
  ⟨3494160,3784368⟩,
  ⟨3494120,3784333⟩,
  ⟨3494081,3784297⟩,
  ⟨3494041,3784262⟩,
  ⟨3494002,3784227⟩,
  ⟨3493962,3784192⟩,
  ⟨3493923,3784157⟩,
  ⟨3493883,3784122⟩,
  ⟨3493844,3784086⟩
]

theorem screenA433200Block14112_14144 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14112 screenA433200Boundary14144 screenA433200Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14112 screenA433200Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14144_14176 : List CellEndpoint := [
  ⟨3493804,3784051⟩,
  ⟨3493765,3784016⟩,
  ⟨3493725,3783981⟩,
  ⟨3493686,3783946⟩,
  ⟨3493647,3783911⟩,
  ⟨3493607,3783875⟩,
  ⟨3493568,3783840⟩,
  ⟨3493528,3783805⟩,
  ⟨3493489,3783770⟩,
  ⟨3493449,3783735⟩,
  ⟨3493410,3783700⟩,
  ⟨3493370,3783664⟩,
  ⟨3493331,3783629⟩,
  ⟨3493291,3783594⟩,
  ⟨3493252,3783559⟩,
  ⟨3493213,3783524⟩,
  ⟨3493173,3783489⟩,
  ⟨3493134,3783454⟩,
  ⟨3493094,3783418⟩,
  ⟨3493055,3783383⟩,
  ⟨3493015,3783348⟩,
  ⟨3492976,3783313⟩,
  ⟨3492937,3783278⟩,
  ⟨3492897,3783243⟩,
  ⟨3492858,3783208⟩,
  ⟨3492818,3783173⟩,
  ⟨3492779,3783137⟩,
  ⟨3492739,3783102⟩,
  ⟨3492700,3783067⟩,
  ⟨3492661,3783032⟩,
  ⟨3492621,3782997⟩,
  ⟨3492582,3782962⟩
]

theorem screenA433200Block14144_14176 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14144 screenA433200Boundary14176 screenA433200Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14144 screenA433200Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14176_14208 : List CellEndpoint := [
  ⟨3492542,3782927⟩,
  ⟨3492503,3782892⟩,
  ⟨3492464,3782857⟩,
  ⟨3492424,3782821⟩,
  ⟨3492385,3782786⟩,
  ⟨3492345,3782751⟩,
  ⟨3492306,3782716⟩,
  ⟨3492267,3782681⟩,
  ⟨3492227,3782646⟩,
  ⟨3492188,3782611⟩,
  ⟨3492148,3782576⟩,
  ⟨3492109,3782541⟩,
  ⟨3492070,3782506⟩,
  ⟨3492030,3782471⟩,
  ⟨3491991,3782436⟩,
  ⟨3491952,3782400⟩,
  ⟨3491912,3782365⟩,
  ⟨3491873,3782330⟩,
  ⟨3491833,3782295⟩,
  ⟨3491794,3782260⟩,
  ⟨3491755,3782225⟩,
  ⟨3491715,3782190⟩,
  ⟨3491676,3782155⟩,
  ⟨3491637,3782120⟩,
  ⟨3491597,3782085⟩,
  ⟨3491558,3782050⟩,
  ⟨3491519,3782015⟩,
  ⟨3491479,3781980⟩,
  ⟨3491440,3781945⟩,
  ⟨3491401,3781910⟩,
  ⟨3491361,3781875⟩,
  ⟨3491322,3781840⟩
]

theorem screenA433200Block14176_14208 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14176 screenA433200Boundary14208 screenA433200Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14176 screenA433200Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14208_14240 : List CellEndpoint := [
  ⟨3491283,3781805⟩,
  ⟨3491243,3781770⟩,
  ⟨3491204,3781735⟩,
  ⟨3491165,3781699⟩,
  ⟨3491125,3781664⟩,
  ⟨3491086,3781629⟩,
  ⟨3491047,3781594⟩,
  ⟨3491007,3781559⟩,
  ⟨3490968,3781524⟩,
  ⟨3490929,3781489⟩,
  ⟨3490889,3781454⟩,
  ⟨3490850,3781419⟩,
  ⟨3490811,3781384⟩,
  ⟨3490771,3781349⟩,
  ⟨3490732,3781314⟩,
  ⟨3490693,3781279⟩,
  ⟨3490653,3781244⟩,
  ⟨3490614,3781209⟩,
  ⟨3490575,3781174⟩,
  ⟨3490536,3781139⟩,
  ⟨3490496,3781104⟩,
  ⟨3490457,3781069⟩,
  ⟨3490418,3781034⟩,
  ⟨3490378,3780999⟩,
  ⟨3490339,3780964⟩,
  ⟨3490300,3780929⟩,
  ⟨3490260,3780894⟩,
  ⟨3490221,3780859⟩,
  ⟨3490182,3780824⟩,
  ⟨3490143,3780790⟩,
  ⟨3490103,3780755⟩,
  ⟨3490064,3780720⟩
]

theorem screenA433200Block14208_14240 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14208 screenA433200Boundary14240 screenA433200Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14208 screenA433200Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14240_14272 : List CellEndpoint := [
  ⟨3490025,3780685⟩,
  ⟨3489985,3780650⟩,
  ⟨3489946,3780615⟩,
  ⟨3489907,3780580⟩,
  ⟨3489868,3780545⟩,
  ⟨3489828,3780510⟩,
  ⟨3489789,3780475⟩,
  ⟨3489750,3780440⟩,
  ⟨3489711,3780405⟩,
  ⟨3489671,3780370⟩,
  ⟨3489632,3780335⟩,
  ⟨3489593,3780300⟩,
  ⟨3489554,3780265⟩,
  ⟨3489514,3780230⟩,
  ⟨3489475,3780195⟩,
  ⟨3489436,3780160⟩,
  ⟨3489397,3780125⟩,
  ⟨3489357,3780091⟩,
  ⟨3489318,3780056⟩,
  ⟨3489279,3780021⟩,
  ⟨3489240,3779986⟩,
  ⟨3489201,3779951⟩,
  ⟨3489161,3779916⟩,
  ⟨3489122,3779881⟩,
  ⟨3489083,3779846⟩,
  ⟨3489044,3779811⟩,
  ⟨3489004,3779776⟩,
  ⟨3488965,3779741⟩,
  ⟨3488926,3779706⟩,
  ⟨3488887,3779672⟩,
  ⟨3488848,3779637⟩,
  ⟨3488808,3779602⟩
]

theorem screenA433200Block14240_14272 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14240 screenA433200Boundary14272 screenA433200Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14240 screenA433200Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14272_14304 : List CellEndpoint := [
  ⟨3488769,3779567⟩,
  ⟨3488730,3779532⟩,
  ⟨3488691,3779497⟩,
  ⟨3488652,3779462⟩,
  ⟨3488612,3779427⟩,
  ⟨3488573,3779392⟩,
  ⟨3488534,3779358⟩,
  ⟨3488495,3779323⟩,
  ⟨3488456,3779288⟩,
  ⟨3488416,3779253⟩,
  ⟨3488377,3779218⟩,
  ⟨3488338,3779183⟩,
  ⟨3488299,3779148⟩,
  ⟨3488260,3779113⟩,
  ⟨3488221,3779079⟩,
  ⟨3488181,3779044⟩,
  ⟨3488142,3779009⟩,
  ⟨3488103,3778974⟩,
  ⟨3488064,3778939⟩,
  ⟨3488025,3778904⟩,
  ⟨3487986,3778869⟩,
  ⟨3487946,3778835⟩,
  ⟨3487907,3778800⟩,
  ⟨3487868,3778765⟩,
  ⟨3487829,3778730⟩,
  ⟨3487790,3778695⟩,
  ⟨3487751,3778660⟩,
  ⟨3487712,3778625⟩,
  ⟨3487672,3778591⟩,
  ⟨3487633,3778556⟩,
  ⟨3487594,3778521⟩,
  ⟨3487555,3778486⟩
]

theorem screenA433200Block14272_14304 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14272 screenA433200Boundary14304 screenA433200Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14272 screenA433200Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14304_14336 : List CellEndpoint := [
  ⟨3487516,3778451⟩,
  ⟨3487477,3778417⟩,
  ⟨3487438,3778382⟩,
  ⟨3487398,3778347⟩,
  ⟨3487359,3778312⟩,
  ⟨3487320,3778277⟩,
  ⟨3487281,3778242⟩,
  ⟨3487242,3778208⟩,
  ⟨3487203,3778173⟩,
  ⟨3487164,3778138⟩,
  ⟨3487125,3778103⟩,
  ⟨3487086,3778068⟩,
  ⟨3487046,3778034⟩,
  ⟨3487007,3777999⟩,
  ⟨3486968,3777964⟩,
  ⟨3486929,3777929⟩,
  ⟨3486890,3777894⟩,
  ⟨3486851,3777860⟩,
  ⟨3486812,3777825⟩,
  ⟨3486773,3777790⟩,
  ⟨3486734,3777755⟩,
  ⟨3486695,3777720⟩,
  ⟨3486655,3777686⟩,
  ⟨3486616,3777651⟩,
  ⟨3486577,3777616⟩,
  ⟨3486538,3777581⟩,
  ⟨3486499,3777547⟩,
  ⟨3486460,3777512⟩,
  ⟨3486421,3777477⟩,
  ⟨3486382,3777442⟩,
  ⟨3486343,3777408⟩,
  ⟨3486304,3777373⟩
]

theorem screenA433200Block14304_14336 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14304 screenA433200Boundary14336 screenA433200Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14304 screenA433200Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13824_13888 : List CellEndpoint := screenA433200Rows13824_13856++screenA433200Rows13856_13888
theorem screenA433200Block13824_13888 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13824 screenA433200Boundary13888 screenA433200Rows13824_13888 :=
  screenA433200Block13824_13856.append screenA433200Block13856_13888

def screenA433200Rows13888_13952 : List CellEndpoint := screenA433200Rows13888_13920++screenA433200Rows13920_13952
theorem screenA433200Block13888_13952 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13888 screenA433200Boundary13952 screenA433200Rows13888_13952 :=
  screenA433200Block13888_13920.append screenA433200Block13920_13952

def screenA433200Rows13824_13952 : List CellEndpoint := screenA433200Rows13824_13888++screenA433200Rows13888_13952
theorem screenA433200Block13824_13952 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13824 screenA433200Boundary13952 screenA433200Rows13824_13952 :=
  screenA433200Block13824_13888.append screenA433200Block13888_13952

def screenA433200Rows13952_14016 : List CellEndpoint := screenA433200Rows13952_13984++screenA433200Rows13984_14016
theorem screenA433200Block13952_14016 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13952 screenA433200Boundary14016 screenA433200Rows13952_14016 :=
  screenA433200Block13952_13984.append screenA433200Block13984_14016

def screenA433200Rows14016_14080 : List CellEndpoint := screenA433200Rows14016_14048++screenA433200Rows14048_14080
theorem screenA433200Block14016_14080 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14016 screenA433200Boundary14080 screenA433200Rows14016_14080 :=
  screenA433200Block14016_14048.append screenA433200Block14048_14080

def screenA433200Rows13952_14080 : List CellEndpoint := screenA433200Rows13952_14016++screenA433200Rows14016_14080
theorem screenA433200Block13952_14080 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13952 screenA433200Boundary14080 screenA433200Rows13952_14080 :=
  screenA433200Block13952_14016.append screenA433200Block14016_14080

def screenA433200Rows13824_14080 : List CellEndpoint := screenA433200Rows13824_13952++screenA433200Rows13952_14080
theorem screenA433200Block13824_14080 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13824 screenA433200Boundary14080 screenA433200Rows13824_14080 :=
  screenA433200Block13824_13952.append screenA433200Block13952_14080

def screenA433200Rows14080_14144 : List CellEndpoint := screenA433200Rows14080_14112++screenA433200Rows14112_14144
theorem screenA433200Block14080_14144 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14080 screenA433200Boundary14144 screenA433200Rows14080_14144 :=
  screenA433200Block14080_14112.append screenA433200Block14112_14144

def screenA433200Rows14144_14208 : List CellEndpoint := screenA433200Rows14144_14176++screenA433200Rows14176_14208
theorem screenA433200Block14144_14208 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14144 screenA433200Boundary14208 screenA433200Rows14144_14208 :=
  screenA433200Block14144_14176.append screenA433200Block14176_14208

def screenA433200Rows14080_14208 : List CellEndpoint := screenA433200Rows14080_14144++screenA433200Rows14144_14208
theorem screenA433200Block14080_14208 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14080 screenA433200Boundary14208 screenA433200Rows14080_14208 :=
  screenA433200Block14080_14144.append screenA433200Block14144_14208

def screenA433200Rows14208_14272 : List CellEndpoint := screenA433200Rows14208_14240++screenA433200Rows14240_14272
theorem screenA433200Block14208_14272 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14208 screenA433200Boundary14272 screenA433200Rows14208_14272 :=
  screenA433200Block14208_14240.append screenA433200Block14240_14272

def screenA433200Rows14272_14336 : List CellEndpoint := screenA433200Rows14272_14304++screenA433200Rows14304_14336
theorem screenA433200Block14272_14336 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14272 screenA433200Boundary14336 screenA433200Rows14272_14336 :=
  screenA433200Block14272_14304.append screenA433200Block14304_14336

def screenA433200Rows14208_14336 : List CellEndpoint := screenA433200Rows14208_14272++screenA433200Rows14272_14336
theorem screenA433200Block14208_14336 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14208 screenA433200Boundary14336 screenA433200Rows14208_14336 :=
  screenA433200Block14208_14272.append screenA433200Block14272_14336

def screenA433200Rows14080_14336 : List CellEndpoint := screenA433200Rows14080_14208++screenA433200Rows14208_14336
theorem screenA433200Block14080_14336 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14080 screenA433200Boundary14336 screenA433200Rows14080_14336 :=
  screenA433200Block14080_14208.append screenA433200Block14208_14336

def screenA433200Rows13824_14336 : List CellEndpoint := screenA433200Rows13824_14080++screenA433200Rows14080_14336
theorem screenA433200Block13824_14336 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13824 screenA433200Boundary14336 screenA433200Rows13824_14336 :=
  screenA433200Block13824_14080.append screenA433200Block14080_14336

end V8.RealModel.ScreenGrid
