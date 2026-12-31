import V8Math.ScreenB558500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB558500Rows11264_11296 : List CellEndpoint := [
  ⟨3686688,3960013⟩,
  ⟨3686642,3959970⟩,
  ⟨3686595,3959928⟩,
  ⟨3686549,3959885⟩,
  ⟨3686503,3959843⟩,
  ⟨3686457,3959801⟩,
  ⟨3686410,3959758⟩,
  ⟨3686364,3959716⟩,
  ⟨3686318,3959673⟩,
  ⟨3686272,3959631⟩,
  ⟨3686225,3959589⟩,
  ⟨3686179,3959546⟩,
  ⟨3686133,3959504⟩,
  ⟨3686087,3959462⟩,
  ⟨3686041,3959419⟩,
  ⟨3685994,3959377⟩,
  ⟨3685948,3959335⟩,
  ⟨3685902,3959292⟩,
  ⟨3685856,3959250⟩,
  ⟨3685810,3959208⟩,
  ⟨3685763,3959165⟩,
  ⟨3685717,3959123⟩,
  ⟨3685671,3959081⟩,
  ⟨3685625,3959038⟩,
  ⟨3685579,3958996⟩,
  ⟨3685533,3958954⟩,
  ⟨3685486,3958911⟩,
  ⟨3685440,3958869⟩,
  ⟨3685394,3958827⟩,
  ⟨3685348,3958784⟩,
  ⟨3685302,3958742⟩,
  ⟨3685256,3958700⟩
]

theorem screenB558500Block11264_11296 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11264 screenB558500Boundary11296 screenB558500Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11264 screenB558500Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11296_11328 : List CellEndpoint := [
  ⟨3685209,3958657⟩,
  ⟨3685163,3958615⟩,
  ⟨3685117,3958573⟩,
  ⟨3685071,3958531⟩,
  ⟨3685025,3958488⟩,
  ⟨3684979,3958446⟩,
  ⟨3684933,3958404⟩,
  ⟨3684887,3958361⟩,
  ⟨3684840,3958319⟩,
  ⟨3684794,3958277⟩,
  ⟨3684748,3958235⟩,
  ⟨3684702,3958192⟩,
  ⟨3684656,3958150⟩,
  ⟨3684610,3958108⟩,
  ⟨3684564,3958066⟩,
  ⟨3684518,3958023⟩,
  ⟨3684471,3957981⟩,
  ⟨3684425,3957939⟩,
  ⟨3684379,3957897⟩,
  ⟨3684333,3957854⟩,
  ⟨3684287,3957812⟩,
  ⟨3684241,3957770⟩,
  ⟨3684195,3957728⟩,
  ⟨3684149,3957686⟩,
  ⟨3684103,3957643⟩,
  ⟨3684057,3957601⟩,
  ⟨3684011,3957559⟩,
  ⟨3683965,3957517⟩,
  ⟨3683919,3957474⟩,
  ⟨3683872,3957432⟩,
  ⟨3683826,3957390⟩,
  ⟨3683780,3957348⟩
]

theorem screenB558500Block11296_11328 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11296 screenB558500Boundary11328 screenB558500Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11296 screenB558500Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11328_11360 : List CellEndpoint := [
  ⟨3683734,3957306⟩,
  ⟨3683688,3957264⟩,
  ⟨3683642,3957221⟩,
  ⟨3683596,3957179⟩,
  ⟨3683550,3957137⟩,
  ⟨3683504,3957095⟩,
  ⟨3683458,3957053⟩,
  ⟨3683412,3957010⟩,
  ⟨3683366,3956968⟩,
  ⟨3683320,3956926⟩,
  ⟨3683274,3956884⟩,
  ⟨3683228,3956842⟩,
  ⟨3683182,3956800⟩,
  ⟨3683136,3956758⟩,
  ⟨3683090,3956715⟩,
  ⟨3683044,3956673⟩,
  ⟨3682998,3956631⟩,
  ⟨3682952,3956589⟩,
  ⟨3682906,3956547⟩,
  ⟨3682860,3956505⟩,
  ⟨3682814,3956463⟩,
  ⟨3682768,3956421⟩,
  ⟨3682722,3956378⟩,
  ⟨3682676,3956336⟩,
  ⟨3682630,3956294⟩,
  ⟨3682584,3956252⟩,
  ⟨3682538,3956210⟩,
  ⟨3682492,3956168⟩,
  ⟨3682446,3956126⟩,
  ⟨3682400,3956084⟩,
  ⟨3682355,3956042⟩,
  ⟨3682309,3955999⟩
]

theorem screenB558500Block11328_11360 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11328 screenB558500Boundary11360 screenB558500Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11328 screenB558500Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11360_11392 : List CellEndpoint := [
  ⟨3682263,3955957⟩,
  ⟨3682217,3955915⟩,
  ⟨3682171,3955873⟩,
  ⟨3682125,3955831⟩,
  ⟨3682079,3955789⟩,
  ⟨3682033,3955747⟩,
  ⟨3681987,3955705⟩,
  ⟨3681941,3955663⟩,
  ⟨3681895,3955621⟩,
  ⟨3681849,3955579⟩,
  ⟨3681803,3955537⟩,
  ⟨3681758,3955495⟩,
  ⟨3681712,3955453⟩,
  ⟨3681666,3955411⟩,
  ⟨3681620,3955369⟩,
  ⟨3681574,3955327⟩,
  ⟨3681528,3955285⟩,
  ⟨3681482,3955242⟩,
  ⟨3681436,3955200⟩,
  ⟨3681390,3955158⟩,
  ⟨3681344,3955116⟩,
  ⟨3681299,3955074⟩,
  ⟨3681253,3955032⟩,
  ⟨3681207,3954990⟩,
  ⟨3681161,3954948⟩,
  ⟨3681115,3954906⟩,
  ⟨3681069,3954864⟩,
  ⟨3681023,3954822⟩,
  ⟨3680978,3954780⟩,
  ⟨3680932,3954738⟩,
  ⟨3680886,3954696⟩,
  ⟨3680840,3954654⟩
]

theorem screenB558500Block11360_11392 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11360 screenB558500Boundary11392 screenB558500Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11360 screenB558500Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11392_11424 : List CellEndpoint := [
  ⟨3680794,3954612⟩,
  ⟨3680748,3954570⟩,
  ⟨3680702,3954529⟩,
  ⟨3680657,3954487⟩,
  ⟨3680611,3954445⟩,
  ⟨3680565,3954403⟩,
  ⟨3680519,3954361⟩,
  ⟨3680473,3954319⟩,
  ⟨3680427,3954277⟩,
  ⟨3680382,3954235⟩,
  ⟨3680336,3954193⟩,
  ⟨3680290,3954151⟩,
  ⟨3680244,3954109⟩,
  ⟨3680198,3954067⟩,
  ⟨3680153,3954025⟩,
  ⟨3680107,3953983⟩,
  ⟨3680061,3953941⟩,
  ⟨3680015,3953899⟩,
  ⟨3679970,3953857⟩,
  ⟨3679924,3953815⟩,
  ⟨3679878,3953774⟩,
  ⟨3679832,3953732⟩,
  ⟨3679786,3953690⟩,
  ⟨3679741,3953648⟩,
  ⟨3679695,3953606⟩,
  ⟨3679649,3953564⟩,
  ⟨3679603,3953522⟩,
  ⟨3679558,3953480⟩,
  ⟨3679512,3953438⟩,
  ⟨3679466,3953397⟩,
  ⟨3679420,3953355⟩,
  ⟨3679375,3953313⟩
]

theorem screenB558500Block11392_11424 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11392 screenB558500Boundary11424 screenB558500Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11392 screenB558500Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11424_11456 : List CellEndpoint := [
  ⟨3679329,3953271⟩,
  ⟨3679283,3953229⟩,
  ⟨3679237,3953187⟩,
  ⟨3679192,3953145⟩,
  ⟨3679146,3953103⟩,
  ⟨3679100,3953062⟩,
  ⟨3679055,3953020⟩,
  ⟨3679009,3952978⟩,
  ⟨3678963,3952936⟩,
  ⟨3678917,3952894⟩,
  ⟨3678872,3952852⟩,
  ⟨3678826,3952810⟩,
  ⟨3678780,3952769⟩,
  ⟨3678735,3952727⟩,
  ⟨3678689,3952685⟩,
  ⟨3678643,3952643⟩,
  ⟨3678598,3952601⟩,
  ⟨3678552,3952560⟩,
  ⟨3678506,3952518⟩,
  ⟨3678461,3952476⟩,
  ⟨3678415,3952434⟩,
  ⟨3678369,3952392⟩,
  ⟨3678324,3952350⟩,
  ⟨3678278,3952309⟩,
  ⟨3678232,3952267⟩,
  ⟨3678187,3952225⟩,
  ⟨3678141,3952183⟩,
  ⟨3678095,3952142⟩,
  ⟨3678050,3952100⟩,
  ⟨3678004,3952058⟩,
  ⟨3677958,3952016⟩,
  ⟨3677913,3951974⟩
]

theorem screenB558500Block11424_11456 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11424 screenB558500Boundary11456 screenB558500Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11424 screenB558500Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11456_11488 : List CellEndpoint := [
  ⟨3677867,3951933⟩,
  ⟨3677821,3951891⟩,
  ⟨3677776,3951849⟩,
  ⟨3677730,3951807⟩,
  ⟨3677685,3951766⟩,
  ⟨3677639,3951724⟩,
  ⟨3677593,3951682⟩,
  ⟨3677548,3951640⟩,
  ⟨3677502,3951599⟩,
  ⟨3677457,3951557⟩,
  ⟨3677411,3951515⟩,
  ⟨3677365,3951473⟩,
  ⟨3677320,3951432⟩,
  ⟨3677274,3951390⟩,
  ⟨3677229,3951348⟩,
  ⟨3677183,3951306⟩,
  ⟨3677137,3951265⟩,
  ⟨3677092,3951223⟩,
  ⟨3677046,3951181⟩,
  ⟨3677001,3951140⟩,
  ⟨3676955,3951098⟩,
  ⟨3676910,3951056⟩,
  ⟨3676864,3951015⟩,
  ⟨3676818,3950973⟩,
  ⟨3676773,3950931⟩,
  ⟨3676727,3950889⟩,
  ⟨3676682,3950848⟩,
  ⟨3676636,3950806⟩,
  ⟨3676591,3950764⟩,
  ⟨3676545,3950723⟩,
  ⟨3676500,3950681⟩,
  ⟨3676454,3950639⟩
]

theorem screenB558500Block11456_11488 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11456 screenB558500Boundary11488 screenB558500Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11456 screenB558500Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11488_11520 : List CellEndpoint := [
  ⟨3676409,3950598⟩,
  ⟨3676363,3950556⟩,
  ⟨3676318,3950514⟩,
  ⟨3676272,3950473⟩,
  ⟨3676226,3950431⟩,
  ⟨3676181,3950389⟩,
  ⟨3676135,3950348⟩,
  ⟨3676090,3950306⟩,
  ⟨3676044,3950265⟩,
  ⟨3675999,3950223⟩,
  ⟨3675953,3950181⟩,
  ⟨3675908,3950140⟩,
  ⟨3675862,3950098⟩,
  ⟨3675817,3950056⟩,
  ⟨3675771,3950015⟩,
  ⟨3675726,3949973⟩,
  ⟨3675680,3949932⟩,
  ⟨3675635,3949890⟩,
  ⟨3675590,3949848⟩,
  ⟨3675544,3949807⟩,
  ⟨3675499,3949765⟩,
  ⟨3675453,3949724⟩,
  ⟨3675408,3949682⟩,
  ⟨3675362,3949640⟩,
  ⟨3675317,3949599⟩,
  ⟨3675271,3949557⟩,
  ⟨3675226,3949516⟩,
  ⟨3675180,3949474⟩,
  ⟨3675135,3949432⟩,
  ⟨3675089,3949391⟩,
  ⟨3675044,3949349⟩,
  ⟨3674999,3949308⟩
]

theorem screenB558500Block11488_11520 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11488 screenB558500Boundary11520 screenB558500Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11488 screenB558500Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11520_11552 : List CellEndpoint := [
  ⟨3674953,3949266⟩,
  ⟨3674908,3949225⟩,
  ⟨3674862,3949183⟩,
  ⟨3674817,3949141⟩,
  ⟨3674771,3949100⟩,
  ⟨3674726,3949058⟩,
  ⟨3674681,3949017⟩,
  ⟨3674635,3948975⟩,
  ⟨3674590,3948934⟩,
  ⟨3674544,3948892⟩,
  ⟨3674499,3948851⟩,
  ⟨3674454,3948809⟩,
  ⟨3674408,3948768⟩,
  ⟨3674363,3948726⟩,
  ⟨3674317,3948685⟩,
  ⟨3674272,3948643⟩,
  ⟨3674227,3948602⟩,
  ⟨3674181,3948560⟩,
  ⟨3674136,3948519⟩,
  ⟨3674090,3948477⟩,
  ⟨3674045,3948436⟩,
  ⟨3674000,3948394⟩,
  ⟨3673954,3948353⟩,
  ⟨3673909,3948311⟩,
  ⟨3673864,3948270⟩,
  ⟨3673818,3948228⟩,
  ⟨3673773,3948187⟩,
  ⟨3673728,3948145⟩,
  ⟨3673682,3948104⟩,
  ⟨3673637,3948062⟩,
  ⟨3673592,3948021⟩,
  ⟨3673546,3947979⟩
]

theorem screenB558500Block11520_11552 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11520 screenB558500Boundary11552 screenB558500Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11520 screenB558500Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11552_11584 : List CellEndpoint := [
  ⟨3673501,3947938⟩,
  ⟨3673456,3947896⟩,
  ⟨3673410,3947855⟩,
  ⟨3673365,3947813⟩,
  ⟨3673320,3947772⟩,
  ⟨3673274,3947731⟩,
  ⟨3673229,3947689⟩,
  ⟨3673184,3947648⟩,
  ⟨3673138,3947606⟩,
  ⟨3673093,3947565⟩,
  ⟨3673048,3947523⟩,
  ⟨3673002,3947482⟩,
  ⟨3672957,3947441⟩,
  ⟨3672912,3947399⟩,
  ⟨3672867,3947358⟩,
  ⟨3672821,3947316⟩,
  ⟨3672776,3947275⟩,
  ⟨3672731,3947233⟩,
  ⟨3672686,3947192⟩,
  ⟨3672640,3947151⟩,
  ⟨3672595,3947109⟩,
  ⟨3672550,3947068⟩,
  ⟨3672504,3947027⟩,
  ⟨3672459,3946985⟩,
  ⟨3672414,3946944⟩,
  ⟨3672369,3946902⟩,
  ⟨3672323,3946861⟩,
  ⟨3672278,3946820⟩,
  ⟨3672233,3946778⟩,
  ⟨3672188,3946737⟩,
  ⟨3672143,3946696⟩,
  ⟨3672097,3946654⟩
]

theorem screenB558500Block11552_11584 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11552 screenB558500Boundary11584 screenB558500Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11552 screenB558500Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11584_11616 : List CellEndpoint := [
  ⟨3672052,3946613⟩,
  ⟨3672007,3946571⟩,
  ⟨3671962,3946530⟩,
  ⟨3671916,3946489⟩,
  ⟨3671871,3946447⟩,
  ⟨3671826,3946406⟩,
  ⟨3671781,3946365⟩,
  ⟨3671736,3946323⟩,
  ⟨3671690,3946282⟩,
  ⟨3671645,3946241⟩,
  ⟨3671600,3946199⟩,
  ⟨3671555,3946158⟩,
  ⟨3671510,3946117⟩,
  ⟨3671464,3946075⟩,
  ⟨3671419,3946034⟩,
  ⟨3671374,3945993⟩,
  ⟨3671329,3945951⟩,
  ⟨3671284,3945910⟩,
  ⟨3671238,3945869⟩,
  ⟨3671193,3945828⟩,
  ⟨3671148,3945786⟩,
  ⟨3671103,3945745⟩,
  ⟨3671058,3945704⟩,
  ⟨3671013,3945662⟩,
  ⟨3670967,3945621⟩,
  ⟨3670922,3945580⟩,
  ⟨3670877,3945539⟩,
  ⟨3670832,3945497⟩,
  ⟨3670787,3945456⟩,
  ⟨3670742,3945415⟩,
  ⟨3670697,3945374⟩,
  ⟨3670651,3945332⟩
]

theorem screenB558500Block11584_11616 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11584 screenB558500Boundary11616 screenB558500Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11584 screenB558500Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11616_11648 : List CellEndpoint := [
  ⟨3670606,3945291⟩,
  ⟨3670561,3945250⟩,
  ⟨3670516,3945209⟩,
  ⟨3670471,3945167⟩,
  ⟨3670426,3945126⟩,
  ⟨3670381,3945085⟩,
  ⟨3670336,3945044⟩,
  ⟨3670291,3945002⟩,
  ⟨3670245,3944961⟩,
  ⟨3670200,3944920⟩,
  ⟨3670155,3944879⟩,
  ⟨3670110,3944837⟩,
  ⟨3670065,3944796⟩,
  ⟨3670020,3944755⟩,
  ⟨3669975,3944714⟩,
  ⟨3669930,3944673⟩,
  ⟨3669885,3944631⟩,
  ⟨3669840,3944590⟩,
  ⟨3669794,3944549⟩,
  ⟨3669749,3944508⟩,
  ⟨3669704,3944467⟩,
  ⟨3669659,3944425⟩,
  ⟨3669614,3944384⟩,
  ⟨3669569,3944343⟩,
  ⟨3669524,3944302⟩,
  ⟨3669479,3944261⟩,
  ⟨3669434,3944219⟩,
  ⟨3669389,3944178⟩,
  ⟨3669344,3944137⟩,
  ⟨3669299,3944096⟩,
  ⟨3669254,3944055⟩,
  ⟨3669209,3944014⟩
]

theorem screenB558500Block11616_11648 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11616 screenB558500Boundary11648 screenB558500Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11616 screenB558500Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11648_11680 : List CellEndpoint := [
  ⟨3669164,3943972⟩,
  ⟨3669119,3943931⟩,
  ⟨3669074,3943890⟩,
  ⟨3669029,3943849⟩,
  ⟨3668984,3943808⟩,
  ⟨3668939,3943767⟩,
  ⟨3668894,3943726⟩,
  ⟨3668849,3943684⟩,
  ⟨3668804,3943643⟩,
  ⟨3668759,3943602⟩,
  ⟨3668714,3943561⟩,
  ⟨3668669,3943520⟩,
  ⟨3668624,3943479⟩,
  ⟨3668579,3943438⟩,
  ⟨3668534,3943397⟩,
  ⟨3668489,3943356⟩,
  ⟨3668444,3943314⟩,
  ⟨3668399,3943273⟩,
  ⟨3668354,3943232⟩,
  ⟨3668309,3943191⟩,
  ⟨3668264,3943150⟩,
  ⟨3668219,3943109⟩,
  ⟨3668174,3943068⟩,
  ⟨3668129,3943027⟩,
  ⟨3668084,3942986⟩,
  ⟨3668039,3942945⟩,
  ⟨3667994,3942904⟩,
  ⟨3667949,3942862⟩,
  ⟨3667904,3942821⟩,
  ⟨3667859,3942780⟩,
  ⟨3667814,3942739⟩,
  ⟨3667769,3942698⟩
]

theorem screenB558500Block11648_11680 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11648 screenB558500Boundary11680 screenB558500Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11648 screenB558500Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11680_11712 : List CellEndpoint := [
  ⟨3667724,3942657⟩,
  ⟨3667679,3942616⟩,
  ⟨3667634,3942575⟩,
  ⟨3667590,3942534⟩,
  ⟨3667545,3942493⟩,
  ⟨3667500,3942452⟩,
  ⟨3667455,3942411⟩,
  ⟨3667410,3942370⟩,
  ⟨3667365,3942329⟩,
  ⟨3667320,3942288⟩,
  ⟨3667275,3942247⟩,
  ⟨3667230,3942206⟩,
  ⟨3667185,3942165⟩,
  ⟨3667140,3942124⟩,
  ⟨3667096,3942083⟩,
  ⟨3667051,3942042⟩,
  ⟨3667006,3942001⟩,
  ⟨3666961,3941960⟩,
  ⟨3666916,3941919⟩,
  ⟨3666871,3941878⟩,
  ⟨3666826,3941837⟩,
  ⟨3666781,3941796⟩,
  ⟨3666737,3941755⟩,
  ⟨3666692,3941714⟩,
  ⟨3666647,3941673⟩,
  ⟨3666602,3941632⟩,
  ⟨3666557,3941591⟩,
  ⟨3666512,3941550⟩,
  ⟨3666467,3941509⟩,
  ⟨3666423,3941468⟩,
  ⟨3666378,3941427⟩,
  ⟨3666333,3941386⟩
]

theorem screenB558500Block11680_11712 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11680 screenB558500Boundary11712 screenB558500Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11680 screenB558500Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11712_11744 : List CellEndpoint := [
  ⟨3666288,3941345⟩,
  ⟨3666243,3941304⟩,
  ⟨3666198,3941263⟩,
  ⟨3666154,3941222⟩,
  ⟨3666109,3941181⟩,
  ⟨3666064,3941140⟩,
  ⟨3666019,3941099⟩,
  ⟨3665974,3941058⟩,
  ⟨3665930,3941018⟩,
  ⟨3665885,3940977⟩,
  ⟨3665840,3940936⟩,
  ⟨3665795,3940895⟩,
  ⟨3665750,3940854⟩,
  ⟨3665706,3940813⟩,
  ⟨3665661,3940772⟩,
  ⟨3665616,3940731⟩,
  ⟨3665571,3940690⟩,
  ⟨3665526,3940649⟩,
  ⟨3665482,3940608⟩,
  ⟨3665437,3940567⟩,
  ⟨3665392,3940527⟩,
  ⟨3665347,3940486⟩,
  ⟨3665302,3940445⟩,
  ⟨3665258,3940404⟩,
  ⟨3665213,3940363⟩,
  ⟨3665168,3940322⟩,
  ⟨3665123,3940281⟩,
  ⟨3665079,3940240⟩,
  ⟨3665034,3940200⟩,
  ⟨3664989,3940159⟩,
  ⟨3664944,3940118⟩,
  ⟨3664900,3940077⟩
]

theorem screenB558500Block11712_11744 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11712 screenB558500Boundary11744 screenB558500Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11712 screenB558500Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11744_11776 : List CellEndpoint := [
  ⟨3664855,3940036⟩,
  ⟨3664810,3939995⟩,
  ⟨3664765,3939954⟩,
  ⟨3664721,3939914⟩,
  ⟨3664676,3939873⟩,
  ⟨3664631,3939832⟩,
  ⟨3664587,3939791⟩,
  ⟨3664542,3939750⟩,
  ⟨3664497,3939709⟩,
  ⟨3664452,3939669⟩,
  ⟨3664408,3939628⟩,
  ⟨3664363,3939587⟩,
  ⟨3664318,3939546⟩,
  ⟨3664274,3939505⟩,
  ⟨3664229,3939464⟩,
  ⟨3664184,3939424⟩,
  ⟨3664139,3939383⟩,
  ⟨3664095,3939342⟩,
  ⟨3664050,3939301⟩,
  ⟨3664005,3939260⟩,
  ⟨3663961,3939220⟩,
  ⟨3663916,3939179⟩,
  ⟨3663871,3939138⟩,
  ⟨3663827,3939097⟩,
  ⟨3663782,3939057⟩,
  ⟨3663737,3939016⟩,
  ⟨3663693,3938975⟩,
  ⟨3663648,3938934⟩,
  ⟨3663603,3938893⟩,
  ⟨3663559,3938853⟩,
  ⟨3663514,3938812⟩,
  ⟨3663469,3938771⟩
]

theorem screenB558500Block11744_11776 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11744 screenB558500Boundary11776 screenB558500Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11744 screenB558500Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11776_11808 : List CellEndpoint := [
  ⟨3663425,3938730⟩,
  ⟨3663380,3938690⟩,
  ⟨3663335,3938649⟩,
  ⟨3663291,3938608⟩,
  ⟨3663246,3938567⟩,
  ⟨3663202,3938527⟩,
  ⟨3663157,3938486⟩,
  ⟨3663112,3938445⟩,
  ⟨3663068,3938404⟩,
  ⟨3663023,3938364⟩,
  ⟨3662979,3938323⟩,
  ⟨3662934,3938282⟩,
  ⟨3662889,3938242⟩,
  ⟨3662845,3938201⟩,
  ⟨3662800,3938160⟩,
  ⟨3662755,3938119⟩,
  ⟨3662711,3938079⟩,
  ⟨3662666,3938038⟩,
  ⟨3662622,3937997⟩,
  ⟨3662577,3937957⟩,
  ⟨3662533,3937916⟩,
  ⟨3662488,3937875⟩,
  ⟨3662443,3937834⟩,
  ⟨3662399,3937794⟩,
  ⟨3662354,3937753⟩,
  ⟨3662310,3937712⟩,
  ⟨3662265,3937672⟩,
  ⟨3662221,3937631⟩,
  ⟨3662176,3937590⟩,
  ⟨3662131,3937550⟩,
  ⟨3662087,3937509⟩,
  ⟨3662042,3937468⟩
]

theorem screenB558500Block11776_11808 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11776 screenB558500Boundary11808 screenB558500Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11776 screenB558500Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11808_11840 : List CellEndpoint := [
  ⟨3661998,3937428⟩,
  ⟨3661953,3937387⟩,
  ⟨3661909,3937346⟩,
  ⟨3661864,3937306⟩,
  ⟨3661820,3937265⟩,
  ⟨3661775,3937225⟩,
  ⟨3661731,3937184⟩,
  ⟨3661686,3937143⟩,
  ⟨3661642,3937103⟩,
  ⟨3661597,3937062⟩,
  ⟨3661553,3937021⟩,
  ⟨3661508,3936981⟩,
  ⟨3661464,3936940⟩,
  ⟨3661419,3936899⟩,
  ⟨3661375,3936859⟩,
  ⟨3661330,3936818⟩,
  ⟨3661286,3936778⟩,
  ⟨3661241,3936737⟩,
  ⟨3661197,3936696⟩,
  ⟨3661152,3936656⟩,
  ⟨3661108,3936615⟩,
  ⟨3661063,3936575⟩,
  ⟨3661019,3936534⟩,
  ⟨3660974,3936493⟩,
  ⟨3660930,3936453⟩,
  ⟨3660885,3936412⟩,
  ⟨3660841,3936372⟩,
  ⟨3660796,3936331⟩,
  ⟨3660752,3936291⟩,
  ⟨3660708,3936250⟩,
  ⟨3660663,3936209⟩,
  ⟨3660619,3936169⟩
]

theorem screenB558500Block11808_11840 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11808 screenB558500Boundary11840 screenB558500Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11808 screenB558500Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11840_11872 : List CellEndpoint := [
  ⟨3660574,3936128⟩,
  ⟨3660530,3936088⟩,
  ⟨3660485,3936047⟩,
  ⟨3660441,3936007⟩,
  ⟨3660396,3935966⟩,
  ⟨3660352,3935926⟩,
  ⟨3660308,3935885⟩,
  ⟨3660263,3935844⟩,
  ⟨3660219,3935804⟩,
  ⟨3660174,3935763⟩,
  ⟨3660130,3935723⟩,
  ⟨3660085,3935682⟩,
  ⟨3660041,3935642⟩,
  ⟨3659997,3935601⟩,
  ⟨3659952,3935561⟩,
  ⟨3659908,3935520⟩,
  ⟨3659863,3935480⟩,
  ⟨3659819,3935439⟩,
  ⟨3659775,3935399⟩,
  ⟨3659730,3935358⟩,
  ⟨3659686,3935318⟩,
  ⟨3659641,3935277⟩,
  ⟨3659597,3935237⟩,
  ⟨3659553,3935196⟩,
  ⟨3659508,3935156⟩,
  ⟨3659464,3935115⟩,
  ⟨3659420,3935075⟩,
  ⟨3659375,3935034⟩,
  ⟨3659331,3934994⟩,
  ⟨3659286,3934953⟩,
  ⟨3659242,3934913⟩,
  ⟨3659198,3934872⟩
]

theorem screenB558500Block11840_11872 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11840 screenB558500Boundary11872 screenB558500Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11840 screenB558500Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11872_11904 : List CellEndpoint := [
  ⟨3659153,3934832⟩,
  ⟨3659109,3934792⟩,
  ⟨3659065,3934751⟩,
  ⟨3659020,3934711⟩,
  ⟨3658976,3934670⟩,
  ⟨3658932,3934630⟩,
  ⟨3658887,3934589⟩,
  ⟨3658843,3934549⟩,
  ⟨3658799,3934508⟩,
  ⟨3658754,3934468⟩,
  ⟨3658710,3934428⟩,
  ⟨3658666,3934387⟩,
  ⟨3658621,3934347⟩,
  ⟨3658577,3934306⟩,
  ⟨3658533,3934266⟩,
  ⟨3658488,3934225⟩,
  ⟨3658444,3934185⟩,
  ⟨3658400,3934145⟩,
  ⟨3658355,3934104⟩,
  ⟨3658311,3934064⟩,
  ⟨3658267,3934023⟩,
  ⟨3658222,3933983⟩,
  ⟨3658178,3933943⟩,
  ⟨3658134,3933902⟩,
  ⟨3658090,3933862⟩,
  ⟨3658045,3933821⟩,
  ⟨3658001,3933781⟩,
  ⟨3657957,3933741⟩,
  ⟨3657912,3933700⟩,
  ⟨3657868,3933660⟩,
  ⟨3657824,3933619⟩,
  ⟨3657780,3933579⟩
]

theorem screenB558500Block11872_11904 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11872 screenB558500Boundary11904 screenB558500Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11872 screenB558500Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11904_11936 : List CellEndpoint := [
  ⟨3657735,3933539⟩,
  ⟨3657691,3933498⟩,
  ⟨3657647,3933458⟩,
  ⟨3657603,3933418⟩,
  ⟨3657558,3933377⟩,
  ⟨3657514,3933337⟩,
  ⟨3657470,3933297⟩,
  ⟨3657426,3933256⟩,
  ⟨3657381,3933216⟩,
  ⟨3657337,3933176⟩,
  ⟨3657293,3933135⟩,
  ⟨3657249,3933095⟩,
  ⟨3657204,3933055⟩,
  ⟨3657160,3933014⟩,
  ⟨3657116,3932974⟩,
  ⟨3657072,3932934⟩,
  ⟨3657028,3932893⟩,
  ⟨3656983,3932853⟩,
  ⟨3656939,3932813⟩,
  ⟨3656895,3932772⟩,
  ⟨3656851,3932732⟩,
  ⟨3656807,3932692⟩,
  ⟨3656762,3932651⟩,
  ⟨3656718,3932611⟩,
  ⟨3656674,3932571⟩,
  ⟨3656630,3932531⟩,
  ⟨3656586,3932490⟩,
  ⟨3656541,3932450⟩,
  ⟨3656497,3932410⟩,
  ⟨3656453,3932369⟩,
  ⟨3656409,3932329⟩,
  ⟨3656365,3932289⟩
]

theorem screenB558500Block11904_11936 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11904 screenB558500Boundary11936 screenB558500Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11904 screenB558500Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11936_11968 : List CellEndpoint := [
  ⟨3656321,3932249⟩,
  ⟨3656276,3932208⟩,
  ⟨3656232,3932168⟩,
  ⟨3656188,3932128⟩,
  ⟨3656144,3932088⟩,
  ⟨3656100,3932047⟩,
  ⟨3656056,3932007⟩,
  ⟨3656012,3931967⟩,
  ⟨3655967,3931927⟩,
  ⟨3655923,3931886⟩,
  ⟨3655879,3931846⟩,
  ⟨3655835,3931806⟩,
  ⟨3655791,3931766⟩,
  ⟨3655747,3931725⟩,
  ⟨3655703,3931685⟩,
  ⟨3655659,3931645⟩,
  ⟨3655614,3931605⟩,
  ⟨3655570,3931564⟩,
  ⟨3655526,3931524⟩,
  ⟨3655482,3931484⟩,
  ⟨3655438,3931444⟩,
  ⟨3655394,3931404⟩,
  ⟨3655350,3931363⟩,
  ⟨3655306,3931323⟩,
  ⟨3655262,3931283⟩,
  ⟨3655218,3931243⟩,
  ⟨3655173,3931203⟩,
  ⟨3655129,3931162⟩,
  ⟨3655085,3931122⟩,
  ⟨3655041,3931082⟩,
  ⟨3654997,3931042⟩,
  ⟨3654953,3931002⟩
]

theorem screenB558500Block11936_11968 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11936 screenB558500Boundary11968 screenB558500Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11936 screenB558500Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11968_12000 : List CellEndpoint := [
  ⟨3654909,3930962⟩,
  ⟨3654865,3930921⟩,
  ⟨3654821,3930881⟩,
  ⟨3654777,3930841⟩,
  ⟨3654733,3930801⟩,
  ⟨3654689,3930761⟩,
  ⟨3654645,3930721⟩,
  ⟨3654601,3930680⟩,
  ⟨3654557,3930640⟩,
  ⟨3654513,3930600⟩,
  ⟨3654468,3930560⟩,
  ⟨3654424,3930520⟩,
  ⟨3654380,3930480⟩,
  ⟨3654336,3930440⟩,
  ⟨3654292,3930399⟩,
  ⟨3654248,3930359⟩,
  ⟨3654204,3930319⟩,
  ⟨3654160,3930279⟩,
  ⟨3654116,3930239⟩,
  ⟨3654072,3930199⟩,
  ⟨3654028,3930159⟩,
  ⟨3653984,3930119⟩,
  ⟨3653940,3930078⟩,
  ⟨3653896,3930038⟩,
  ⟨3653852,3929998⟩,
  ⟨3653808,3929958⟩,
  ⟨3653764,3929918⟩,
  ⟨3653720,3929878⟩,
  ⟨3653676,3929838⟩,
  ⟨3653632,3929798⟩,
  ⟨3653588,3929758⟩,
  ⟨3653544,3929718⟩
]

theorem screenB558500Block11968_12000 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11968 screenB558500Boundary12000 screenB558500Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 11968 screenB558500Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12000_12032 : List CellEndpoint := [
  ⟨3653500,3929678⟩,
  ⟨3653456,3929637⟩,
  ⟨3653413,3929597⟩,
  ⟨3653369,3929557⟩,
  ⟨3653325,3929517⟩,
  ⟨3653281,3929477⟩,
  ⟨3653237,3929437⟩,
  ⟨3653193,3929397⟩,
  ⟨3653149,3929357⟩,
  ⟨3653105,3929317⟩,
  ⟨3653061,3929277⟩,
  ⟨3653017,3929237⟩,
  ⟨3652973,3929197⟩,
  ⟨3652929,3929157⟩,
  ⟨3652885,3929117⟩,
  ⟨3652841,3929077⟩,
  ⟨3652797,3929037⟩,
  ⟨3652753,3928997⟩,
  ⟨3652709,3928957⟩,
  ⟨3652665,3928917⟩,
  ⟨3652621,3928877⟩,
  ⟨3652577,3928837⟩,
  ⟨3652534,3928797⟩,
  ⟨3652490,3928757⟩,
  ⟨3652446,3928717⟩,
  ⟨3652402,3928677⟩,
  ⟨3652358,3928637⟩,
  ⟨3652314,3928597⟩,
  ⟨3652270,3928557⟩,
  ⟨3652226,3928517⟩,
  ⟨3652182,3928477⟩,
  ⟨3652138,3928437⟩
]

theorem screenB558500Block12000_12032 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12000 screenB558500Boundary12032 screenB558500Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12000 screenB558500Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12032_12064 : List CellEndpoint := [
  ⟨3652095,3928397⟩,
  ⟨3652051,3928357⟩,
  ⟨3652007,3928317⟩,
  ⟨3651963,3928277⟩,
  ⟨3651919,3928237⟩,
  ⟨3651875,3928197⟩,
  ⟨3651831,3928157⟩,
  ⟨3651787,3928117⟩,
  ⟨3651744,3928077⟩,
  ⟨3651700,3928037⟩,
  ⟨3651656,3927997⟩,
  ⟨3651612,3927957⟩,
  ⟨3651568,3927917⟩,
  ⟨3651524,3927877⟩,
  ⟨3651480,3927837⟩,
  ⟨3651437,3927797⟩,
  ⟨3651393,3927757⟩,
  ⟨3651349,3927717⟩,
  ⟨3651305,3927677⟩,
  ⟨3651261,3927637⟩,
  ⟨3651217,3927598⟩,
  ⟨3651174,3927558⟩,
  ⟨3651130,3927518⟩,
  ⟨3651086,3927478⟩,
  ⟨3651042,3927438⟩,
  ⟨3650998,3927398⟩,
  ⟨3650954,3927358⟩,
  ⟨3650911,3927318⟩,
  ⟨3650867,3927278⟩,
  ⟨3650823,3927238⟩,
  ⟨3650779,3927198⟩,
  ⟨3650735,3927159⟩
]

theorem screenB558500Block12032_12064 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12032 screenB558500Boundary12064 screenB558500Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12032 screenB558500Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12064_12096 : List CellEndpoint := [
  ⟨3650692,3927119⟩,
  ⟨3650648,3927079⟩,
  ⟨3650604,3927039⟩,
  ⟨3650560,3926999⟩,
  ⟨3650517,3926959⟩,
  ⟨3650473,3926919⟩,
  ⟨3650429,3926879⟩,
  ⟨3650385,3926840⟩,
  ⟨3650341,3926800⟩,
  ⟨3650298,3926760⟩,
  ⟨3650254,3926720⟩,
  ⟨3650210,3926680⟩,
  ⟨3650166,3926640⟩,
  ⟨3650123,3926600⟩,
  ⟨3650079,3926561⟩,
  ⟨3650035,3926521⟩,
  ⟨3649991,3926481⟩,
  ⟨3649948,3926441⟩,
  ⟨3649904,3926401⟩,
  ⟨3649860,3926361⟩,
  ⟨3649816,3926321⟩,
  ⟨3649773,3926282⟩,
  ⟨3649729,3926242⟩,
  ⟨3649685,3926202⟩,
  ⟨3649642,3926162⟩,
  ⟨3649598,3926122⟩,
  ⟨3649554,3926083⟩,
  ⟨3649510,3926043⟩,
  ⟨3649467,3926003⟩,
  ⟨3649423,3925963⟩,
  ⟨3649379,3925923⟩,
  ⟨3649336,3925884⟩
]

theorem screenB558500Block12064_12096 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12064 screenB558500Boundary12096 screenB558500Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12064 screenB558500Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12096_12128 : List CellEndpoint := [
  ⟨3649292,3925844⟩,
  ⟨3649248,3925804⟩,
  ⟨3649204,3925764⟩,
  ⟨3649161,3925724⟩,
  ⟨3649117,3925685⟩,
  ⟨3649073,3925645⟩,
  ⟨3649030,3925605⟩,
  ⟨3648986,3925565⟩,
  ⟨3648942,3925525⟩,
  ⟨3648899,3925486⟩,
  ⟨3648855,3925446⟩,
  ⟨3648811,3925406⟩,
  ⟨3648768,3925366⟩,
  ⟨3648724,3925327⟩,
  ⟨3648680,3925287⟩,
  ⟨3648637,3925247⟩,
  ⟨3648593,3925207⟩,
  ⟨3648549,3925168⟩,
  ⟨3648506,3925128⟩,
  ⟨3648462,3925088⟩,
  ⟨3648419,3925048⟩,
  ⟨3648375,3925009⟩,
  ⟨3648331,3924969⟩,
  ⟨3648288,3924929⟩,
  ⟨3648244,3924890⟩,
  ⟨3648200,3924850⟩,
  ⟨3648157,3924810⟩,
  ⟨3648113,3924770⟩,
  ⟨3648070,3924731⟩,
  ⟨3648026,3924691⟩,
  ⟨3647982,3924651⟩,
  ⟨3647939,3924612⟩
]

theorem screenB558500Block12096_12128 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12096 screenB558500Boundary12128 screenB558500Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12096 screenB558500Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12128_12160 : List CellEndpoint := [
  ⟨3647895,3924572⟩,
  ⟨3647851,3924532⟩,
  ⟨3647808,3924492⟩,
  ⟨3647764,3924453⟩,
  ⟨3647721,3924413⟩,
  ⟨3647677,3924373⟩,
  ⟨3647633,3924334⟩,
  ⟨3647590,3924294⟩,
  ⟨3647546,3924254⟩,
  ⟨3647503,3924215⟩,
  ⟨3647459,3924175⟩,
  ⟨3647416,3924135⟩,
  ⟨3647372,3924096⟩,
  ⟨3647328,3924056⟩,
  ⟨3647285,3924016⟩,
  ⟨3647241,3923977⟩,
  ⟨3647198,3923937⟩,
  ⟨3647154,3923897⟩,
  ⟨3647111,3923858⟩,
  ⟨3647067,3923818⟩,
  ⟨3647024,3923778⟩,
  ⟨3646980,3923739⟩,
  ⟨3646936,3923699⟩,
  ⟨3646893,3923659⟩,
  ⟨3646849,3923620⟩,
  ⟨3646806,3923580⟩,
  ⟨3646762,3923541⟩,
  ⟨3646719,3923501⟩,
  ⟨3646675,3923461⟩,
  ⟨3646632,3923422⟩,
  ⟨3646588,3923382⟩,
  ⟨3646545,3923342⟩
]

theorem screenB558500Block12128_12160 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12128 screenB558500Boundary12160 screenB558500Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12128 screenB558500Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12160_12192 : List CellEndpoint := [
  ⟨3646501,3923303⟩,
  ⟨3646458,3923263⟩,
  ⟨3646414,3923224⟩,
  ⟨3646371,3923184⟩,
  ⟨3646327,3923144⟩,
  ⟨3646284,3923105⟩,
  ⟨3646240,3923065⟩,
  ⟨3646197,3923026⟩,
  ⟨3646153,3922986⟩,
  ⟨3646110,3922947⟩,
  ⟨3646066,3922907⟩,
  ⟨3646023,3922867⟩,
  ⟨3645979,3922828⟩,
  ⟨3645936,3922788⟩,
  ⟨3645892,3922749⟩,
  ⟨3645849,3922709⟩,
  ⟨3645805,3922670⟩,
  ⟨3645762,3922630⟩,
  ⟨3645718,3922590⟩,
  ⟨3645675,3922551⟩,
  ⟨3645631,3922511⟩,
  ⟨3645588,3922472⟩,
  ⟨3645544,3922432⟩,
  ⟨3645501,3922393⟩,
  ⟨3645457,3922353⟩,
  ⟨3645414,3922314⟩,
  ⟨3645371,3922274⟩,
  ⟨3645327,3922235⟩,
  ⟨3645284,3922195⟩,
  ⟨3645240,3922155⟩,
  ⟨3645197,3922116⟩,
  ⟨3645153,3922076⟩
]

theorem screenB558500Block12160_12192 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12160 screenB558500Boundary12192 screenB558500Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12160 screenB558500Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12192_12224 : List CellEndpoint := [
  ⟨3645110,3922037⟩,
  ⟨3645067,3921997⟩,
  ⟨3645023,3921958⟩,
  ⟨3644980,3921918⟩,
  ⟨3644936,3921879⟩,
  ⟨3644893,3921839⟩,
  ⟨3644849,3921800⟩,
  ⟨3644806,3921760⟩,
  ⟨3644763,3921721⟩,
  ⟨3644719,3921681⟩,
  ⟨3644676,3921642⟩,
  ⟨3644632,3921602⟩,
  ⟨3644589,3921563⟩,
  ⟨3644546,3921523⟩,
  ⟨3644502,3921484⟩,
  ⟨3644459,3921444⟩,
  ⟨3644415,3921405⟩,
  ⟨3644372,3921366⟩,
  ⟨3644329,3921326⟩,
  ⟨3644285,3921287⟩,
  ⟨3644242,3921247⟩,
  ⟨3644199,3921208⟩,
  ⟨3644155,3921168⟩,
  ⟨3644112,3921129⟩,
  ⟨3644068,3921089⟩,
  ⟨3644025,3921050⟩,
  ⟨3643982,3921010⟩,
  ⟨3643938,3920971⟩,
  ⟨3643895,3920932⟩,
  ⟨3643852,3920892⟩,
  ⟨3643808,3920853⟩,
  ⟨3643765,3920813⟩
]

theorem screenB558500Block12192_12224 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12192 screenB558500Boundary12224 screenB558500Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12192 screenB558500Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12224_12256 : List CellEndpoint := [
  ⟨3643722,3920774⟩,
  ⟨3643678,3920734⟩,
  ⟨3643635,3920695⟩,
  ⟨3643592,3920656⟩,
  ⟨3643548,3920616⟩,
  ⟨3643505,3920577⟩,
  ⟨3643462,3920537⟩,
  ⟨3643418,3920498⟩,
  ⟨3643375,3920459⟩,
  ⟨3643332,3920419⟩,
  ⟨3643289,3920380⟩,
  ⟨3643245,3920340⟩,
  ⟨3643202,3920301⟩,
  ⟨3643159,3920262⟩,
  ⟨3643115,3920222⟩,
  ⟨3643072,3920183⟩,
  ⟨3643029,3920143⟩,
  ⟨3642985,3920104⟩,
  ⟨3642942,3920065⟩,
  ⟨3642899,3920025⟩,
  ⟨3642856,3919986⟩,
  ⟨3642812,3919947⟩,
  ⟨3642769,3919907⟩,
  ⟨3642726,3919868⟩,
  ⟨3642683,3919829⟩,
  ⟨3642639,3919789⟩,
  ⟨3642596,3919750⟩,
  ⟨3642553,3919710⟩,
  ⟨3642510,3919671⟩,
  ⟨3642466,3919632⟩,
  ⟨3642423,3919592⟩,
  ⟨3642380,3919553⟩
]

theorem screenB558500Block12224_12256 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12224 screenB558500Boundary12256 screenB558500Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12224 screenB558500Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12256_12288 : List CellEndpoint := [
  ⟨3642337,3919514⟩,
  ⟨3642293,3919474⟩,
  ⟨3642250,3919435⟩,
  ⟨3642207,3919396⟩,
  ⟨3642164,3919356⟩,
  ⟨3642120,3919317⟩,
  ⟨3642077,3919278⟩,
  ⟨3642034,3919239⟩,
  ⟨3641991,3919199⟩,
  ⟨3641947,3919160⟩,
  ⟨3641904,3919121⟩,
  ⟨3641861,3919081⟩,
  ⟨3641818,3919042⟩,
  ⟨3641775,3919003⟩,
  ⟨3641731,3918963⟩,
  ⟨3641688,3918924⟩,
  ⟨3641645,3918885⟩,
  ⟨3641602,3918846⟩,
  ⟨3641559,3918806⟩,
  ⟨3641515,3918767⟩,
  ⟨3641472,3918728⟩,
  ⟨3641429,3918688⟩,
  ⟨3641386,3918649⟩,
  ⟨3641343,3918610⟩,
  ⟨3641299,3918571⟩,
  ⟨3641256,3918531⟩,
  ⟨3641213,3918492⟩,
  ⟨3641170,3918453⟩,
  ⟨3641127,3918414⟩,
  ⟨3641084,3918374⟩,
  ⟨3641040,3918335⟩,
  ⟨3640997,3918296⟩
]

theorem screenB558500Block12256_12288 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12256 screenB558500Boundary12288 screenB558500Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12256 screenB558500Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows11264_11328 : List CellEndpoint := screenB558500Rows11264_11296++screenB558500Rows11296_11328
theorem screenB558500Block11264_11328 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11264 screenB558500Boundary11328 screenB558500Rows11264_11328 :=
  screenB558500Block11264_11296.append screenB558500Block11296_11328

def screenB558500Rows11328_11392 : List CellEndpoint := screenB558500Rows11328_11360++screenB558500Rows11360_11392
theorem screenB558500Block11328_11392 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11328 screenB558500Boundary11392 screenB558500Rows11328_11392 :=
  screenB558500Block11328_11360.append screenB558500Block11360_11392

def screenB558500Rows11264_11392 : List CellEndpoint := screenB558500Rows11264_11328++screenB558500Rows11328_11392
theorem screenB558500Block11264_11392 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11264 screenB558500Boundary11392 screenB558500Rows11264_11392 :=
  screenB558500Block11264_11328.append screenB558500Block11328_11392

def screenB558500Rows11392_11456 : List CellEndpoint := screenB558500Rows11392_11424++screenB558500Rows11424_11456
theorem screenB558500Block11392_11456 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11392 screenB558500Boundary11456 screenB558500Rows11392_11456 :=
  screenB558500Block11392_11424.append screenB558500Block11424_11456

def screenB558500Rows11456_11520 : List CellEndpoint := screenB558500Rows11456_11488++screenB558500Rows11488_11520
theorem screenB558500Block11456_11520 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11456 screenB558500Boundary11520 screenB558500Rows11456_11520 :=
  screenB558500Block11456_11488.append screenB558500Block11488_11520

def screenB558500Rows11392_11520 : List CellEndpoint := screenB558500Rows11392_11456++screenB558500Rows11456_11520
theorem screenB558500Block11392_11520 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11392 screenB558500Boundary11520 screenB558500Rows11392_11520 :=
  screenB558500Block11392_11456.append screenB558500Block11456_11520

def screenB558500Rows11264_11520 : List CellEndpoint := screenB558500Rows11264_11392++screenB558500Rows11392_11520
theorem screenB558500Block11264_11520 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11264 screenB558500Boundary11520 screenB558500Rows11264_11520 :=
  screenB558500Block11264_11392.append screenB558500Block11392_11520

def screenB558500Rows11520_11584 : List CellEndpoint := screenB558500Rows11520_11552++screenB558500Rows11552_11584
theorem screenB558500Block11520_11584 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11520 screenB558500Boundary11584 screenB558500Rows11520_11584 :=
  screenB558500Block11520_11552.append screenB558500Block11552_11584

def screenB558500Rows11584_11648 : List CellEndpoint := screenB558500Rows11584_11616++screenB558500Rows11616_11648
theorem screenB558500Block11584_11648 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11584 screenB558500Boundary11648 screenB558500Rows11584_11648 :=
  screenB558500Block11584_11616.append screenB558500Block11616_11648

def screenB558500Rows11520_11648 : List CellEndpoint := screenB558500Rows11520_11584++screenB558500Rows11584_11648
theorem screenB558500Block11520_11648 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11520 screenB558500Boundary11648 screenB558500Rows11520_11648 :=
  screenB558500Block11520_11584.append screenB558500Block11584_11648

def screenB558500Rows11648_11712 : List CellEndpoint := screenB558500Rows11648_11680++screenB558500Rows11680_11712
theorem screenB558500Block11648_11712 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11648 screenB558500Boundary11712 screenB558500Rows11648_11712 :=
  screenB558500Block11648_11680.append screenB558500Block11680_11712

def screenB558500Rows11712_11776 : List CellEndpoint := screenB558500Rows11712_11744++screenB558500Rows11744_11776
theorem screenB558500Block11712_11776 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11712 screenB558500Boundary11776 screenB558500Rows11712_11776 :=
  screenB558500Block11712_11744.append screenB558500Block11744_11776

def screenB558500Rows11648_11776 : List CellEndpoint := screenB558500Rows11648_11712++screenB558500Rows11712_11776
theorem screenB558500Block11648_11776 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11648 screenB558500Boundary11776 screenB558500Rows11648_11776 :=
  screenB558500Block11648_11712.append screenB558500Block11712_11776

def screenB558500Rows11520_11776 : List CellEndpoint := screenB558500Rows11520_11648++screenB558500Rows11648_11776
theorem screenB558500Block11520_11776 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11520 screenB558500Boundary11776 screenB558500Rows11520_11776 :=
  screenB558500Block11520_11648.append screenB558500Block11648_11776

def screenB558500Rows11264_11776 : List CellEndpoint := screenB558500Rows11264_11520++screenB558500Rows11520_11776
theorem screenB558500Block11264_11776 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11264 screenB558500Boundary11776 screenB558500Rows11264_11776 :=
  screenB558500Block11264_11520.append screenB558500Block11520_11776

def screenB558500Rows11776_11840 : List CellEndpoint := screenB558500Rows11776_11808++screenB558500Rows11808_11840
theorem screenB558500Block11776_11840 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11776 screenB558500Boundary11840 screenB558500Rows11776_11840 :=
  screenB558500Block11776_11808.append screenB558500Block11808_11840

def screenB558500Rows11840_11904 : List CellEndpoint := screenB558500Rows11840_11872++screenB558500Rows11872_11904
theorem screenB558500Block11840_11904 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11840 screenB558500Boundary11904 screenB558500Rows11840_11904 :=
  screenB558500Block11840_11872.append screenB558500Block11872_11904

def screenB558500Rows11776_11904 : List CellEndpoint := screenB558500Rows11776_11840++screenB558500Rows11840_11904
theorem screenB558500Block11776_11904 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11776 screenB558500Boundary11904 screenB558500Rows11776_11904 :=
  screenB558500Block11776_11840.append screenB558500Block11840_11904

def screenB558500Rows11904_11968 : List CellEndpoint := screenB558500Rows11904_11936++screenB558500Rows11936_11968
theorem screenB558500Block11904_11968 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11904 screenB558500Boundary11968 screenB558500Rows11904_11968 :=
  screenB558500Block11904_11936.append screenB558500Block11936_11968

def screenB558500Rows11968_12032 : List CellEndpoint := screenB558500Rows11968_12000++screenB558500Rows12000_12032
theorem screenB558500Block11968_12032 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11968 screenB558500Boundary12032 screenB558500Rows11968_12032 :=
  screenB558500Block11968_12000.append screenB558500Block12000_12032

def screenB558500Rows11904_12032 : List CellEndpoint := screenB558500Rows11904_11968++screenB558500Rows11968_12032
theorem screenB558500Block11904_12032 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11904 screenB558500Boundary12032 screenB558500Rows11904_12032 :=
  screenB558500Block11904_11968.append screenB558500Block11968_12032

def screenB558500Rows11776_12032 : List CellEndpoint := screenB558500Rows11776_11904++screenB558500Rows11904_12032
theorem screenB558500Block11776_12032 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11776 screenB558500Boundary12032 screenB558500Rows11776_12032 :=
  screenB558500Block11776_11904.append screenB558500Block11904_12032

def screenB558500Rows12032_12096 : List CellEndpoint := screenB558500Rows12032_12064++screenB558500Rows12064_12096
theorem screenB558500Block12032_12096 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12032 screenB558500Boundary12096 screenB558500Rows12032_12096 :=
  screenB558500Block12032_12064.append screenB558500Block12064_12096

def screenB558500Rows12096_12160 : List CellEndpoint := screenB558500Rows12096_12128++screenB558500Rows12128_12160
theorem screenB558500Block12096_12160 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12096 screenB558500Boundary12160 screenB558500Rows12096_12160 :=
  screenB558500Block12096_12128.append screenB558500Block12128_12160

def screenB558500Rows12032_12160 : List CellEndpoint := screenB558500Rows12032_12096++screenB558500Rows12096_12160
theorem screenB558500Block12032_12160 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12032 screenB558500Boundary12160 screenB558500Rows12032_12160 :=
  screenB558500Block12032_12096.append screenB558500Block12096_12160

def screenB558500Rows12160_12224 : List CellEndpoint := screenB558500Rows12160_12192++screenB558500Rows12192_12224
theorem screenB558500Block12160_12224 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12160 screenB558500Boundary12224 screenB558500Rows12160_12224 :=
  screenB558500Block12160_12192.append screenB558500Block12192_12224

def screenB558500Rows12224_12288 : List CellEndpoint := screenB558500Rows12224_12256++screenB558500Rows12256_12288
theorem screenB558500Block12224_12288 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12224 screenB558500Boundary12288 screenB558500Rows12224_12288 :=
  screenB558500Block12224_12256.append screenB558500Block12256_12288

def screenB558500Rows12160_12288 : List CellEndpoint := screenB558500Rows12160_12224++screenB558500Rows12224_12288
theorem screenB558500Block12160_12288 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12160 screenB558500Boundary12288 screenB558500Rows12160_12288 :=
  screenB558500Block12160_12224.append screenB558500Block12224_12288

def screenB558500Rows12032_12288 : List CellEndpoint := screenB558500Rows12032_12160++screenB558500Rows12160_12288
theorem screenB558500Block12032_12288 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12032 screenB558500Boundary12288 screenB558500Rows12032_12288 :=
  screenB558500Block12032_12160.append screenB558500Block12160_12288

def screenB558500Rows11776_12288 : List CellEndpoint := screenB558500Rows11776_12032++screenB558500Rows12032_12288
theorem screenB558500Block11776_12288 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11776 screenB558500Boundary12288 screenB558500Rows11776_12288 :=
  screenB558500Block11776_12032.append screenB558500Block12032_12288

def screenB558500Rows11264_12288 : List CellEndpoint := screenB558500Rows11264_11776++screenB558500Rows11776_12288
theorem screenB558500Block11264_12288 : GridCertificateBlock screenB558500Parameters screenB558500Boundary11264 screenB558500Boundary12288 screenB558500Rows11264_12288 :=
  screenB558500Block11264_11776.append screenB558500Block11776_12288

end V8.RealModel.ScreenGrid
