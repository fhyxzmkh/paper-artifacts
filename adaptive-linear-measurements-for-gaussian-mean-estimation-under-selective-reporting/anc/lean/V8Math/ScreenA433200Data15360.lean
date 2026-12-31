import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows15360_15392 : List CellEndpoint := [
  ⟨3447316,3742819⟩,
  ⟨3447279,3742787⟩,
  ⟨3447242,3742754⟩,
  ⟨3447205,3742721⟩,
  ⟨3447168,3742688⟩,
  ⟨3447131,3742656⟩,
  ⟨3447093,3742623⟩,
  ⟨3447056,3742590⟩,
  ⟨3447019,3742558⟩,
  ⟨3446982,3742525⟩,
  ⟨3446945,3742492⟩,
  ⟨3446908,3742460⟩,
  ⟨3446871,3742427⟩,
  ⟨3446834,3742394⟩,
  ⟨3446797,3742362⟩,
  ⟨3446760,3742329⟩,
  ⟨3446723,3742296⟩,
  ⟨3446686,3742264⟩,
  ⟨3446649,3742231⟩,
  ⟨3446612,3742198⟩,
  ⟨3446575,3742166⟩,
  ⟨3446538,3742133⟩,
  ⟨3446501,3742100⟩,
  ⟨3446464,3742068⟩,
  ⟨3446427,3742035⟩,
  ⟨3446390,3742002⟩,
  ⟨3446353,3741970⟩,
  ⟨3446316,3741937⟩,
  ⟨3446279,3741904⟩,
  ⟨3446242,3741872⟩,
  ⟨3446205,3741839⟩,
  ⟨3446168,3741806⟩
]

theorem screenA433200Block15360_15392 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15360 screenA433200Boundary15392 screenA433200Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15360 screenA433200Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15392_15424 : List CellEndpoint := [
  ⟨3446131,3741774⟩,
  ⟨3446094,3741741⟩,
  ⟨3446057,3741708⟩,
  ⟨3446020,3741676⟩,
  ⟨3445983,3741643⟩,
  ⟨3445946,3741610⟩,
  ⟨3445909,3741578⟩,
  ⟨3445872,3741545⟩,
  ⟨3445835,3741513⟩,
  ⟨3445798,3741480⟩,
  ⟨3445761,3741447⟩,
  ⟨3445724,3741415⟩,
  ⟨3445687,3741382⟩,
  ⟨3445650,3741349⟩,
  ⟨3445614,3741317⟩,
  ⟨3445577,3741284⟩,
  ⟨3445540,3741252⟩,
  ⟨3445503,3741219⟩,
  ⟨3445466,3741186⟩,
  ⟨3445429,3741154⟩,
  ⟨3445392,3741121⟩,
  ⟨3445355,3741088⟩,
  ⟨3445318,3741056⟩,
  ⟨3445281,3741023⟩,
  ⟨3445244,3740991⟩,
  ⟨3445207,3740958⟩,
  ⟨3445170,3740925⟩,
  ⟨3445133,3740893⟩,
  ⟨3445096,3740860⟩,
  ⟨3445059,3740828⟩,
  ⟨3445022,3740795⟩,
  ⟨3444985,3740762⟩
]

theorem screenA433200Block15392_15424 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15392 screenA433200Boundary15424 screenA433200Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15392 screenA433200Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15424_15456 : List CellEndpoint := [
  ⟨3444948,3740730⟩,
  ⟨3444912,3740697⟩,
  ⟨3444875,3740665⟩,
  ⟨3444838,3740632⟩,
  ⟨3444801,3740600⟩,
  ⟨3444764,3740567⟩,
  ⟨3444727,3740534⟩,
  ⟨3444690,3740502⟩,
  ⟨3444653,3740469⟩,
  ⟨3444616,3740437⟩,
  ⟨3444579,3740404⟩,
  ⟨3444542,3740372⟩,
  ⟨3444505,3740339⟩,
  ⟨3444468,3740306⟩,
  ⟨3444432,3740274⟩,
  ⟨3444395,3740241⟩,
  ⟨3444358,3740209⟩,
  ⟨3444321,3740176⟩,
  ⟨3444284,3740144⟩,
  ⟨3444247,3740111⟩,
  ⟨3444210,3740079⟩,
  ⟨3444173,3740046⟩,
  ⟨3444136,3740013⟩,
  ⟨3444099,3739981⟩,
  ⟨3444063,3739948⟩,
  ⟨3444026,3739916⟩,
  ⟨3443989,3739883⟩,
  ⟨3443952,3739851⟩,
  ⟨3443915,3739818⟩,
  ⟨3443878,3739786⟩,
  ⟨3443841,3739753⟩,
  ⟨3443804,3739721⟩
]

theorem screenA433200Block15424_15456 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15424 screenA433200Boundary15456 screenA433200Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15424 screenA433200Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15456_15488 : List CellEndpoint := [
  ⟨3443767,3739688⟩,
  ⟨3443731,3739656⟩,
  ⟨3443694,3739623⟩,
  ⟨3443657,3739590⟩,
  ⟨3443620,3739558⟩,
  ⟨3443583,3739525⟩,
  ⟨3443546,3739493⟩,
  ⟨3443509,3739460⟩,
  ⟨3443472,3739428⟩,
  ⟨3443436,3739395⟩,
  ⟨3443399,3739363⟩,
  ⟨3443362,3739330⟩,
  ⟨3443325,3739298⟩,
  ⟨3443288,3739265⟩,
  ⟨3443251,3739233⟩,
  ⟨3443215,3739200⟩,
  ⟨3443178,3739168⟩,
  ⟨3443141,3739135⟩,
  ⟨3443104,3739103⟩,
  ⟨3443067,3739070⟩,
  ⟨3443030,3739038⟩,
  ⟨3442993,3739005⟩,
  ⟨3442957,3738973⟩,
  ⟨3442920,3738940⟩,
  ⟨3442883,3738908⟩,
  ⟨3442846,3738875⟩,
  ⟨3442809,3738843⟩,
  ⟨3442772,3738810⟩,
  ⟨3442736,3738778⟩,
  ⟨3442699,3738745⟩,
  ⟨3442662,3738713⟩,
  ⟨3442625,3738681⟩
]

theorem screenA433200Block15456_15488 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15456 screenA433200Boundary15488 screenA433200Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15456 screenA433200Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15488_15520 : List CellEndpoint := [
  ⟨3442588,3738648⟩,
  ⟨3442552,3738616⟩,
  ⟨3442515,3738583⟩,
  ⟨3442478,3738551⟩,
  ⟨3442441,3738518⟩,
  ⟨3442404,3738486⟩,
  ⟨3442367,3738453⟩,
  ⟨3442331,3738421⟩,
  ⟨3442294,3738388⟩,
  ⟨3442257,3738356⟩,
  ⟨3442220,3738323⟩,
  ⟨3442183,3738291⟩,
  ⟨3442147,3738259⟩,
  ⟨3442110,3738226⟩,
  ⟨3442073,3738194⟩,
  ⟨3442036,3738161⟩,
  ⟨3442000,3738129⟩,
  ⟨3441963,3738096⟩,
  ⟨3441926,3738064⟩,
  ⟨3441889,3738032⟩,
  ⟨3441852,3737999⟩,
  ⟨3441816,3737967⟩,
  ⟨3441779,3737934⟩,
  ⟨3441742,3737902⟩,
  ⟨3441705,3737869⟩,
  ⟨3441669,3737837⟩,
  ⟨3441632,3737805⟩,
  ⟨3441595,3737772⟩,
  ⟨3441558,3737740⟩,
  ⟨3441521,3737707⟩,
  ⟨3441485,3737675⟩,
  ⟨3441448,3737642⟩
]

theorem screenA433200Block15488_15520 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15488 screenA433200Boundary15520 screenA433200Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15488 screenA433200Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15520_15552 : List CellEndpoint := [
  ⟨3441411,3737610⟩,
  ⟨3441374,3737578⟩,
  ⟨3441338,3737545⟩,
  ⟨3441301,3737513⟩,
  ⟨3441264,3737480⟩,
  ⟨3441227,3737448⟩,
  ⟨3441191,3737416⟩,
  ⟨3441154,3737383⟩,
  ⟨3441117,3737351⟩,
  ⟨3441080,3737318⟩,
  ⟨3441044,3737286⟩,
  ⟨3441007,3737254⟩,
  ⟨3440970,3737221⟩,
  ⟨3440933,3737189⟩,
  ⟨3440897,3737156⟩,
  ⟨3440860,3737124⟩,
  ⟨3440823,3737092⟩,
  ⟨3440787,3737059⟩,
  ⟨3440750,3737027⟩,
  ⟨3440713,3736995⟩,
  ⟨3440676,3736962⟩,
  ⟨3440640,3736930⟩,
  ⟨3440603,3736897⟩,
  ⟨3440566,3736865⟩,
  ⟨3440530,3736833⟩,
  ⟨3440493,3736800⟩,
  ⟨3440456,3736768⟩,
  ⟨3440419,3736736⟩,
  ⟨3440383,3736703⟩,
  ⟨3440346,3736671⟩,
  ⟨3440309,3736639⟩,
  ⟨3440273,3736606⟩
]

theorem screenA433200Block15520_15552 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15520 screenA433200Boundary15552 screenA433200Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15520 screenA433200Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15552_15584 : List CellEndpoint := [
  ⟨3440236,3736574⟩,
  ⟨3440199,3736541⟩,
  ⟨3440162,3736509⟩,
  ⟨3440126,3736477⟩,
  ⟨3440089,3736444⟩,
  ⟨3440052,3736412⟩,
  ⟨3440016,3736380⟩,
  ⟨3439979,3736347⟩,
  ⟨3439942,3736315⟩,
  ⟨3439906,3736283⟩,
  ⟨3439869,3736250⟩,
  ⟨3439832,3736218⟩,
  ⟨3439796,3736186⟩,
  ⟨3439759,3736153⟩,
  ⟨3439722,3736121⟩,
  ⟨3439686,3736089⟩,
  ⟨3439649,3736056⟩,
  ⟨3439612,3736024⟩,
  ⟨3439576,3735992⟩,
  ⟨3439539,3735959⟩,
  ⟨3439502,3735927⟩,
  ⟨3439466,3735895⟩,
  ⟨3439429,3735863⟩,
  ⟨3439392,3735830⟩,
  ⟨3439356,3735798⟩,
  ⟨3439319,3735766⟩,
  ⟨3439282,3735733⟩,
  ⟨3439246,3735701⟩,
  ⟨3439209,3735669⟩,
  ⟨3439172,3735636⟩,
  ⟨3439136,3735604⟩,
  ⟨3439099,3735572⟩
]

theorem screenA433200Block15552_15584 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15552 screenA433200Boundary15584 screenA433200Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15552 screenA433200Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15584_15616 : List CellEndpoint := [
  ⟨3439062,3735540⟩,
  ⟨3439026,3735507⟩,
  ⟨3438989,3735475⟩,
  ⟨3438953,3735443⟩,
  ⟨3438916,3735410⟩,
  ⟨3438879,3735378⟩,
  ⟨3438843,3735346⟩,
  ⟨3438806,3735314⟩,
  ⟨3438769,3735281⟩,
  ⟨3438733,3735249⟩,
  ⟨3438696,3735217⟩,
  ⟨3438660,3735184⟩,
  ⟨3438623,3735152⟩,
  ⟨3438586,3735120⟩,
  ⟨3438550,3735088⟩,
  ⟨3438513,3735055⟩,
  ⟨3438476,3735023⟩,
  ⟨3438440,3734991⟩,
  ⟨3438403,3734959⟩,
  ⟨3438367,3734926⟩,
  ⟨3438330,3734894⟩,
  ⟨3438293,3734862⟩,
  ⟨3438257,3734830⟩,
  ⟨3438220,3734797⟩,
  ⟨3438184,3734765⟩,
  ⟨3438147,3734733⟩,
  ⟨3438110,3734701⟩,
  ⟨3438074,3734668⟩,
  ⟨3438037,3734636⟩,
  ⟨3438001,3734604⟩,
  ⟨3437964,3734572⟩,
  ⟨3437927,3734539⟩
]

theorem screenA433200Block15584_15616 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15584 screenA433200Boundary15616 screenA433200Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15584 screenA433200Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15616_15648 : List CellEndpoint := [
  ⟨3437891,3734507⟩,
  ⟨3437854,3734475⟩,
  ⟨3437818,3734443⟩,
  ⟨3437781,3734410⟩,
  ⟨3437744,3734378⟩,
  ⟨3437708,3734346⟩,
  ⟨3437671,3734314⟩,
  ⟨3437635,3734281⟩,
  ⟨3437598,3734249⟩,
  ⟨3437562,3734217⟩,
  ⟨3437525,3734185⟩,
  ⟨3437488,3734153⟩,
  ⟨3437452,3734120⟩,
  ⟨3437415,3734088⟩,
  ⟨3437379,3734056⟩,
  ⟨3437342,3734024⟩,
  ⟨3437306,3733992⟩,
  ⟨3437269,3733959⟩,
  ⟨3437233,3733927⟩,
  ⟨3437196,3733895⟩,
  ⟨3437159,3733863⟩,
  ⟨3437123,3733831⟩,
  ⟨3437086,3733798⟩,
  ⟨3437050,3733766⟩,
  ⟨3437013,3733734⟩,
  ⟨3436977,3733702⟩,
  ⟨3436940,3733670⟩,
  ⟨3436904,3733637⟩,
  ⟨3436867,3733605⟩,
  ⟨3436831,3733573⟩,
  ⟨3436794,3733541⟩,
  ⟨3436757,3733509⟩
]

theorem screenA433200Block15616_15648 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15616 screenA433200Boundary15648 screenA433200Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15616 screenA433200Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15648_15680 : List CellEndpoint := [
  ⟨3436721,3733477⟩,
  ⟨3436684,3733444⟩,
  ⟨3436648,3733412⟩,
  ⟨3436611,3733380⟩,
  ⟨3436575,3733348⟩,
  ⟨3436538,3733316⟩,
  ⟨3436502,3733283⟩,
  ⟨3436465,3733251⟩,
  ⟨3436429,3733219⟩,
  ⟨3436392,3733187⟩,
  ⟨3436356,3733155⟩,
  ⟨3436319,3733123⟩,
  ⟨3436283,3733091⟩,
  ⟨3436246,3733058⟩,
  ⟨3436210,3733026⟩,
  ⟨3436173,3732994⟩,
  ⟨3436137,3732962⟩,
  ⟨3436100,3732930⟩,
  ⟨3436064,3732898⟩,
  ⟨3436027,3732865⟩,
  ⟨3435991,3732833⟩,
  ⟨3435954,3732801⟩,
  ⟨3435918,3732769⟩,
  ⟨3435881,3732737⟩,
  ⟨3435845,3732705⟩,
  ⟨3435808,3732673⟩,
  ⟨3435772,3732641⟩,
  ⟨3435735,3732608⟩,
  ⟨3435699,3732576⟩,
  ⟨3435662,3732544⟩,
  ⟨3435626,3732512⟩,
  ⟨3435589,3732480⟩
]

theorem screenA433200Block15648_15680 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15648 screenA433200Boundary15680 screenA433200Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15648 screenA433200Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15680_15712 : List CellEndpoint := [
  ⟨3435553,3732448⟩,
  ⟨3435516,3732416⟩,
  ⟨3435480,3732384⟩,
  ⟨3435443,3732351⟩,
  ⟨3435407,3732319⟩,
  ⟨3435371,3732287⟩,
  ⟨3435334,3732255⟩,
  ⟨3435298,3732223⟩,
  ⟨3435261,3732191⟩,
  ⟨3435225,3732159⟩,
  ⟨3435188,3732127⟩,
  ⟨3435152,3732095⟩,
  ⟨3435115,3732062⟩,
  ⟨3435079,3732030⟩,
  ⟨3435042,3731998⟩,
  ⟨3435006,3731966⟩,
  ⟨3434970,3731934⟩,
  ⟨3434933,3731902⟩,
  ⟨3434897,3731870⟩,
  ⟨3434860,3731838⟩,
  ⟨3434824,3731806⟩,
  ⟨3434787,3731774⟩,
  ⟨3434751,3731742⟩,
  ⟨3434715,3731710⟩,
  ⟨3434678,3731677⟩,
  ⟨3434642,3731645⟩,
  ⟨3434605,3731613⟩,
  ⟨3434569,3731581⟩,
  ⟨3434532,3731549⟩,
  ⟨3434496,3731517⟩,
  ⟨3434460,3731485⟩,
  ⟨3434423,3731453⟩
]

theorem screenA433200Block15680_15712 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15680 screenA433200Boundary15712 screenA433200Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15680 screenA433200Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15712_15744 : List CellEndpoint := [
  ⟨3434387,3731421⟩,
  ⟨3434350,3731389⟩,
  ⟨3434314,3731357⟩,
  ⟨3434278,3731325⟩,
  ⟨3434241,3731293⟩,
  ⟨3434205,3731261⟩,
  ⟨3434168,3731229⟩,
  ⟨3434132,3731197⟩,
  ⟨3434095,3731164⟩,
  ⟨3434059,3731132⟩,
  ⟨3434023,3731100⟩,
  ⟨3433986,3731068⟩,
  ⟨3433950,3731036⟩,
  ⟨3433914,3731004⟩,
  ⟨3433877,3730972⟩,
  ⟨3433841,3730940⟩,
  ⟨3433804,3730908⟩,
  ⟨3433768,3730876⟩,
  ⟨3433732,3730844⟩,
  ⟨3433695,3730812⟩,
  ⟨3433659,3730780⟩,
  ⟨3433622,3730748⟩,
  ⟨3433586,3730716⟩,
  ⟨3433550,3730684⟩,
  ⟨3433513,3730652⟩,
  ⟨3433477,3730620⟩,
  ⟨3433441,3730588⟩,
  ⟨3433404,3730556⟩,
  ⟨3433368,3730524⟩,
  ⟨3433331,3730492⟩,
  ⟨3433295,3730460⟩,
  ⟨3433259,3730428⟩
]

theorem screenA433200Block15712_15744 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15712 screenA433200Boundary15744 screenA433200Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15712 screenA433200Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15744_15776 : List CellEndpoint := [
  ⟨3433222,3730396⟩,
  ⟨3433186,3730364⟩,
  ⟨3433150,3730332⟩,
  ⟨3433113,3730300⟩,
  ⟨3433077,3730268⟩,
  ⟨3433041,3730236⟩,
  ⟨3433004,3730204⟩,
  ⟨3432968,3730172⟩,
  ⟨3432932,3730140⟩,
  ⟨3432895,3730108⟩,
  ⟨3432859,3730076⟩,
  ⟨3432823,3730044⟩,
  ⟨3432786,3730012⟩,
  ⟨3432750,3729980⟩,
  ⟨3432714,3729948⟩,
  ⟨3432677,3729916⟩,
  ⟨3432641,3729884⟩,
  ⟨3432605,3729852⟩,
  ⟨3432568,3729820⟩,
  ⟨3432532,3729788⟩,
  ⟨3432496,3729756⟩,
  ⟨3432459,3729724⟩,
  ⟨3432423,3729692⟩,
  ⟨3432387,3729660⟩,
  ⟨3432350,3729628⟩,
  ⟨3432314,3729596⟩,
  ⟨3432278,3729564⟩,
  ⟨3432241,3729532⟩,
  ⟨3432205,3729500⟩,
  ⟨3432169,3729468⟩,
  ⟨3432132,3729437⟩,
  ⟨3432096,3729405⟩
]

theorem screenA433200Block15744_15776 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15744 screenA433200Boundary15776 screenA433200Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15744 screenA433200Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15776_15808 : List CellEndpoint := [
  ⟨3432060,3729373⟩,
  ⟨3432024,3729341⟩,
  ⟨3431987,3729309⟩,
  ⟨3431951,3729277⟩,
  ⟨3431915,3729245⟩,
  ⟨3431878,3729213⟩,
  ⟨3431842,3729181⟩,
  ⟨3431806,3729149⟩,
  ⟨3431769,3729117⟩,
  ⟨3431733,3729085⟩,
  ⟨3431697,3729053⟩,
  ⟨3431661,3729021⟩,
  ⟨3431624,3728989⟩,
  ⟨3431588,3728957⟩,
  ⟨3431552,3728926⟩,
  ⟨3431515,3728894⟩,
  ⟨3431479,3728862⟩,
  ⟨3431443,3728830⟩,
  ⟨3431407,3728798⟩,
  ⟨3431370,3728766⟩,
  ⟨3431334,3728734⟩,
  ⟨3431298,3728702⟩,
  ⟨3431262,3728670⟩,
  ⟨3431225,3728638⟩,
  ⟨3431189,3728606⟩,
  ⟨3431153,3728575⟩,
  ⟨3431117,3728543⟩,
  ⟨3431080,3728511⟩,
  ⟨3431044,3728479⟩,
  ⟨3431008,3728447⟩,
  ⟨3430972,3728415⟩,
  ⟨3430935,3728383⟩
]

theorem screenA433200Block15776_15808 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15776 screenA433200Boundary15808 screenA433200Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15776 screenA433200Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15808_15840 : List CellEndpoint := [
  ⟨3430899,3728351⟩,
  ⟨3430863,3728319⟩,
  ⟨3430827,3728287⟩,
  ⟨3430790,3728256⟩,
  ⟨3430754,3728224⟩,
  ⟨3430718,3728192⟩,
  ⟨3430682,3728160⟩,
  ⟨3430645,3728128⟩,
  ⟨3430609,3728096⟩,
  ⟨3430573,3728064⟩,
  ⟨3430537,3728032⟩,
  ⟨3430500,3728001⟩,
  ⟨3430464,3727969⟩,
  ⟨3430428,3727937⟩,
  ⟨3430392,3727905⟩,
  ⟨3430356,3727873⟩,
  ⟨3430319,3727841⟩,
  ⟨3430283,3727809⟩,
  ⟨3430247,3727778⟩,
  ⟨3430211,3727746⟩,
  ⟨3430174,3727714⟩,
  ⟨3430138,3727682⟩,
  ⟨3430102,3727650⟩,
  ⟨3430066,3727618⟩,
  ⟨3430030,3727586⟩,
  ⟨3429993,3727555⟩,
  ⟨3429957,3727523⟩,
  ⟨3429921,3727491⟩,
  ⟨3429885,3727459⟩,
  ⟨3429849,3727427⟩,
  ⟨3429812,3727395⟩,
  ⟨3429776,3727363⟩
]

theorem screenA433200Block15808_15840 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15808 screenA433200Boundary15840 screenA433200Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15808 screenA433200Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15840_15872 : List CellEndpoint := [
  ⟨3429740,3727332⟩,
  ⟨3429704,3727300⟩,
  ⟨3429668,3727268⟩,
  ⟨3429631,3727236⟩,
  ⟨3429595,3727204⟩,
  ⟨3429559,3727173⟩,
  ⟨3429523,3727141⟩,
  ⟨3429487,3727109⟩,
  ⟨3429451,3727077⟩,
  ⟨3429414,3727045⟩,
  ⟨3429378,3727013⟩,
  ⟨3429342,3726982⟩,
  ⟨3429306,3726950⟩,
  ⟨3429270,3726918⟩,
  ⟨3429234,3726886⟩,
  ⟨3429197,3726854⟩,
  ⟨3429161,3726823⟩,
  ⟨3429125,3726791⟩,
  ⟨3429089,3726759⟩,
  ⟨3429053,3726727⟩,
  ⟨3429017,3726695⟩,
  ⟨3428980,3726664⟩,
  ⟨3428944,3726632⟩,
  ⟨3428908,3726600⟩,
  ⟨3428872,3726568⟩,
  ⟨3428836,3726536⟩,
  ⟨3428800,3726505⟩,
  ⟨3428764,3726473⟩,
  ⟨3428727,3726441⟩,
  ⟨3428691,3726409⟩,
  ⟨3428655,3726377⟩,
  ⟨3428619,3726346⟩
]

theorem screenA433200Block15840_15872 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15840 screenA433200Boundary15872 screenA433200Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15840 screenA433200Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15360_15424 : List CellEndpoint := screenA433200Rows15360_15392++screenA433200Rows15392_15424
theorem screenA433200Block15360_15424 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15360 screenA433200Boundary15424 screenA433200Rows15360_15424 :=
  screenA433200Block15360_15392.append screenA433200Block15392_15424

def screenA433200Rows15424_15488 : List CellEndpoint := screenA433200Rows15424_15456++screenA433200Rows15456_15488
theorem screenA433200Block15424_15488 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15424 screenA433200Boundary15488 screenA433200Rows15424_15488 :=
  screenA433200Block15424_15456.append screenA433200Block15456_15488

def screenA433200Rows15360_15488 : List CellEndpoint := screenA433200Rows15360_15424++screenA433200Rows15424_15488
theorem screenA433200Block15360_15488 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15360 screenA433200Boundary15488 screenA433200Rows15360_15488 :=
  screenA433200Block15360_15424.append screenA433200Block15424_15488

def screenA433200Rows15488_15552 : List CellEndpoint := screenA433200Rows15488_15520++screenA433200Rows15520_15552
theorem screenA433200Block15488_15552 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15488 screenA433200Boundary15552 screenA433200Rows15488_15552 :=
  screenA433200Block15488_15520.append screenA433200Block15520_15552

def screenA433200Rows15552_15616 : List CellEndpoint := screenA433200Rows15552_15584++screenA433200Rows15584_15616
theorem screenA433200Block15552_15616 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15552 screenA433200Boundary15616 screenA433200Rows15552_15616 :=
  screenA433200Block15552_15584.append screenA433200Block15584_15616

def screenA433200Rows15488_15616 : List CellEndpoint := screenA433200Rows15488_15552++screenA433200Rows15552_15616
theorem screenA433200Block15488_15616 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15488 screenA433200Boundary15616 screenA433200Rows15488_15616 :=
  screenA433200Block15488_15552.append screenA433200Block15552_15616

def screenA433200Rows15360_15616 : List CellEndpoint := screenA433200Rows15360_15488++screenA433200Rows15488_15616
theorem screenA433200Block15360_15616 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15360 screenA433200Boundary15616 screenA433200Rows15360_15616 :=
  screenA433200Block15360_15488.append screenA433200Block15488_15616

def screenA433200Rows15616_15680 : List CellEndpoint := screenA433200Rows15616_15648++screenA433200Rows15648_15680
theorem screenA433200Block15616_15680 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15616 screenA433200Boundary15680 screenA433200Rows15616_15680 :=
  screenA433200Block15616_15648.append screenA433200Block15648_15680

def screenA433200Rows15680_15744 : List CellEndpoint := screenA433200Rows15680_15712++screenA433200Rows15712_15744
theorem screenA433200Block15680_15744 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15680 screenA433200Boundary15744 screenA433200Rows15680_15744 :=
  screenA433200Block15680_15712.append screenA433200Block15712_15744

def screenA433200Rows15616_15744 : List CellEndpoint := screenA433200Rows15616_15680++screenA433200Rows15680_15744
theorem screenA433200Block15616_15744 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15616 screenA433200Boundary15744 screenA433200Rows15616_15744 :=
  screenA433200Block15616_15680.append screenA433200Block15680_15744

def screenA433200Rows15744_15808 : List CellEndpoint := screenA433200Rows15744_15776++screenA433200Rows15776_15808
theorem screenA433200Block15744_15808 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15744 screenA433200Boundary15808 screenA433200Rows15744_15808 :=
  screenA433200Block15744_15776.append screenA433200Block15776_15808

def screenA433200Rows15808_15872 : List CellEndpoint := screenA433200Rows15808_15840++screenA433200Rows15840_15872
theorem screenA433200Block15808_15872 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15808 screenA433200Boundary15872 screenA433200Rows15808_15872 :=
  screenA433200Block15808_15840.append screenA433200Block15840_15872

def screenA433200Rows15744_15872 : List CellEndpoint := screenA433200Rows15744_15808++screenA433200Rows15808_15872
theorem screenA433200Block15744_15872 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15744 screenA433200Boundary15872 screenA433200Rows15744_15872 :=
  screenA433200Block15744_15808.append screenA433200Block15808_15872

def screenA433200Rows15616_15872 : List CellEndpoint := screenA433200Rows15616_15744++screenA433200Rows15744_15872
theorem screenA433200Block15616_15872 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15616 screenA433200Boundary15872 screenA433200Rows15616_15872 :=
  screenA433200Block15616_15744.append screenA433200Block15744_15872

def screenA433200Rows15360_15872 : List CellEndpoint := screenA433200Rows15360_15616++screenA433200Rows15616_15872
theorem screenA433200Block15360_15872 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15360 screenA433200Boundary15872 screenA433200Rows15360_15872 :=
  screenA433200Block15360_15616.append screenA433200Block15616_15872

end V8.RealModel.ScreenGrid
