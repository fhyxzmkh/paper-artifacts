import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows14848_14880 : List CellEndpoint := [
  ⟨3466532,3759816⟩,
  ⟨3466494,3759783⟩,
  ⟨3466456,3759749⟩,
  ⟨3466418,3759715⟩,
  ⟨3466380,3759682⟩,
  ⟨3466342,3759648⟩,
  ⟨3466304,3759614⟩,
  ⟨3466266,3759581⟩,
  ⟨3466228,3759547⟩,
  ⟨3466190,3759513⟩,
  ⟨3466152,3759479⟩,
  ⟨3466114,3759446⟩,
  ⟨3466076,3759412⟩,
  ⟨3466038,3759378⟩,
  ⟨3466000,3759345⟩,
  ⟨3465962,3759311⟩,
  ⟨3465924,3759277⟩,
  ⟨3465886,3759244⟩,
  ⟨3465848,3759210⟩,
  ⟨3465810,3759176⟩,
  ⟨3465772,3759143⟩,
  ⟨3465734,3759109⟩,
  ⟨3465696,3759075⟩,
  ⟨3465658,3759042⟩,
  ⟨3465620,3759008⟩,
  ⟨3465582,3758975⟩,
  ⟨3465544,3758941⟩,
  ⟨3465506,3758907⟩,
  ⟨3465468,3758874⟩,
  ⟨3465430,3758840⟩,
  ⟨3465392,3758806⟩,
  ⟨3465355,3758773⟩
]

theorem screenA433200Block14848_14880 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14848 screenA433200Boundary14880 screenA433200Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14848 screenA433200Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14880_14912 : List CellEndpoint := [
  ⟨3465317,3758739⟩,
  ⟨3465279,3758705⟩,
  ⟨3465241,3758672⟩,
  ⟨3465203,3758638⟩,
  ⟨3465165,3758605⟩,
  ⟨3465127,3758571⟩,
  ⟨3465089,3758537⟩,
  ⟨3465051,3758504⟩,
  ⟨3465013,3758470⟩,
  ⟨3464975,3758436⟩,
  ⟨3464937,3758403⟩,
  ⟨3464899,3758369⟩,
  ⟨3464861,3758336⟩,
  ⟨3464823,3758302⟩,
  ⟨3464785,3758268⟩,
  ⟨3464747,3758235⟩,
  ⟨3464709,3758201⟩,
  ⟨3464671,3758168⟩,
  ⟨3464634,3758134⟩,
  ⟨3464596,3758100⟩,
  ⟨3464558,3758067⟩,
  ⟨3464520,3758033⟩,
  ⟨3464482,3758000⟩,
  ⟨3464444,3757966⟩,
  ⟨3464406,3757932⟩,
  ⟨3464368,3757899⟩,
  ⟨3464330,3757865⟩,
  ⟨3464292,3757832⟩,
  ⟨3464254,3757798⟩,
  ⟨3464216,3757764⟩,
  ⟨3464179,3757731⟩,
  ⟨3464141,3757697⟩
]

theorem screenA433200Block14880_14912 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14880 screenA433200Boundary14912 screenA433200Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14880 screenA433200Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14912_14944 : List CellEndpoint := [
  ⟨3464103,3757664⟩,
  ⟨3464065,3757630⟩,
  ⟨3464027,3757597⟩,
  ⟨3463989,3757563⟩,
  ⟨3463951,3757529⟩,
  ⟨3463913,3757496⟩,
  ⟨3463875,3757462⟩,
  ⟨3463837,3757429⟩,
  ⟨3463800,3757395⟩,
  ⟨3463762,3757362⟩,
  ⟨3463724,3757328⟩,
  ⟨3463686,3757295⟩,
  ⟨3463648,3757261⟩,
  ⟨3463610,3757227⟩,
  ⟨3463572,3757194⟩,
  ⟨3463534,3757160⟩,
  ⟨3463497,3757127⟩,
  ⟨3463459,3757093⟩,
  ⟨3463421,3757060⟩,
  ⟨3463383,3757026⟩,
  ⟨3463345,3756993⟩,
  ⟨3463307,3756959⟩,
  ⟨3463269,3756926⟩,
  ⟨3463232,3756892⟩,
  ⟨3463194,3756859⟩,
  ⟨3463156,3756825⟩,
  ⟨3463118,3756792⟩,
  ⟨3463080,3756758⟩,
  ⟨3463042,3756725⟩,
  ⟨3463004,3756691⟩,
  ⟨3462967,3756658⟩,
  ⟨3462929,3756624⟩
]

theorem screenA433200Block14912_14944 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14912 screenA433200Boundary14944 screenA433200Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14912 screenA433200Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14944_14976 : List CellEndpoint := [
  ⟨3462891,3756590⟩,
  ⟨3462853,3756557⟩,
  ⟨3462815,3756523⟩,
  ⟨3462777,3756490⟩,
  ⟨3462740,3756456⟩,
  ⟨3462702,3756423⟩,
  ⟨3462664,3756389⟩,
  ⟨3462626,3756356⟩,
  ⟨3462588,3756323⟩,
  ⟨3462551,3756289⟩,
  ⟨3462513,3756256⟩,
  ⟨3462475,3756222⟩,
  ⟨3462437,3756189⟩,
  ⟨3462399,3756155⟩,
  ⟨3462361,3756122⟩,
  ⟨3462324,3756088⟩,
  ⟨3462286,3756055⟩,
  ⟨3462248,3756021⟩,
  ⟨3462210,3755988⟩,
  ⟨3462172,3755954⟩,
  ⟨3462135,3755921⟩,
  ⟨3462097,3755887⟩,
  ⟨3462059,3755854⟩,
  ⟨3462021,3755820⟩,
  ⟨3461984,3755787⟩,
  ⟨3461946,3755753⟩,
  ⟨3461908,3755720⟩,
  ⟨3461870,3755687⟩,
  ⟨3461832,3755653⟩,
  ⟨3461795,3755620⟩,
  ⟨3461757,3755586⟩,
  ⟨3461719,3755553⟩
]

theorem screenA433200Block14944_14976 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14944 screenA433200Boundary14976 screenA433200Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14944 screenA433200Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14976_15008 : List CellEndpoint := [
  ⟨3461681,3755519⟩,
  ⟨3461644,3755486⟩,
  ⟨3461606,3755452⟩,
  ⟨3461568,3755419⟩,
  ⟨3461530,3755386⟩,
  ⟨3461492,3755352⟩,
  ⟨3461455,3755319⟩,
  ⟨3461417,3755285⟩,
  ⟨3461379,3755252⟩,
  ⟨3461341,3755218⟩,
  ⟨3461304,3755185⟩,
  ⟨3461266,3755151⟩,
  ⟨3461228,3755118⟩,
  ⟨3461190,3755085⟩,
  ⟨3461153,3755051⟩,
  ⟨3461115,3755018⟩,
  ⟨3461077,3754984⟩,
  ⟨3461039,3754951⟩,
  ⟨3461002,3754918⟩,
  ⟨3460964,3754884⟩,
  ⟨3460926,3754851⟩,
  ⟨3460888,3754817⟩,
  ⟨3460851,3754784⟩,
  ⟨3460813,3754751⟩,
  ⟨3460775,3754717⟩,
  ⟨3460738,3754684⟩,
  ⟨3460700,3754650⟩,
  ⟨3460662,3754617⟩,
  ⟨3460624,3754584⟩,
  ⟨3460587,3754550⟩,
  ⟨3460549,3754517⟩,
  ⟨3460511,3754483⟩
]

theorem screenA433200Block14976_15008 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14976 screenA433200Boundary15008 screenA433200Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14976 screenA433200Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15008_15040 : List CellEndpoint := [
  ⟨3460473,3754450⟩,
  ⟨3460436,3754417⟩,
  ⟨3460398,3754383⟩,
  ⟨3460360,3754350⟩,
  ⟨3460323,3754317⟩,
  ⟨3460285,3754283⟩,
  ⟨3460247,3754250⟩,
  ⟨3460209,3754216⟩,
  ⟨3460172,3754183⟩,
  ⟨3460134,3754150⟩,
  ⟨3460096,3754116⟩,
  ⟨3460059,3754083⟩,
  ⟨3460021,3754050⟩,
  ⟨3459983,3754016⟩,
  ⟨3459946,3753983⟩,
  ⟨3459908,3753950⟩,
  ⟨3459870,3753916⟩,
  ⟨3459833,3753883⟩,
  ⟨3459795,3753849⟩,
  ⟨3459757,3753816⟩,
  ⟨3459719,3753783⟩,
  ⟨3459682,3753749⟩,
  ⟨3459644,3753716⟩,
  ⟨3459606,3753683⟩,
  ⟨3459569,3753649⟩,
  ⟨3459531,3753616⟩,
  ⟨3459493,3753583⟩,
  ⟨3459456,3753549⟩,
  ⟨3459418,3753516⟩,
  ⟨3459380,3753483⟩,
  ⟨3459343,3753449⟩,
  ⟨3459305,3753416⟩
]

theorem screenA433200Block15008_15040 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15008 screenA433200Boundary15040 screenA433200Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15008 screenA433200Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15040_15072 : List CellEndpoint := [
  ⟨3459267,3753383⟩,
  ⟨3459230,3753350⟩,
  ⟨3459192,3753316⟩,
  ⟨3459155,3753283⟩,
  ⟨3459117,3753250⟩,
  ⟨3459079,3753216⟩,
  ⟨3459042,3753183⟩,
  ⟨3459004,3753150⟩,
  ⟨3458966,3753116⟩,
  ⟨3458929,3753083⟩,
  ⟨3458891,3753050⟩,
  ⟨3458853,3753016⟩,
  ⟨3458816,3752983⟩,
  ⟨3458778,3752950⟩,
  ⟨3458741,3752917⟩,
  ⟨3458703,3752883⟩,
  ⟨3458665,3752850⟩,
  ⟨3458628,3752817⟩,
  ⟨3458590,3752783⟩,
  ⟨3458552,3752750⟩,
  ⟨3458515,3752717⟩,
  ⟨3458477,3752684⟩,
  ⟨3458440,3752650⟩,
  ⟨3458402,3752617⟩,
  ⟨3458364,3752584⟩,
  ⟨3458327,3752550⟩,
  ⟨3458289,3752517⟩,
  ⟨3458252,3752484⟩,
  ⟨3458214,3752451⟩,
  ⟨3458176,3752417⟩,
  ⟨3458139,3752384⟩,
  ⟨3458101,3752351⟩
]

theorem screenA433200Block15040_15072 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15040 screenA433200Boundary15072 screenA433200Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15040 screenA433200Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15072_15104 : List CellEndpoint := [
  ⟨3458064,3752318⟩,
  ⟨3458026,3752284⟩,
  ⟨3457988,3752251⟩,
  ⟨3457951,3752218⟩,
  ⟨3457913,3752185⟩,
  ⟨3457876,3752151⟩,
  ⟨3457838,3752118⟩,
  ⟨3457800,3752085⟩,
  ⟨3457763,3752052⟩,
  ⟨3457725,3752018⟩,
  ⟨3457688,3751985⟩,
  ⟨3457650,3751952⟩,
  ⟨3457613,3751919⟩,
  ⟨3457575,3751885⟩,
  ⟨3457537,3751852⟩,
  ⟨3457500,3751819⟩,
  ⟨3457462,3751786⟩,
  ⟨3457425,3751753⟩,
  ⟨3457387,3751719⟩,
  ⟨3457350,3751686⟩,
  ⟨3457312,3751653⟩,
  ⟨3457275,3751620⟩,
  ⟨3457237,3751586⟩,
  ⟨3457200,3751553⟩,
  ⟨3457162,3751520⟩,
  ⟨3457124,3751487⟩,
  ⟨3457087,3751454⟩,
  ⟨3457049,3751420⟩,
  ⟨3457012,3751387⟩,
  ⟨3456974,3751354⟩,
  ⟨3456937,3751321⟩,
  ⟨3456899,3751288⟩
]

theorem screenA433200Block15072_15104 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15072 screenA433200Boundary15104 screenA433200Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15072 screenA433200Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15104_15136 : List CellEndpoint := [
  ⟨3456862,3751254⟩,
  ⟨3456824,3751221⟩,
  ⟨3456787,3751188⟩,
  ⟨3456749,3751155⟩,
  ⟨3456712,3751122⟩,
  ⟨3456674,3751088⟩,
  ⟨3456637,3751055⟩,
  ⟨3456599,3751022⟩,
  ⟨3456562,3750989⟩,
  ⟨3456524,3750956⟩,
  ⟨3456487,3750923⟩,
  ⟨3456449,3750889⟩,
  ⟨3456412,3750856⟩,
  ⟨3456374,3750823⟩,
  ⟨3456337,3750790⟩,
  ⟨3456299,3750757⟩,
  ⟨3456262,3750724⟩,
  ⟨3456224,3750690⟩,
  ⟨3456187,3750657⟩,
  ⟨3456149,3750624⟩,
  ⟨3456112,3750591⟩,
  ⟨3456074,3750558⟩,
  ⟨3456037,3750525⟩,
  ⟨3455999,3750491⟩,
  ⟨3455962,3750458⟩,
  ⟨3455924,3750425⟩,
  ⟨3455887,3750392⟩,
  ⟨3455849,3750359⟩,
  ⟨3455812,3750326⟩,
  ⟨3455774,3750293⟩,
  ⟨3455737,3750259⟩,
  ⟨3455699,3750226⟩
]

theorem screenA433200Block15104_15136 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15104 screenA433200Boundary15136 screenA433200Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15104 screenA433200Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15136_15168 : List CellEndpoint := [
  ⟨3455662,3750193⟩,
  ⟨3455624,3750160⟩,
  ⟨3455587,3750127⟩,
  ⟨3455549,3750094⟩,
  ⟨3455512,3750061⟩,
  ⟨3455474,3750028⟩,
  ⟨3455437,3749994⟩,
  ⟨3455400,3749961⟩,
  ⟨3455362,3749928⟩,
  ⟨3455325,3749895⟩,
  ⟨3455287,3749862⟩,
  ⟨3455250,3749829⟩,
  ⟨3455212,3749796⟩,
  ⟨3455175,3749763⟩,
  ⟨3455137,3749729⟩,
  ⟨3455100,3749696⟩,
  ⟨3455062,3749663⟩,
  ⟨3455025,3749630⟩,
  ⟨3454988,3749597⟩,
  ⟨3454950,3749564⟩,
  ⟨3454913,3749531⟩,
  ⟨3454875,3749498⟩,
  ⟨3454838,3749465⟩,
  ⟨3454800,3749432⟩,
  ⟨3454763,3749399⟩,
  ⟨3454726,3749365⟩,
  ⟨3454688,3749332⟩,
  ⟨3454651,3749299⟩,
  ⟨3454613,3749266⟩,
  ⟨3454576,3749233⟩,
  ⟨3454538,3749200⟩,
  ⟨3454501,3749167⟩
]

theorem screenA433200Block15136_15168 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15136 screenA433200Boundary15168 screenA433200Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15136 screenA433200Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15168_15200 : List CellEndpoint := [
  ⟨3454464,3749134⟩,
  ⟨3454426,3749101⟩,
  ⟨3454389,3749068⟩,
  ⟨3454351,3749035⟩,
  ⟨3454314,3749002⟩,
  ⟨3454277,3748969⟩,
  ⟨3454239,3748935⟩,
  ⟨3454202,3748902⟩,
  ⟨3454164,3748869⟩,
  ⟨3454127,3748836⟩,
  ⟨3454090,3748803⟩,
  ⟨3454052,3748770⟩,
  ⟨3454015,3748737⟩,
  ⟨3453978,3748704⟩,
  ⟨3453940,3748671⟩,
  ⟨3453903,3748638⟩,
  ⟨3453865,3748605⟩,
  ⟨3453828,3748572⟩,
  ⟨3453791,3748539⟩,
  ⟨3453753,3748506⟩,
  ⟨3453716,3748473⟩,
  ⟨3453678,3748440⟩,
  ⟨3453641,3748407⟩,
  ⟨3453604,3748374⟩,
  ⟨3453566,3748341⟩,
  ⟨3453529,3748308⟩,
  ⟨3453492,3748275⟩,
  ⟨3453454,3748242⟩,
  ⟨3453417,3748209⟩,
  ⟨3453380,3748176⟩,
  ⟨3453342,3748143⟩,
  ⟨3453305,3748110⟩
]

theorem screenA433200Block15168_15200 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15168 screenA433200Boundary15200 screenA433200Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15168 screenA433200Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15200_15232 : List CellEndpoint := [
  ⟨3453268,3748077⟩,
  ⟨3453230,3748044⟩,
  ⟨3453193,3748011⟩,
  ⟨3453156,3747978⟩,
  ⟨3453118,3747945⟩,
  ⟨3453081,3747912⟩,
  ⟨3453044,3747879⟩,
  ⟨3453006,3747846⟩,
  ⟨3452969,3747813⟩,
  ⟨3452932,3747780⟩,
  ⟨3452894,3747747⟩,
  ⟨3452857,3747714⟩,
  ⟨3452820,3747681⟩,
  ⟨3452782,3747648⟩,
  ⟨3452745,3747615⟩,
  ⟨3452708,3747582⟩,
  ⟨3452670,3747549⟩,
  ⟨3452633,3747516⟩,
  ⟨3452596,3747483⟩,
  ⟨3452558,3747450⟩,
  ⟨3452521,3747417⟩,
  ⟨3452484,3747384⟩,
  ⟨3452446,3747351⟩,
  ⟨3452409,3747318⟩,
  ⟨3452372,3747285⟩,
  ⟨3452334,3747252⟩,
  ⟨3452297,3747219⟩,
  ⟨3452260,3747186⟩,
  ⟨3452223,3747153⟩,
  ⟨3452185,3747120⟩,
  ⟨3452148,3747087⟩,
  ⟨3452111,3747054⟩
]

theorem screenA433200Block15200_15232 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15200 screenA433200Boundary15232 screenA433200Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15200 screenA433200Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15232_15264 : List CellEndpoint := [
  ⟨3452073,3747021⟩,
  ⟨3452036,3746988⟩,
  ⟨3451999,3746955⟩,
  ⟨3451962,3746922⟩,
  ⟨3451924,3746889⟩,
  ⟨3451887,3746857⟩,
  ⟨3451850,3746824⟩,
  ⟨3451812,3746791⟩,
  ⟨3451775,3746758⟩,
  ⟨3451738,3746725⟩,
  ⟨3451701,3746692⟩,
  ⟨3451663,3746659⟩,
  ⟨3451626,3746626⟩,
  ⟨3451589,3746593⟩,
  ⟨3451552,3746560⟩,
  ⟨3451514,3746527⟩,
  ⟨3451477,3746494⟩,
  ⟨3451440,3746461⟩,
  ⟨3451403,3746428⟩,
  ⟨3451365,3746396⟩,
  ⟨3451328,3746363⟩,
  ⟨3451291,3746330⟩,
  ⟨3451254,3746297⟩,
  ⟨3451216,3746264⟩,
  ⟨3451179,3746231⟩,
  ⟨3451142,3746198⟩,
  ⟨3451105,3746165⟩,
  ⟨3451067,3746132⟩,
  ⟨3451030,3746099⟩,
  ⟨3450993,3746067⟩,
  ⟨3450956,3746034⟩,
  ⟨3450918,3746001⟩
]

theorem screenA433200Block15232_15264 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15232 screenA433200Boundary15264 screenA433200Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15232 screenA433200Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15264_15296 : List CellEndpoint := [
  ⟨3450881,3745968⟩,
  ⟨3450844,3745935⟩,
  ⟨3450807,3745902⟩,
  ⟨3450770,3745869⟩,
  ⟨3450732,3745836⟩,
  ⟨3450695,3745803⟩,
  ⟨3450658,3745771⟩,
  ⟨3450621,3745738⟩,
  ⟨3450583,3745705⟩,
  ⟨3450546,3745672⟩,
  ⟨3450509,3745639⟩,
  ⟨3450472,3745606⟩,
  ⟨3450435,3745573⟩,
  ⟨3450397,3745540⟩,
  ⟨3450360,3745508⟩,
  ⟨3450323,3745475⟩,
  ⟨3450286,3745442⟩,
  ⟨3450249,3745409⟩,
  ⟨3450211,3745376⟩,
  ⟨3450174,3745343⟩,
  ⟨3450137,3745310⟩,
  ⟨3450100,3745278⟩,
  ⟨3450063,3745245⟩,
  ⟨3450025,3745212⟩,
  ⟨3449988,3745179⟩,
  ⟨3449951,3745146⟩,
  ⟨3449914,3745113⟩,
  ⟨3449877,3745081⟩,
  ⟨3449839,3745048⟩,
  ⟨3449802,3745015⟩,
  ⟨3449765,3744982⟩,
  ⟨3449728,3744949⟩
]

theorem screenA433200Block15264_15296 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15264 screenA433200Boundary15296 screenA433200Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15264 screenA433200Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15296_15328 : List CellEndpoint := [
  ⟨3449691,3744916⟩,
  ⟨3449654,3744884⟩,
  ⟨3449616,3744851⟩,
  ⟨3449579,3744818⟩,
  ⟨3449542,3744785⟩,
  ⟨3449505,3744752⟩,
  ⟨3449468,3744719⟩,
  ⟨3449431,3744687⟩,
  ⟨3449393,3744654⟩,
  ⟨3449356,3744621⟩,
  ⟨3449319,3744588⟩,
  ⟨3449282,3744555⟩,
  ⟨3449245,3744523⟩,
  ⟨3449208,3744490⟩,
  ⟨3449171,3744457⟩,
  ⟨3449133,3744424⟩,
  ⟨3449096,3744391⟩,
  ⟨3449059,3744359⟩,
  ⟨3449022,3744326⟩,
  ⟨3448985,3744293⟩,
  ⟨3448948,3744260⟩,
  ⟨3448911,3744227⟩,
  ⟨3448873,3744195⟩,
  ⟨3448836,3744162⟩,
  ⟨3448799,3744129⟩,
  ⟨3448762,3744096⟩,
  ⟨3448725,3744064⟩,
  ⟨3448688,3744031⟩,
  ⟨3448651,3743998⟩,
  ⟨3448614,3743965⟩,
  ⟨3448576,3743932⟩,
  ⟨3448539,3743900⟩
]

theorem screenA433200Block15296_15328 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15296 screenA433200Boundary15328 screenA433200Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15296 screenA433200Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows15328_15360 : List CellEndpoint := [
  ⟨3448502,3743867⟩,
  ⟨3448465,3743834⟩,
  ⟨3448428,3743801⟩,
  ⟨3448391,3743769⟩,
  ⟨3448354,3743736⟩,
  ⟨3448317,3743703⟩,
  ⟨3448280,3743670⟩,
  ⟨3448243,3743638⟩,
  ⟨3448205,3743605⟩,
  ⟨3448168,3743572⟩,
  ⟨3448131,3743539⟩,
  ⟨3448094,3743507⟩,
  ⟨3448057,3743474⟩,
  ⟨3448020,3743441⟩,
  ⟨3447983,3743408⟩,
  ⟨3447946,3743376⟩,
  ⟨3447909,3743343⟩,
  ⟨3447872,3743310⟩,
  ⟨3447835,3743277⟩,
  ⟨3447798,3743245⟩,
  ⟨3447760,3743212⟩,
  ⟨3447723,3743179⟩,
  ⟨3447686,3743146⟩,
  ⟨3447649,3743114⟩,
  ⟨3447612,3743081⟩,
  ⟨3447575,3743048⟩,
  ⟨3447538,3743016⟩,
  ⟨3447501,3742983⟩,
  ⟨3447464,3742950⟩,
  ⟨3447427,3742917⟩,
  ⟨3447390,3742885⟩,
  ⟨3447353,3742852⟩
]

theorem screenA433200Block15328_15360 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15328 screenA433200Boundary15360 screenA433200Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 15328 screenA433200Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14848_14912 : List CellEndpoint := screenA433200Rows14848_14880++screenA433200Rows14880_14912
theorem screenA433200Block14848_14912 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14848 screenA433200Boundary14912 screenA433200Rows14848_14912 :=
  screenA433200Block14848_14880.append screenA433200Block14880_14912

def screenA433200Rows14912_14976 : List CellEndpoint := screenA433200Rows14912_14944++screenA433200Rows14944_14976
theorem screenA433200Block14912_14976 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14912 screenA433200Boundary14976 screenA433200Rows14912_14976 :=
  screenA433200Block14912_14944.append screenA433200Block14944_14976

def screenA433200Rows14848_14976 : List CellEndpoint := screenA433200Rows14848_14912++screenA433200Rows14912_14976
theorem screenA433200Block14848_14976 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14848 screenA433200Boundary14976 screenA433200Rows14848_14976 :=
  screenA433200Block14848_14912.append screenA433200Block14912_14976

def screenA433200Rows14976_15040 : List CellEndpoint := screenA433200Rows14976_15008++screenA433200Rows15008_15040
theorem screenA433200Block14976_15040 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14976 screenA433200Boundary15040 screenA433200Rows14976_15040 :=
  screenA433200Block14976_15008.append screenA433200Block15008_15040

def screenA433200Rows15040_15104 : List CellEndpoint := screenA433200Rows15040_15072++screenA433200Rows15072_15104
theorem screenA433200Block15040_15104 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15040 screenA433200Boundary15104 screenA433200Rows15040_15104 :=
  screenA433200Block15040_15072.append screenA433200Block15072_15104

def screenA433200Rows14976_15104 : List CellEndpoint := screenA433200Rows14976_15040++screenA433200Rows15040_15104
theorem screenA433200Block14976_15104 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14976 screenA433200Boundary15104 screenA433200Rows14976_15104 :=
  screenA433200Block14976_15040.append screenA433200Block15040_15104

def screenA433200Rows14848_15104 : List CellEndpoint := screenA433200Rows14848_14976++screenA433200Rows14976_15104
theorem screenA433200Block14848_15104 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14848 screenA433200Boundary15104 screenA433200Rows14848_15104 :=
  screenA433200Block14848_14976.append screenA433200Block14976_15104

def screenA433200Rows15104_15168 : List CellEndpoint := screenA433200Rows15104_15136++screenA433200Rows15136_15168
theorem screenA433200Block15104_15168 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15104 screenA433200Boundary15168 screenA433200Rows15104_15168 :=
  screenA433200Block15104_15136.append screenA433200Block15136_15168

def screenA433200Rows15168_15232 : List CellEndpoint := screenA433200Rows15168_15200++screenA433200Rows15200_15232
theorem screenA433200Block15168_15232 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15168 screenA433200Boundary15232 screenA433200Rows15168_15232 :=
  screenA433200Block15168_15200.append screenA433200Block15200_15232

def screenA433200Rows15104_15232 : List CellEndpoint := screenA433200Rows15104_15168++screenA433200Rows15168_15232
theorem screenA433200Block15104_15232 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15104 screenA433200Boundary15232 screenA433200Rows15104_15232 :=
  screenA433200Block15104_15168.append screenA433200Block15168_15232

def screenA433200Rows15232_15296 : List CellEndpoint := screenA433200Rows15232_15264++screenA433200Rows15264_15296
theorem screenA433200Block15232_15296 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15232 screenA433200Boundary15296 screenA433200Rows15232_15296 :=
  screenA433200Block15232_15264.append screenA433200Block15264_15296

def screenA433200Rows15296_15360 : List CellEndpoint := screenA433200Rows15296_15328++screenA433200Rows15328_15360
theorem screenA433200Block15296_15360 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15296 screenA433200Boundary15360 screenA433200Rows15296_15360 :=
  screenA433200Block15296_15328.append screenA433200Block15328_15360

def screenA433200Rows15232_15360 : List CellEndpoint := screenA433200Rows15232_15296++screenA433200Rows15296_15360
theorem screenA433200Block15232_15360 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15232 screenA433200Boundary15360 screenA433200Rows15232_15360 :=
  screenA433200Block15232_15296.append screenA433200Block15296_15360

def screenA433200Rows15104_15360 : List CellEndpoint := screenA433200Rows15104_15232++screenA433200Rows15232_15360
theorem screenA433200Block15104_15360 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15104 screenA433200Boundary15360 screenA433200Rows15104_15360 :=
  screenA433200Block15104_15232.append screenA433200Block15232_15360

def screenA433200Rows14848_15360 : List CellEndpoint := screenA433200Rows14848_15104++screenA433200Rows15104_15360
theorem screenA433200Block14848_15360 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14848 screenA433200Boundary15360 screenA433200Rows14848_15360 :=
  screenA433200Block14848_15104.append screenA433200Block15104_15360

end V8.RealModel.ScreenGrid
