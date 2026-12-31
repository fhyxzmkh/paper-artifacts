import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows08192_08224 : List CellEndpoint := [
  ⟨3570337,3849407⟩,
  ⟨3570273,3849347⟩,
  ⟨3570208,3849287⟩,
  ⟨3570144,3849228⟩,
  ⟨3570079,3849168⟩,
  ⟨3570015,3849108⟩,
  ⟨3569950,3849048⟩,
  ⟨3569886,3848989⟩,
  ⟨3569821,3848929⟩,
  ⟨3569757,3848869⟩,
  ⟨3569692,3848809⟩,
  ⟨3569628,3848750⟩,
  ⟨3569563,3848690⟩,
  ⟨3569499,3848630⟩,
  ⟨3569435,3848570⟩,
  ⟨3569370,3848511⟩,
  ⟨3569306,3848451⟩,
  ⟨3569241,3848391⟩,
  ⟨3569177,3848332⟩,
  ⟨3569112,3848272⟩,
  ⟨3569048,3848212⟩,
  ⟨3568984,3848153⟩,
  ⟨3568919,3848093⟩,
  ⟨3568855,3848033⟩,
  ⟨3568790,3847974⟩,
  ⟨3568726,3847914⟩,
  ⟨3568662,3847854⟩,
  ⟨3568597,3847795⟩,
  ⟨3568533,3847735⟩,
  ⟨3568469,3847675⟩,
  ⟨3568404,3847616⟩,
  ⟨3568340,3847556⟩
]

theorem screenA198400Block08192_08224 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08192 screenA198400Boundary08224 screenA198400Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8192 screenA198400Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08224_08256 : List CellEndpoint := [
  ⟨3568276,3847497⟩,
  ⟨3568211,3847437⟩,
  ⟨3568147,3847377⟩,
  ⟨3568083,3847318⟩,
  ⟨3568018,3847258⟩,
  ⟨3567954,3847199⟩,
  ⟨3567890,3847139⟩,
  ⟨3567825,3847079⟩,
  ⟨3567761,3847020⟩,
  ⟨3567697,3846960⟩,
  ⟨3567633,3846901⟩,
  ⟨3567568,3846841⟩,
  ⟨3567504,3846782⟩,
  ⟨3567440,3846722⟩,
  ⟨3567376,3846663⟩,
  ⟨3567311,3846603⟩,
  ⟨3567247,3846544⟩,
  ⟨3567183,3846484⟩,
  ⟨3567119,3846425⟩,
  ⟨3567054,3846365⟩,
  ⟨3566990,3846306⟩,
  ⟨3566926,3846246⟩,
  ⟨3566862,3846187⟩,
  ⟨3566798,3846127⟩,
  ⟨3566734,3846068⟩,
  ⟨3566669,3846009⟩,
  ⟨3566605,3845949⟩,
  ⟨3566541,3845890⟩,
  ⟨3566477,3845830⟩,
  ⟨3566413,3845771⟩,
  ⟨3566349,3845711⟩,
  ⟨3566285,3845652⟩
]

theorem screenA198400Block08224_08256 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08224 screenA198400Boundary08256 screenA198400Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8224 screenA198400Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08256_08288 : List CellEndpoint := [
  ⟨3566220,3845593⟩,
  ⟨3566156,3845533⟩,
  ⟨3566092,3845474⟩,
  ⟨3566028,3845414⟩,
  ⟨3565964,3845355⟩,
  ⟨3565900,3845296⟩,
  ⟨3565836,3845236⟩,
  ⟨3565772,3845177⟩,
  ⟨3565708,3845118⟩,
  ⟨3565644,3845058⟩,
  ⟨3565579,3844999⟩,
  ⟨3565515,3844940⟩,
  ⟨3565451,3844880⟩,
  ⟨3565387,3844821⟩,
  ⟨3565323,3844762⟩,
  ⟨3565259,3844702⟩,
  ⟨3565195,3844643⟩,
  ⟨3565131,3844584⟩,
  ⟨3565067,3844525⟩,
  ⟨3565003,3844465⟩,
  ⟨3564939,3844406⟩,
  ⟨3564875,3844347⟩,
  ⟨3564811,3844287⟩,
  ⟨3564747,3844228⟩,
  ⟨3564683,3844169⟩,
  ⟨3564619,3844110⟩,
  ⟨3564555,3844051⟩,
  ⟨3564491,3843991⟩,
  ⟨3564428,3843932⟩,
  ⟨3564364,3843873⟩,
  ⟨3564300,3843814⟩,
  ⟨3564236,3843754⟩
]

theorem screenA198400Block08256_08288 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08256 screenA198400Boundary08288 screenA198400Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8256 screenA198400Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08288_08320 : List CellEndpoint := [
  ⟨3564172,3843695⟩,
  ⟨3564108,3843636⟩,
  ⟨3564044,3843577⟩,
  ⟨3563980,3843518⟩,
  ⟨3563916,3843459⟩,
  ⟨3563852,3843399⟩,
  ⟨3563788,3843340⟩,
  ⟨3563725,3843281⟩,
  ⟨3563661,3843222⟩,
  ⟨3563597,3843163⟩,
  ⟨3563533,3843104⟩,
  ⟨3563469,3843045⟩,
  ⟨3563405,3842985⟩,
  ⟨3563341,3842926⟩,
  ⟨3563278,3842867⟩,
  ⟨3563214,3842808⟩,
  ⟨3563150,3842749⟩,
  ⟨3563086,3842690⟩,
  ⟨3563022,3842631⟩,
  ⟨3562958,3842572⟩,
  ⟨3562895,3842513⟩,
  ⟨3562831,3842454⟩,
  ⟨3562767,3842395⟩,
  ⟨3562703,3842336⟩,
  ⟨3562640,3842276⟩,
  ⟨3562576,3842217⟩,
  ⟨3562512,3842158⟩,
  ⟨3562448,3842099⟩,
  ⟨3562385,3842040⟩,
  ⟨3562321,3841981⟩,
  ⟨3562257,3841922⟩,
  ⟨3562193,3841863⟩
]

theorem screenA198400Block08288_08320 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08288 screenA198400Boundary08320 screenA198400Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8288 screenA198400Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08320_08352 : List CellEndpoint := [
  ⟨3562130,3841804⟩,
  ⟨3562066,3841745⟩,
  ⟨3562002,3841686⟩,
  ⟨3561939,3841627⟩,
  ⟨3561875,3841568⟩,
  ⟨3561811,3841510⟩,
  ⟨3561748,3841451⟩,
  ⟨3561684,3841392⟩,
  ⟨3561620,3841333⟩,
  ⟨3561557,3841274⟩,
  ⟨3561493,3841215⟩,
  ⟨3561429,3841156⟩,
  ⟨3561366,3841097⟩,
  ⟨3561302,3841038⟩,
  ⟨3561238,3840979⟩,
  ⟨3561175,3840920⟩,
  ⟨3561111,3840861⟩,
  ⟨3561047,3840802⟩,
  ⟨3560984,3840744⟩,
  ⟨3560920,3840685⟩,
  ⟨3560857,3840626⟩,
  ⟨3560793,3840567⟩,
  ⟨3560729,3840508⟩,
  ⟨3560666,3840449⟩,
  ⟨3560602,3840390⟩,
  ⟨3560539,3840332⟩,
  ⟨3560475,3840273⟩,
  ⟨3560412,3840214⟩,
  ⟨3560348,3840155⟩,
  ⟨3560285,3840096⟩,
  ⟨3560221,3840037⟩,
  ⟨3560158,3839979⟩
]

theorem screenA198400Block08320_08352 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08320 screenA198400Boundary08352 screenA198400Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8320 screenA198400Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08352_08384 : List CellEndpoint := [
  ⟨3560094,3839920⟩,
  ⟨3560031,3839861⟩,
  ⟨3559967,3839802⟩,
  ⟨3559904,3839744⟩,
  ⟨3559840,3839685⟩,
  ⟨3559777,3839626⟩,
  ⟨3559713,3839567⟩,
  ⟨3559650,3839509⟩,
  ⟨3559586,3839450⟩,
  ⟨3559523,3839391⟩,
  ⟨3559459,3839332⟩,
  ⟨3559396,3839274⟩,
  ⟨3559332,3839215⟩,
  ⟨3559269,3839156⟩,
  ⟨3559205,3839097⟩,
  ⟨3559142,3839039⟩,
  ⟨3559079,3838980⟩,
  ⟨3559015,3838921⟩,
  ⟨3558952,3838863⟩,
  ⟨3558888,3838804⟩,
  ⟨3558825,3838745⟩,
  ⟨3558762,3838687⟩,
  ⟨3558698,3838628⟩,
  ⟨3558635,3838569⟩,
  ⟨3558572,3838511⟩,
  ⟨3558508,3838452⟩,
  ⟨3558445,3838393⟩,
  ⟨3558381,3838335⟩,
  ⟨3558318,3838276⟩,
  ⟨3558255,3838218⟩,
  ⟨3558191,3838159⟩,
  ⟨3558128,3838100⟩
]

theorem screenA198400Block08352_08384 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08352 screenA198400Boundary08384 screenA198400Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8352 screenA198400Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08384_08416 : List CellEndpoint := [
  ⟨3558065,3838042⟩,
  ⟨3558002,3837983⟩,
  ⟨3557938,3837925⟩,
  ⟨3557875,3837866⟩,
  ⟨3557812,3837808⟩,
  ⟨3557748,3837749⟩,
  ⟨3557685,3837690⟩,
  ⟨3557622,3837632⟩,
  ⟨3557559,3837573⟩,
  ⟨3557495,3837515⟩,
  ⟨3557432,3837456⟩,
  ⟨3557369,3837398⟩,
  ⟨3557306,3837339⟩,
  ⟨3557242,3837281⟩,
  ⟨3557179,3837222⟩,
  ⟨3557116,3837164⟩,
  ⟨3557053,3837105⟩,
  ⟨3556989,3837047⟩,
  ⟨3556926,3836988⟩,
  ⟨3556863,3836930⟩,
  ⟨3556800,3836871⟩,
  ⟨3556737,3836813⟩,
  ⟨3556673,3836754⟩,
  ⟨3556610,3836696⟩,
  ⟨3556547,3836637⟩,
  ⟨3556484,3836579⟩,
  ⟨3556421,3836521⟩,
  ⟨3556358,3836462⟩,
  ⟨3556295,3836404⟩,
  ⟨3556231,3836345⟩,
  ⟨3556168,3836287⟩,
  ⟨3556105,3836228⟩
]

theorem screenA198400Block08384_08416 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08384 screenA198400Boundary08416 screenA198400Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8384 screenA198400Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08416_08448 : List CellEndpoint := [
  ⟨3556042,3836170⟩,
  ⟨3555979,3836112⟩,
  ⟨3555916,3836053⟩,
  ⟨3555853,3835995⟩,
  ⟨3555790,3835937⟩,
  ⟨3555726,3835878⟩,
  ⟨3555663,3835820⟩,
  ⟨3555600,3835761⟩,
  ⟨3555537,3835703⟩,
  ⟨3555474,3835645⟩,
  ⟨3555411,3835586⟩,
  ⟨3555348,3835528⟩,
  ⟨3555285,3835470⟩,
  ⟨3555222,3835411⟩,
  ⟨3555159,3835353⟩,
  ⟨3555096,3835295⟩,
  ⟨3555033,3835237⟩,
  ⟨3554970,3835178⟩,
  ⟨3554907,3835120⟩,
  ⟨3554844,3835062⟩,
  ⟨3554781,3835003⟩,
  ⟨3554718,3834945⟩,
  ⟨3554655,3834887⟩,
  ⟨3554592,3834829⟩,
  ⟨3554529,3834770⟩,
  ⟨3554466,3834712⟩,
  ⟨3554403,3834654⟩,
  ⟨3554340,3834596⟩,
  ⟨3554277,3834537⟩,
  ⟨3554214,3834479⟩,
  ⟨3554151,3834421⟩,
  ⟨3554088,3834363⟩
]

theorem screenA198400Block08416_08448 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08416 screenA198400Boundary08448 screenA198400Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8416 screenA198400Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08448_08480 : List CellEndpoint := [
  ⟨3554025,3834305⟩,
  ⟨3553963,3834246⟩,
  ⟨3553900,3834188⟩,
  ⟨3553837,3834130⟩,
  ⟨3553774,3834072⟩,
  ⟨3553711,3834014⟩,
  ⟨3553648,3833956⟩,
  ⟨3553585,3833897⟩,
  ⟨3553522,3833839⟩,
  ⟨3553459,3833781⟩,
  ⟨3553397,3833723⟩,
  ⟨3553334,3833665⟩,
  ⟨3553271,3833607⟩,
  ⟨3553208,3833549⟩,
  ⟨3553145,3833490⟩,
  ⟨3553082,3833432⟩,
  ⟨3553020,3833374⟩,
  ⟨3552957,3833316⟩,
  ⟨3552894,3833258⟩,
  ⟨3552831,3833200⟩,
  ⟨3552768,3833142⟩,
  ⟨3552706,3833084⟩,
  ⟨3552643,3833026⟩,
  ⟨3552580,3832968⟩,
  ⟨3552517,3832910⟩,
  ⟨3552454,3832852⟩,
  ⟨3552392,3832794⟩,
  ⟨3552329,3832735⟩,
  ⟨3552266,3832677⟩,
  ⟨3552203,3832619⟩,
  ⟨3552141,3832561⟩,
  ⟨3552078,3832503⟩
]

theorem screenA198400Block08448_08480 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08448 screenA198400Boundary08480 screenA198400Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8448 screenA198400Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08480_08512 : List CellEndpoint := [
  ⟨3552015,3832445⟩,
  ⟨3551953,3832387⟩,
  ⟨3551890,3832329⟩,
  ⟨3551827,3832271⟩,
  ⟨3551764,3832213⟩,
  ⟨3551702,3832155⟩,
  ⟨3551639,3832097⟩,
  ⟨3551576,3832040⟩,
  ⟨3551514,3831982⟩,
  ⟨3551451,3831924⟩,
  ⟨3551388,3831866⟩,
  ⟨3551326,3831808⟩,
  ⟨3551263,3831750⟩,
  ⟨3551200,3831692⟩,
  ⟨3551138,3831634⟩,
  ⟨3551075,3831576⟩,
  ⟨3551013,3831518⟩,
  ⟨3550950,3831460⟩,
  ⟨3550887,3831402⟩,
  ⟨3550825,3831344⟩,
  ⟨3550762,3831287⟩,
  ⟨3550699,3831229⟩,
  ⟨3550637,3831171⟩,
  ⟨3550574,3831113⟩,
  ⟨3550512,3831055⟩,
  ⟨3550449,3830997⟩,
  ⟨3550387,3830939⟩,
  ⟨3550324,3830882⟩,
  ⟨3550261,3830824⟩,
  ⟨3550199,3830766⟩,
  ⟨3550136,3830708⟩,
  ⟨3550074,3830650⟩
]

theorem screenA198400Block08480_08512 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08480 screenA198400Boundary08512 screenA198400Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8480 screenA198400Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08512_08544 : List CellEndpoint := [
  ⟨3550011,3830592⟩,
  ⟨3549949,3830535⟩,
  ⟨3549886,3830477⟩,
  ⟨3549824,3830419⟩,
  ⟨3549761,3830361⟩,
  ⟨3549699,3830303⟩,
  ⟨3549636,3830246⟩,
  ⟨3549574,3830188⟩,
  ⟨3549511,3830130⟩,
  ⟨3549449,3830072⟩,
  ⟨3549386,3830015⟩,
  ⟨3549324,3829957⟩,
  ⟨3549261,3829899⟩,
  ⟨3549199,3829841⟩,
  ⟨3549136,3829784⟩,
  ⟨3549074,3829726⟩,
  ⟨3549012,3829668⟩,
  ⟨3548949,3829610⟩,
  ⟨3548887,3829553⟩,
  ⟨3548824,3829495⟩,
  ⟨3548762,3829437⟩,
  ⟨3548699,3829380⟩,
  ⟨3548637,3829322⟩,
  ⟨3548575,3829264⟩,
  ⟨3548512,3829207⟩,
  ⟨3548450,3829149⟩,
  ⟨3548388,3829091⟩,
  ⟨3548325,3829034⟩,
  ⟨3548263,3828976⟩,
  ⟨3548200,3828918⟩,
  ⟨3548138,3828861⟩,
  ⟨3548076,3828803⟩
]

theorem screenA198400Block08512_08544 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08512 screenA198400Boundary08544 screenA198400Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8512 screenA198400Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08544_08576 : List CellEndpoint := [
  ⟨3548013,3828746⟩,
  ⟨3547951,3828688⟩,
  ⟨3547889,3828630⟩,
  ⟨3547826,3828573⟩,
  ⟨3547764,3828515⟩,
  ⟨3547702,3828458⟩,
  ⟨3547639,3828400⟩,
  ⟨3547577,3828342⟩,
  ⟨3547515,3828285⟩,
  ⟨3547453,3828227⟩,
  ⟨3547390,3828170⟩,
  ⟨3547328,3828112⟩,
  ⟨3547266,3828055⟩,
  ⟨3547203,3827997⟩,
  ⟨3547141,3827939⟩,
  ⟨3547079,3827882⟩,
  ⟨3547017,3827824⟩,
  ⟨3546954,3827767⟩,
  ⟨3546892,3827709⟩,
  ⟨3546830,3827652⟩,
  ⟨3546768,3827594⟩,
  ⟨3546706,3827537⟩,
  ⟨3546643,3827479⟩,
  ⟨3546581,3827422⟩,
  ⟨3546519,3827364⟩,
  ⟨3546457,3827307⟩,
  ⟨3546395,3827249⟩,
  ⟨3546332,3827192⟩,
  ⟨3546270,3827135⟩,
  ⟨3546208,3827077⟩,
  ⟨3546146,3827020⟩,
  ⟨3546084,3826962⟩
]

theorem screenA198400Block08544_08576 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08544 screenA198400Boundary08576 screenA198400Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8544 screenA198400Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08576_08608 : List CellEndpoint := [
  ⟨3546022,3826905⟩,
  ⟨3545959,3826847⟩,
  ⟨3545897,3826790⟩,
  ⟨3545835,3826733⟩,
  ⟨3545773,3826675⟩,
  ⟨3545711,3826618⟩,
  ⟨3545649,3826560⟩,
  ⟨3545587,3826503⟩,
  ⟨3545525,3826446⟩,
  ⟨3545463,3826388⟩,
  ⟨3545401,3826331⟩,
  ⟨3545338,3826273⟩,
  ⟨3545276,3826216⟩,
  ⟨3545214,3826159⟩,
  ⟨3545152,3826101⟩,
  ⟨3545090,3826044⟩,
  ⟨3545028,3825987⟩,
  ⟨3544966,3825929⟩,
  ⟨3544904,3825872⟩,
  ⟨3544842,3825815⟩,
  ⟨3544780,3825757⟩,
  ⟨3544718,3825700⟩,
  ⟨3544656,3825643⟩,
  ⟨3544594,3825585⟩,
  ⟨3544532,3825528⟩,
  ⟨3544470,3825471⟩,
  ⟨3544408,3825414⟩,
  ⟨3544346,3825356⟩,
  ⟨3544284,3825299⟩,
  ⟨3544222,3825242⟩,
  ⟨3544160,3825185⟩,
  ⟨3544098,3825127⟩
]

theorem screenA198400Block08576_08608 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08576 screenA198400Boundary08608 screenA198400Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8576 screenA198400Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08608_08640 : List CellEndpoint := [
  ⟨3544036,3825070⟩,
  ⟨3543974,3825013⟩,
  ⟨3543912,3824956⟩,
  ⟨3543850,3824898⟩,
  ⟨3543788,3824841⟩,
  ⟨3543726,3824784⟩,
  ⟨3543664,3824727⟩,
  ⟨3543602,3824670⟩,
  ⟨3543541,3824612⟩,
  ⟨3543479,3824555⟩,
  ⟨3543417,3824498⟩,
  ⟨3543355,3824441⟩,
  ⟨3543293,3824384⟩,
  ⟨3543231,3824326⟩,
  ⟨3543169,3824269⟩,
  ⟨3543107,3824212⟩,
  ⟨3543045,3824155⟩,
  ⟨3542984,3824098⟩,
  ⟨3542922,3824041⟩,
  ⟨3542860,3823984⟩,
  ⟨3542798,3823926⟩,
  ⟨3542736,3823869⟩,
  ⟨3542674,3823812⟩,
  ⟨3542613,3823755⟩,
  ⟨3542551,3823698⟩,
  ⟨3542489,3823641⟩,
  ⟨3542427,3823584⟩,
  ⟨3542365,3823527⟩,
  ⟨3542304,3823470⟩,
  ⟨3542242,3823413⟩,
  ⟨3542180,3823356⟩,
  ⟨3542118,3823298⟩
]

theorem screenA198400Block08608_08640 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08608 screenA198400Boundary08640 screenA198400Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8608 screenA198400Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08640_08672 : List CellEndpoint := [
  ⟨3542056,3823241⟩,
  ⟨3541995,3823184⟩,
  ⟨3541933,3823127⟩,
  ⟨3541871,3823070⟩,
  ⟨3541809,3823013⟩,
  ⟨3541748,3822956⟩,
  ⟨3541686,3822899⟩,
  ⟨3541624,3822842⟩,
  ⟨3541562,3822785⟩,
  ⟨3541501,3822728⟩,
  ⟨3541439,3822671⟩,
  ⟨3541377,3822614⟩,
  ⟨3541316,3822557⟩,
  ⟨3541254,3822500⟩,
  ⟨3541192,3822443⟩,
  ⟨3541131,3822386⟩,
  ⟨3541069,3822329⟩,
  ⟨3541007,3822272⟩,
  ⟨3540946,3822215⟩,
  ⟨3540884,3822159⟩,
  ⟨3540822,3822102⟩,
  ⟨3540761,3822045⟩,
  ⟨3540699,3821988⟩,
  ⟨3540637,3821931⟩,
  ⟨3540576,3821874⟩,
  ⟨3540514,3821817⟩,
  ⟨3540452,3821760⟩,
  ⟨3540391,3821703⟩,
  ⟨3540329,3821646⟩,
  ⟨3540268,3821589⟩,
  ⟨3540206,3821533⟩,
  ⟨3540144,3821476⟩
]

theorem screenA198400Block08640_08672 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08640 screenA198400Boundary08672 screenA198400Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8640 screenA198400Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08672_08704 : List CellEndpoint := [
  ⟨3540083,3821419⟩,
  ⟨3540021,3821362⟩,
  ⟨3539960,3821305⟩,
  ⟨3539898,3821248⟩,
  ⟨3539837,3821191⟩,
  ⟨3539775,3821135⟩,
  ⟨3539713,3821078⟩,
  ⟨3539652,3821021⟩,
  ⟨3539590,3820964⟩,
  ⟨3539529,3820907⟩,
  ⟨3539467,3820850⟩,
  ⟨3539406,3820794⟩,
  ⟨3539344,3820737⟩,
  ⟨3539283,3820680⟩,
  ⟨3539221,3820623⟩,
  ⟨3539160,3820566⟩,
  ⟨3539098,3820510⟩,
  ⟨3539037,3820453⟩,
  ⟨3538975,3820396⟩,
  ⟨3538914,3820339⟩,
  ⟨3538852,3820283⟩,
  ⟨3538791,3820226⟩,
  ⟨3538729,3820169⟩,
  ⟨3538668,3820112⟩,
  ⟨3538607,3820056⟩,
  ⟨3538545,3819999⟩,
  ⟨3538484,3819942⟩,
  ⟨3538422,3819886⟩,
  ⟨3538361,3819829⟩,
  ⟨3538299,3819772⟩,
  ⟨3538238,3819715⟩,
  ⟨3538177,3819659⟩
]

theorem screenA198400Block08672_08704 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08672 screenA198400Boundary08704 screenA198400Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8672 screenA198400Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08192_08256 : List CellEndpoint := screenA198400Rows08192_08224++screenA198400Rows08224_08256
theorem screenA198400Block08192_08256 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08192 screenA198400Boundary08256 screenA198400Rows08192_08256 :=
  screenA198400Block08192_08224.append screenA198400Block08224_08256

def screenA198400Rows08256_08320 : List CellEndpoint := screenA198400Rows08256_08288++screenA198400Rows08288_08320
theorem screenA198400Block08256_08320 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08256 screenA198400Boundary08320 screenA198400Rows08256_08320 :=
  screenA198400Block08256_08288.append screenA198400Block08288_08320

def screenA198400Rows08192_08320 : List CellEndpoint := screenA198400Rows08192_08256++screenA198400Rows08256_08320
theorem screenA198400Block08192_08320 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08192 screenA198400Boundary08320 screenA198400Rows08192_08320 :=
  screenA198400Block08192_08256.append screenA198400Block08256_08320

def screenA198400Rows08320_08384 : List CellEndpoint := screenA198400Rows08320_08352++screenA198400Rows08352_08384
theorem screenA198400Block08320_08384 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08320 screenA198400Boundary08384 screenA198400Rows08320_08384 :=
  screenA198400Block08320_08352.append screenA198400Block08352_08384

def screenA198400Rows08384_08448 : List CellEndpoint := screenA198400Rows08384_08416++screenA198400Rows08416_08448
theorem screenA198400Block08384_08448 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08384 screenA198400Boundary08448 screenA198400Rows08384_08448 :=
  screenA198400Block08384_08416.append screenA198400Block08416_08448

def screenA198400Rows08320_08448 : List CellEndpoint := screenA198400Rows08320_08384++screenA198400Rows08384_08448
theorem screenA198400Block08320_08448 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08320 screenA198400Boundary08448 screenA198400Rows08320_08448 :=
  screenA198400Block08320_08384.append screenA198400Block08384_08448

def screenA198400Rows08192_08448 : List CellEndpoint := screenA198400Rows08192_08320++screenA198400Rows08320_08448
theorem screenA198400Block08192_08448 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08192 screenA198400Boundary08448 screenA198400Rows08192_08448 :=
  screenA198400Block08192_08320.append screenA198400Block08320_08448

def screenA198400Rows08448_08512 : List CellEndpoint := screenA198400Rows08448_08480++screenA198400Rows08480_08512
theorem screenA198400Block08448_08512 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08448 screenA198400Boundary08512 screenA198400Rows08448_08512 :=
  screenA198400Block08448_08480.append screenA198400Block08480_08512

def screenA198400Rows08512_08576 : List CellEndpoint := screenA198400Rows08512_08544++screenA198400Rows08544_08576
theorem screenA198400Block08512_08576 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08512 screenA198400Boundary08576 screenA198400Rows08512_08576 :=
  screenA198400Block08512_08544.append screenA198400Block08544_08576

def screenA198400Rows08448_08576 : List CellEndpoint := screenA198400Rows08448_08512++screenA198400Rows08512_08576
theorem screenA198400Block08448_08576 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08448 screenA198400Boundary08576 screenA198400Rows08448_08576 :=
  screenA198400Block08448_08512.append screenA198400Block08512_08576

def screenA198400Rows08576_08640 : List CellEndpoint := screenA198400Rows08576_08608++screenA198400Rows08608_08640
theorem screenA198400Block08576_08640 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08576 screenA198400Boundary08640 screenA198400Rows08576_08640 :=
  screenA198400Block08576_08608.append screenA198400Block08608_08640

def screenA198400Rows08640_08704 : List CellEndpoint := screenA198400Rows08640_08672++screenA198400Rows08672_08704
theorem screenA198400Block08640_08704 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08640 screenA198400Boundary08704 screenA198400Rows08640_08704 :=
  screenA198400Block08640_08672.append screenA198400Block08672_08704

def screenA198400Rows08576_08704 : List CellEndpoint := screenA198400Rows08576_08640++screenA198400Rows08640_08704
theorem screenA198400Block08576_08704 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08576 screenA198400Boundary08704 screenA198400Rows08576_08704 :=
  screenA198400Block08576_08640.append screenA198400Block08640_08704

def screenA198400Rows08448_08704 : List CellEndpoint := screenA198400Rows08448_08576++screenA198400Rows08576_08704
theorem screenA198400Block08448_08704 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08448 screenA198400Boundary08704 screenA198400Rows08448_08704 :=
  screenA198400Block08448_08576.append screenA198400Block08576_08704

def screenA198400Rows08192_08704 : List CellEndpoint := screenA198400Rows08192_08448++screenA198400Rows08448_08704
theorem screenA198400Block08192_08704 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08192 screenA198400Boundary08704 screenA198400Rows08192_08704 :=
  screenA198400Block08192_08448.append screenA198400Block08448_08704

end V8.RealModel.ScreenGrid
