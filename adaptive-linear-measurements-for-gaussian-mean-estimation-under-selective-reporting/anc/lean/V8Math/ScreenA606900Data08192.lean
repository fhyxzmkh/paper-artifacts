import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows08192_08224 : List CellEndpoint := [
  ⟨3868478,4128900⟩,
  ⟨3868418,4128843⟩,
  ⟨3868359,4128787⟩,
  ⟨3868299,4128731⟩,
  ⟨3868239,4128675⟩,
  ⟨3868179,4128619⟩,
  ⟨3868120,4128563⟩,
  ⟨3868060,4128507⟩,
  ⟨3868000,4128451⟩,
  ⟨3867940,4128395⟩,
  ⟨3867881,4128338⟩,
  ⟨3867821,4128282⟩,
  ⟨3867761,4128226⟩,
  ⟨3867701,4128170⟩,
  ⟨3867642,4128114⟩,
  ⟨3867582,4128058⟩,
  ⟨3867522,4128002⟩,
  ⟨3867463,4127946⟩,
  ⟨3867403,4127890⟩,
  ⟨3867343,4127834⟩,
  ⟨3867283,4127778⟩,
  ⟨3867224,4127722⟩,
  ⟨3867164,4127666⟩,
  ⟨3867104,4127610⟩,
  ⟨3867045,4127554⟩,
  ⟨3866985,4127498⟩,
  ⟨3866926,4127442⟩,
  ⟨3866866,4127386⟩,
  ⟨3866806,4127330⟩,
  ⟨3866747,4127274⟩,
  ⟨3866687,4127218⟩,
  ⟨3866627,4127162⟩
]

theorem screenA606900Block08192_08224 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08192 screenA606900Boundary08224 screenA606900Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8192 screenA606900Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08224_08256 : List CellEndpoint := [
  ⟨3866568,4127106⟩,
  ⟨3866508,4127050⟩,
  ⟨3866449,4126994⟩,
  ⟨3866389,4126938⟩,
  ⟨3866329,4126882⟩,
  ⟨3866270,4126827⟩,
  ⟨3866210,4126771⟩,
  ⟨3866151,4126715⟩,
  ⟨3866091,4126659⟩,
  ⟨3866032,4126603⟩,
  ⟨3865972,4126547⟩,
  ⟨3865913,4126491⟩,
  ⟨3865853,4126435⟩,
  ⟨3865794,4126379⟩,
  ⟨3865734,4126324⟩,
  ⟨3865675,4126268⟩,
  ⟨3865615,4126212⟩,
  ⟨3865555,4126156⟩,
  ⟨3865496,4126100⟩,
  ⟨3865437,4126044⟩,
  ⟨3865377,4125989⟩,
  ⟨3865318,4125933⟩,
  ⟨3865258,4125877⟩,
  ⟨3865199,4125821⟩,
  ⟨3865139,4125765⟩,
  ⟨3865080,4125709⟩,
  ⟨3865020,4125654⟩,
  ⟨3864961,4125598⟩,
  ⟨3864901,4125542⟩,
  ⟨3864842,4125486⟩,
  ⟨3864783,4125431⟩,
  ⟨3864723,4125375⟩
]

theorem screenA606900Block08224_08256 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08224 screenA606900Boundary08256 screenA606900Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8224 screenA606900Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08256_08288 : List CellEndpoint := [
  ⟨3864664,4125319⟩,
  ⟨3864604,4125263⟩,
  ⟨3864545,4125208⟩,
  ⟨3864486,4125152⟩,
  ⟨3864426,4125096⟩,
  ⟨3864367,4125040⟩,
  ⟨3864307,4124985⟩,
  ⟨3864248,4124929⟩,
  ⟨3864189,4124873⟩,
  ⟨3864129,4124818⟩,
  ⟨3864070,4124762⟩,
  ⟨3864011,4124706⟩,
  ⟨3863951,4124651⟩,
  ⟨3863892,4124595⟩,
  ⟨3863833,4124539⟩,
  ⟨3863773,4124484⟩,
  ⟨3863714,4124428⟩,
  ⟨3863655,4124372⟩,
  ⟨3863595,4124317⟩,
  ⟨3863536,4124261⟩,
  ⟨3863477,4124205⟩,
  ⟨3863418,4124150⟩,
  ⟨3863358,4124094⟩,
  ⟨3863299,4124038⟩,
  ⟨3863240,4123983⟩,
  ⟨3863180,4123927⟩,
  ⟨3863121,4123872⟩,
  ⟨3863062,4123816⟩,
  ⟨3863003,4123760⟩,
  ⟨3862944,4123705⟩,
  ⟨3862884,4123649⟩,
  ⟨3862825,4123594⟩
]

theorem screenA606900Block08256_08288 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08256 screenA606900Boundary08288 screenA606900Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8256 screenA606900Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08288_08320 : List CellEndpoint := [
  ⟨3862766,4123538⟩,
  ⟨3862707,4123483⟩,
  ⟨3862647,4123427⟩,
  ⟨3862588,4123372⟩,
  ⟨3862529,4123316⟩,
  ⟨3862470,4123260⟩,
  ⟨3862411,4123205⟩,
  ⟨3862352,4123149⟩,
  ⟨3862292,4123094⟩,
  ⟨3862233,4123038⟩,
  ⟨3862174,4122983⟩,
  ⟨3862115,4122927⟩,
  ⟨3862056,4122872⟩,
  ⟨3861997,4122816⟩,
  ⟨3861938,4122761⟩,
  ⟨3861878,4122705⟩,
  ⟨3861819,4122650⟩,
  ⟨3861760,4122595⟩,
  ⟨3861701,4122539⟩,
  ⟨3861642,4122484⟩,
  ⟨3861583,4122428⟩,
  ⟨3861524,4122373⟩,
  ⟨3861465,4122317⟩,
  ⟨3861406,4122262⟩,
  ⟨3861347,4122207⟩,
  ⟨3861288,4122151⟩,
  ⟨3861229,4122096⟩,
  ⟨3861170,4122040⟩,
  ⟨3861110,4121985⟩,
  ⟨3861051,4121930⟩,
  ⟨3860992,4121874⟩,
  ⟨3860933,4121819⟩
]

theorem screenA606900Block08288_08320 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08288 screenA606900Boundary08320 screenA606900Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8288 screenA606900Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08320_08352 : List CellEndpoint := [
  ⟨3860874,4121763⟩,
  ⟨3860815,4121708⟩,
  ⟨3860756,4121653⟩,
  ⟨3860697,4121597⟩,
  ⟨3860638,4121542⟩,
  ⟨3860579,4121487⟩,
  ⟨3860520,4121431⟩,
  ⟨3860461,4121376⟩,
  ⟨3860403,4121321⟩,
  ⟨3860344,4121265⟩,
  ⟨3860285,4121210⟩,
  ⟨3860226,4121155⟩,
  ⟨3860167,4121099⟩,
  ⟨3860108,4121044⟩,
  ⟨3860049,4120989⟩,
  ⟨3859990,4120934⟩,
  ⟨3859931,4120878⟩,
  ⟨3859872,4120823⟩,
  ⟨3859813,4120768⟩,
  ⟨3859754,4120713⟩,
  ⟨3859695,4120657⟩,
  ⟨3859637,4120602⟩,
  ⟨3859578,4120547⟩,
  ⟨3859519,4120492⟩,
  ⟨3859460,4120436⟩,
  ⟨3859401,4120381⟩,
  ⟨3859342,4120326⟩,
  ⟨3859283,4120271⟩,
  ⟨3859224,4120216⟩,
  ⟨3859166,4120160⟩,
  ⟨3859107,4120105⟩,
  ⟨3859048,4120050⟩
]

theorem screenA606900Block08320_08352 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08320 screenA606900Boundary08352 screenA606900Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8320 screenA606900Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08352_08384 : List CellEndpoint := [
  ⟨3858989,4119995⟩,
  ⟨3858930,4119940⟩,
  ⟨3858872,4119884⟩,
  ⟨3858813,4119829⟩,
  ⟨3858754,4119774⟩,
  ⟨3858695,4119719⟩,
  ⟨3858636,4119664⟩,
  ⟨3858578,4119609⟩,
  ⟨3858519,4119554⟩,
  ⟨3858460,4119498⟩,
  ⟨3858401,4119443⟩,
  ⟨3858343,4119388⟩,
  ⟨3858284,4119333⟩,
  ⟨3858225,4119278⟩,
  ⟨3858166,4119223⟩,
  ⟨3858108,4119168⟩,
  ⟨3858049,4119113⟩,
  ⟨3857990,4119058⟩,
  ⟨3857931,4119003⟩,
  ⟨3857873,4118948⟩,
  ⟨3857814,4118892⟩,
  ⟨3857755,4118837⟩,
  ⟨3857697,4118782⟩,
  ⟨3857638,4118727⟩,
  ⟨3857579,4118672⟩,
  ⟨3857521,4118617⟩,
  ⟨3857462,4118562⟩,
  ⟨3857403,4118507⟩,
  ⟨3857345,4118452⟩,
  ⟨3857286,4118397⟩,
  ⟨3857227,4118342⟩,
  ⟨3857169,4118287⟩
]

theorem screenA606900Block08352_08384 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08352 screenA606900Boundary08384 screenA606900Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8352 screenA606900Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08384_08416 : List CellEndpoint := [
  ⟨3857110,4118232⟩,
  ⟨3857051,4118177⟩,
  ⟨3856993,4118122⟩,
  ⟨3856934,4118067⟩,
  ⟨3856876,4118012⟩,
  ⟨3856817,4117957⟩,
  ⟨3856758,4117902⟩,
  ⟨3856700,4117847⟩,
  ⟨3856641,4117793⟩,
  ⟨3856583,4117738⟩,
  ⟨3856524,4117683⟩,
  ⟨3856465,4117628⟩,
  ⟨3856407,4117573⟩,
  ⟨3856348,4117518⟩,
  ⟨3856290,4117463⟩,
  ⟨3856231,4117408⟩,
  ⟨3856173,4117353⟩,
  ⟨3856114,4117298⟩,
  ⟨3856056,4117243⟩,
  ⟨3855997,4117189⟩,
  ⟨3855939,4117134⟩,
  ⟨3855880,4117079⟩,
  ⟨3855822,4117024⟩,
  ⟨3855763,4116969⟩,
  ⟨3855705,4116914⟩,
  ⟨3855646,4116859⟩,
  ⟨3855588,4116805⟩,
  ⟨3855529,4116750⟩,
  ⟨3855471,4116695⟩,
  ⟨3855412,4116640⟩,
  ⟨3855354,4116585⟩,
  ⟨3855295,4116531⟩
]

theorem screenA606900Block08384_08416 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08384 screenA606900Boundary08416 screenA606900Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8384 screenA606900Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08416_08448 : List CellEndpoint := [
  ⟨3855237,4116476⟩,
  ⟨3855179,4116421⟩,
  ⟨3855120,4116366⟩,
  ⟨3855062,4116311⟩,
  ⟨3855003,4116257⟩,
  ⟨3854945,4116202⟩,
  ⟨3854886,4116147⟩,
  ⟨3854828,4116092⟩,
  ⟨3854770,4116038⟩,
  ⟨3854711,4115983⟩,
  ⟨3854653,4115928⟩,
  ⟨3854595,4115873⟩,
  ⟨3854536,4115819⟩,
  ⟨3854478,4115764⟩,
  ⟨3854419,4115709⟩,
  ⟨3854361,4115654⟩,
  ⟨3854303,4115600⟩,
  ⟨3854244,4115545⟩,
  ⟨3854186,4115490⟩,
  ⟨3854128,4115436⟩,
  ⟨3854069,4115381⟩,
  ⟨3854011,4115326⟩,
  ⟨3853953,4115272⟩,
  ⟨3853895,4115217⟩,
  ⟨3853836,4115162⟩,
  ⟨3853778,4115108⟩,
  ⟨3853720,4115053⟩,
  ⟨3853661,4114998⟩,
  ⟨3853603,4114944⟩,
  ⟨3853545,4114889⟩,
  ⟨3853487,4114834⟩,
  ⟨3853428,4114780⟩
]

theorem screenA606900Block08416_08448 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08416 screenA606900Boundary08448 screenA606900Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8416 screenA606900Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08448_08480 : List CellEndpoint := [
  ⟨3853370,4114725⟩,
  ⟨3853312,4114671⟩,
  ⟨3853254,4114616⟩,
  ⟨3853195,4114561⟩,
  ⟨3853137,4114507⟩,
  ⟨3853079,4114452⟩,
  ⟨3853021,4114398⟩,
  ⟨3852963,4114343⟩,
  ⟨3852904,4114289⟩,
  ⟨3852846,4114234⟩,
  ⟨3852788,4114179⟩,
  ⟨3852730,4114125⟩,
  ⟨3852672,4114070⟩,
  ⟨3852613,4114016⟩,
  ⟨3852555,4113961⟩,
  ⟨3852497,4113907⟩,
  ⟨3852439,4113852⟩,
  ⟨3852381,4113798⟩,
  ⟨3852323,4113743⟩,
  ⟨3852265,4113689⟩,
  ⟨3852206,4113634⟩,
  ⟨3852148,4113580⟩,
  ⟨3852090,4113525⟩,
  ⟨3852032,4113471⟩,
  ⟨3851974,4113416⟩,
  ⟨3851916,4113362⟩,
  ⟨3851858,4113307⟩,
  ⟨3851800,4113253⟩,
  ⟨3851742,4113198⟩,
  ⟨3851684,4113144⟩,
  ⟨3851625,4113089⟩,
  ⟨3851567,4113035⟩
]

theorem screenA606900Block08448_08480 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08448 screenA606900Boundary08480 screenA606900Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8448 screenA606900Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08480_08512 : List CellEndpoint := [
  ⟨3851509,4112981⟩,
  ⟨3851451,4112926⟩,
  ⟨3851393,4112872⟩,
  ⟨3851335,4112817⟩,
  ⟨3851277,4112763⟩,
  ⟨3851219,4112709⟩,
  ⟨3851161,4112654⟩,
  ⟨3851103,4112600⟩,
  ⟨3851045,4112545⟩,
  ⟨3850987,4112491⟩,
  ⟨3850929,4112437⟩,
  ⟨3850871,4112382⟩,
  ⟨3850813,4112328⟩,
  ⟨3850755,4112274⟩,
  ⟨3850697,4112219⟩,
  ⟨3850639,4112165⟩,
  ⟨3850581,4112111⟩,
  ⟨3850523,4112056⟩,
  ⟨3850465,4112002⟩,
  ⟨3850407,4111948⟩,
  ⟨3850349,4111893⟩,
  ⟨3850291,4111839⟩,
  ⟨3850233,4111785⟩,
  ⟨3850175,4111730⟩,
  ⟨3850117,4111676⟩,
  ⟨3850060,4111622⟩,
  ⟨3850002,4111568⟩,
  ⟨3849944,4111513⟩,
  ⟨3849886,4111459⟩,
  ⟨3849828,4111405⟩,
  ⟨3849770,4111350⟩,
  ⟨3849712,4111296⟩
]

theorem screenA606900Block08480_08512 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08480 screenA606900Boundary08512 screenA606900Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8480 screenA606900Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08512_08544 : List CellEndpoint := [
  ⟨3849654,4111242⟩,
  ⟨3849596,4111188⟩,
  ⟨3849539,4111133⟩,
  ⟨3849481,4111079⟩,
  ⟨3849423,4111025⟩,
  ⟨3849365,4110971⟩,
  ⟨3849307,4110917⟩,
  ⟨3849249,4110862⟩,
  ⟨3849191,4110808⟩,
  ⟨3849134,4110754⟩,
  ⟨3849076,4110700⟩,
  ⟨3849018,4110646⟩,
  ⟨3848960,4110591⟩,
  ⟨3848902,4110537⟩,
  ⟨3848845,4110483⟩,
  ⟨3848787,4110429⟩,
  ⟨3848729,4110375⟩,
  ⟨3848671,4110321⟩,
  ⟨3848613,4110267⟩,
  ⟨3848556,4110212⟩,
  ⟨3848498,4110158⟩,
  ⟨3848440,4110104⟩,
  ⟨3848382,4110050⟩,
  ⟨3848325,4109996⟩,
  ⟨3848267,4109942⟩,
  ⟨3848209,4109888⟩,
  ⟨3848152,4109834⟩,
  ⟨3848094,4109780⟩,
  ⟨3848036,4109725⟩,
  ⟨3847978,4109671⟩,
  ⟨3847921,4109617⟩,
  ⟨3847863,4109563⟩
]

theorem screenA606900Block08512_08544 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08512 screenA606900Boundary08544 screenA606900Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8512 screenA606900Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08544_08576 : List CellEndpoint := [
  ⟨3847805,4109509⟩,
  ⟨3847748,4109455⟩,
  ⟨3847690,4109401⟩,
  ⟨3847632,4109347⟩,
  ⟨3847575,4109293⟩,
  ⟨3847517,4109239⟩,
  ⟨3847459,4109185⟩,
  ⟨3847402,4109131⟩,
  ⟨3847344,4109077⟩,
  ⟨3847286,4109023⟩,
  ⟨3847229,4108969⟩,
  ⟨3847171,4108915⟩,
  ⟨3847113,4108861⟩,
  ⟨3847056,4108807⟩,
  ⟨3846998,4108753⟩,
  ⟨3846941,4108699⟩,
  ⟨3846883,4108645⟩,
  ⟨3846825,4108591⟩,
  ⟨3846768,4108537⟩,
  ⟨3846710,4108483⟩,
  ⟨3846653,4108429⟩,
  ⟨3846595,4108375⟩,
  ⟨3846538,4108321⟩,
  ⟨3846480,4108267⟩,
  ⟨3846423,4108213⟩,
  ⟨3846365,4108159⟩,
  ⟨3846307,4108106⟩,
  ⟨3846250,4108052⟩,
  ⟨3846192,4107998⟩,
  ⟨3846135,4107944⟩,
  ⟨3846077,4107890⟩,
  ⟨3846020,4107836⟩
]

theorem screenA606900Block08544_08576 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08544 screenA606900Boundary08576 screenA606900Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8544 screenA606900Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08576_08608 : List CellEndpoint := [
  ⟨3845962,4107782⟩,
  ⟨3845905,4107728⟩,
  ⟨3845847,4107674⟩,
  ⟨3845790,4107621⟩,
  ⟨3845732,4107567⟩,
  ⟨3845675,4107513⟩,
  ⟨3845617,4107459⟩,
  ⟨3845560,4107405⟩,
  ⟨3845503,4107351⟩,
  ⟨3845445,4107297⟩,
  ⟨3845388,4107244⟩,
  ⟨3845330,4107190⟩,
  ⟨3845273,4107136⟩,
  ⟨3845215,4107082⟩,
  ⟨3845158,4107028⟩,
  ⟨3845101,4106975⟩,
  ⟨3845043,4106921⟩,
  ⟨3844986,4106867⟩,
  ⟨3844928,4106813⟩,
  ⟨3844871,4106759⟩,
  ⟨3844814,4106706⟩,
  ⟨3844756,4106652⟩,
  ⟨3844699,4106598⟩,
  ⟨3844641,4106544⟩,
  ⟨3844584,4106491⟩,
  ⟨3844527,4106437⟩,
  ⟨3844469,4106383⟩,
  ⟨3844412,4106329⟩,
  ⟨3844354,4106276⟩,
  ⟨3844297,4106222⟩,
  ⟨3844240,4106168⟩,
  ⟨3844182,4106115⟩
]

theorem screenA606900Block08576_08608 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08576 screenA606900Boundary08608 screenA606900Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8576 screenA606900Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08608_08640 : List CellEndpoint := [
  ⟨3844125,4106061⟩,
  ⟨3844068,4106007⟩,
  ⟨3844010,4105954⟩,
  ⟨3843953,4105900⟩,
  ⟨3843896,4105846⟩,
  ⟨3843839,4105793⟩,
  ⟨3843781,4105739⟩,
  ⟨3843724,4105685⟩,
  ⟨3843667,4105632⟩,
  ⟨3843609,4105578⟩,
  ⟨3843552,4105524⟩,
  ⟨3843495,4105471⟩,
  ⟨3843438,4105417⟩,
  ⟨3843380,4105363⟩,
  ⟨3843323,4105310⟩,
  ⟨3843266,4105256⟩,
  ⟨3843209,4105202⟩,
  ⟨3843151,4105149⟩,
  ⟨3843094,4105095⟩,
  ⟨3843037,4105042⟩,
  ⟨3842980,4104988⟩,
  ⟨3842922,4104935⟩,
  ⟨3842865,4104881⟩,
  ⟨3842808,4104827⟩,
  ⟨3842751,4104774⟩,
  ⟨3842694,4104720⟩,
  ⟨3842637,4104667⟩,
  ⟨3842579,4104613⟩,
  ⟨3842522,4104560⟩,
  ⟨3842465,4104506⟩,
  ⟨3842408,4104453⟩,
  ⟨3842351,4104399⟩
]

theorem screenA606900Block08608_08640 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08608 screenA606900Boundary08640 screenA606900Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8608 screenA606900Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08640_08672 : List CellEndpoint := [
  ⟨3842294,4104345⟩,
  ⟨3842236,4104292⟩,
  ⟨3842179,4104238⟩,
  ⟨3842122,4104185⟩,
  ⟨3842065,4104131⟩,
  ⟨3842008,4104078⟩,
  ⟨3841951,4104024⟩,
  ⟨3841894,4103971⟩,
  ⟨3841837,4103917⟩,
  ⟨3841780,4103864⟩,
  ⟨3841722,4103811⟩,
  ⟨3841665,4103757⟩,
  ⟨3841608,4103704⟩,
  ⟨3841551,4103650⟩,
  ⟨3841494,4103597⟩,
  ⟨3841437,4103543⟩,
  ⟨3841380,4103490⟩,
  ⟨3841323,4103436⟩,
  ⟨3841266,4103383⟩,
  ⟨3841209,4103330⟩,
  ⟨3841152,4103276⟩,
  ⟨3841095,4103223⟩,
  ⟨3841038,4103169⟩,
  ⟨3840981,4103116⟩,
  ⟨3840924,4103063⟩,
  ⟨3840867,4103009⟩,
  ⟨3840810,4102956⟩,
  ⟨3840753,4102902⟩,
  ⟨3840696,4102849⟩,
  ⟨3840639,4102796⟩,
  ⟨3840582,4102742⟩,
  ⟨3840525,4102689⟩
]

theorem screenA606900Block08640_08672 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08640 screenA606900Boundary08672 screenA606900Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8640 screenA606900Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08672_08704 : List CellEndpoint := [
  ⟨3840468,4102636⟩,
  ⟨3840411,4102582⟩,
  ⟨3840354,4102529⟩,
  ⟨3840297,4102476⟩,
  ⟨3840240,4102422⟩,
  ⟨3840183,4102369⟩,
  ⟨3840126,4102316⟩,
  ⟨3840069,4102262⟩,
  ⟨3840012,4102209⟩,
  ⟨3839956,4102156⟩,
  ⟨3839899,4102103⟩,
  ⟨3839842,4102049⟩,
  ⟨3839785,4101996⟩,
  ⟨3839728,4101943⟩,
  ⟨3839671,4101889⟩,
  ⟨3839614,4101836⟩,
  ⟨3839557,4101783⟩,
  ⟨3839500,4101730⟩,
  ⟨3839444,4101676⟩,
  ⟨3839387,4101623⟩,
  ⟨3839330,4101570⟩,
  ⟨3839273,4101517⟩,
  ⟨3839216,4101463⟩,
  ⟨3839159,4101410⟩,
  ⟨3839103,4101357⟩,
  ⟨3839046,4101304⟩,
  ⟨3838989,4101251⟩,
  ⟨3838932,4101197⟩,
  ⟨3838875,4101144⟩,
  ⟨3838819,4101091⟩,
  ⟨3838762,4101038⟩,
  ⟨3838705,4100985⟩
]

theorem screenA606900Block08672_08704 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08672 screenA606900Boundary08704 screenA606900Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 8672 screenA606900Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows08192_08256 : List CellEndpoint := screenA606900Rows08192_08224++screenA606900Rows08224_08256
theorem screenA606900Block08192_08256 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08192 screenA606900Boundary08256 screenA606900Rows08192_08256 :=
  screenA606900Block08192_08224.append screenA606900Block08224_08256

def screenA606900Rows08256_08320 : List CellEndpoint := screenA606900Rows08256_08288++screenA606900Rows08288_08320
theorem screenA606900Block08256_08320 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08256 screenA606900Boundary08320 screenA606900Rows08256_08320 :=
  screenA606900Block08256_08288.append screenA606900Block08288_08320

def screenA606900Rows08192_08320 : List CellEndpoint := screenA606900Rows08192_08256++screenA606900Rows08256_08320
theorem screenA606900Block08192_08320 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08192 screenA606900Boundary08320 screenA606900Rows08192_08320 :=
  screenA606900Block08192_08256.append screenA606900Block08256_08320

def screenA606900Rows08320_08384 : List CellEndpoint := screenA606900Rows08320_08352++screenA606900Rows08352_08384
theorem screenA606900Block08320_08384 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08320 screenA606900Boundary08384 screenA606900Rows08320_08384 :=
  screenA606900Block08320_08352.append screenA606900Block08352_08384

def screenA606900Rows08384_08448 : List CellEndpoint := screenA606900Rows08384_08416++screenA606900Rows08416_08448
theorem screenA606900Block08384_08448 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08384 screenA606900Boundary08448 screenA606900Rows08384_08448 :=
  screenA606900Block08384_08416.append screenA606900Block08416_08448

def screenA606900Rows08320_08448 : List CellEndpoint := screenA606900Rows08320_08384++screenA606900Rows08384_08448
theorem screenA606900Block08320_08448 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08320 screenA606900Boundary08448 screenA606900Rows08320_08448 :=
  screenA606900Block08320_08384.append screenA606900Block08384_08448

def screenA606900Rows08192_08448 : List CellEndpoint := screenA606900Rows08192_08320++screenA606900Rows08320_08448
theorem screenA606900Block08192_08448 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08192 screenA606900Boundary08448 screenA606900Rows08192_08448 :=
  screenA606900Block08192_08320.append screenA606900Block08320_08448

def screenA606900Rows08448_08512 : List CellEndpoint := screenA606900Rows08448_08480++screenA606900Rows08480_08512
theorem screenA606900Block08448_08512 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08448 screenA606900Boundary08512 screenA606900Rows08448_08512 :=
  screenA606900Block08448_08480.append screenA606900Block08480_08512

def screenA606900Rows08512_08576 : List CellEndpoint := screenA606900Rows08512_08544++screenA606900Rows08544_08576
theorem screenA606900Block08512_08576 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08512 screenA606900Boundary08576 screenA606900Rows08512_08576 :=
  screenA606900Block08512_08544.append screenA606900Block08544_08576

def screenA606900Rows08448_08576 : List CellEndpoint := screenA606900Rows08448_08512++screenA606900Rows08512_08576
theorem screenA606900Block08448_08576 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08448 screenA606900Boundary08576 screenA606900Rows08448_08576 :=
  screenA606900Block08448_08512.append screenA606900Block08512_08576

def screenA606900Rows08576_08640 : List CellEndpoint := screenA606900Rows08576_08608++screenA606900Rows08608_08640
theorem screenA606900Block08576_08640 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08576 screenA606900Boundary08640 screenA606900Rows08576_08640 :=
  screenA606900Block08576_08608.append screenA606900Block08608_08640

def screenA606900Rows08640_08704 : List CellEndpoint := screenA606900Rows08640_08672++screenA606900Rows08672_08704
theorem screenA606900Block08640_08704 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08640 screenA606900Boundary08704 screenA606900Rows08640_08704 :=
  screenA606900Block08640_08672.append screenA606900Block08672_08704

def screenA606900Rows08576_08704 : List CellEndpoint := screenA606900Rows08576_08640++screenA606900Rows08640_08704
theorem screenA606900Block08576_08704 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08576 screenA606900Boundary08704 screenA606900Rows08576_08704 :=
  screenA606900Block08576_08640.append screenA606900Block08640_08704

def screenA606900Rows08448_08704 : List CellEndpoint := screenA606900Rows08448_08576++screenA606900Rows08576_08704
theorem screenA606900Block08448_08704 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08448 screenA606900Boundary08704 screenA606900Rows08448_08704 :=
  screenA606900Block08448_08576.append screenA606900Block08576_08704

def screenA606900Rows08192_08704 : List CellEndpoint := screenA606900Rows08192_08448++screenA606900Rows08448_08704
theorem screenA606900Block08192_08704 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08192 screenA606900Boundary08704 screenA606900Rows08192_08704 :=
  screenA606900Block08192_08448.append screenA606900Block08448_08704

end V8.RealModel.ScreenGrid
