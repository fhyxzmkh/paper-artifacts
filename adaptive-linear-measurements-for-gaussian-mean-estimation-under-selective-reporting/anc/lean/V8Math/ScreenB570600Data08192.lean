import V8Math.ScreenB570600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB570600Rows08192_08224 : List CellEndpoint := [
  ⟨3853192,4114560⟩,
  ⟨3853132,4114503⟩,
  ⟨3853072,4114447⟩,
  ⟨3853012,4114391⟩,
  ⟨3852952,4114334⟩,
  ⟨3852892,4114278⟩,
  ⟨3852831,4114222⟩,
  ⟨3852771,4114166⟩,
  ⟨3852711,4114109⟩,
  ⟨3852651,4114053⟩,
  ⟨3852591,4113997⟩,
  ⟨3852531,4113941⟩,
  ⟨3852471,4113884⟩,
  ⟨3852411,4113828⟩,
  ⟨3852351,4113772⟩,
  ⟨3852291,4113716⟩,
  ⟨3852232,4113659⟩,
  ⟨3852172,4113603⟩,
  ⟨3852112,4113547⟩,
  ⟨3852052,4113491⟩,
  ⟨3851992,4113435⟩,
  ⟨3851932,4113378⟩,
  ⟨3851872,4113322⟩,
  ⟨3851812,4113266⟩,
  ⟨3851752,4113210⟩,
  ⟨3851692,4113154⟩,
  ⟨3851632,4113097⟩,
  ⟨3851572,4113041⟩,
  ⟨3851512,4112985⟩,
  ⟨3851452,4112929⟩,
  ⟨3851393,4112873⟩,
  ⟨3851333,4112817⟩
]

theorem screenB570600Block08192_08224 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08192 screenB570600Boundary08224 screenB570600Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8192 screenB570600Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08224_08256 : List CellEndpoint := [
  ⟨3851273,4112761⟩,
  ⟨3851213,4112705⟩,
  ⟨3851153,4112648⟩,
  ⟨3851093,4112592⟩,
  ⟨3851033,4112536⟩,
  ⟨3850973,4112480⟩,
  ⟨3850914,4112424⟩,
  ⟨3850854,4112368⟩,
  ⟨3850794,4112312⟩,
  ⟨3850734,4112256⟩,
  ⟨3850674,4112200⟩,
  ⟨3850615,4112144⟩,
  ⟨3850555,4112088⟩,
  ⟨3850495,4112032⟩,
  ⟨3850435,4111976⟩,
  ⟨3850375,4111919⟩,
  ⟨3850316,4111863⟩,
  ⟨3850256,4111807⟩,
  ⟨3850196,4111751⟩,
  ⟨3850136,4111695⟩,
  ⟨3850077,4111639⟩,
  ⟨3850017,4111583⟩,
  ⟨3849957,4111527⟩,
  ⟨3849897,4111471⟩,
  ⟨3849838,4111415⟩,
  ⟨3849778,4111359⟩,
  ⟨3849718,4111304⟩,
  ⟨3849658,4111248⟩,
  ⟨3849599,4111192⟩,
  ⟨3849539,4111136⟩,
  ⟨3849479,4111080⟩,
  ⟨3849420,4111024⟩
]

theorem screenB570600Block08224_08256 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08224 screenB570600Boundary08256 screenB570600Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8224 screenB570600Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08256_08288 : List CellEndpoint := [
  ⟨3849360,4110968⟩,
  ⟨3849300,4110912⟩,
  ⟨3849241,4110856⟩,
  ⟨3849181,4110800⟩,
  ⟨3849121,4110744⟩,
  ⟨3849062,4110688⟩,
  ⟨3849002,4110632⟩,
  ⟨3848942,4110577⟩,
  ⟨3848883,4110521⟩,
  ⟨3848823,4110465⟩,
  ⟨3848764,4110409⟩,
  ⟨3848704,4110353⟩,
  ⟨3848644,4110297⟩,
  ⟨3848585,4110241⟩,
  ⟨3848525,4110185⟩,
  ⟨3848466,4110130⟩,
  ⟨3848406,4110074⟩,
  ⟨3848346,4110018⟩,
  ⟨3848287,4109962⟩,
  ⟨3848227,4109906⟩,
  ⟨3848168,4109851⟩,
  ⟨3848108,4109795⟩,
  ⟨3848049,4109739⟩,
  ⟨3847989,4109683⟩,
  ⟨3847930,4109627⟩,
  ⟨3847870,4109572⟩,
  ⟨3847811,4109516⟩,
  ⟨3847751,4109460⟩,
  ⟨3847692,4109404⟩,
  ⟨3847632,4109349⟩,
  ⟨3847573,4109293⟩,
  ⟨3847513,4109237⟩
]

theorem screenB570600Block08256_08288 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08256 screenB570600Boundary08288 screenB570600Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8256 screenB570600Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08288_08320 : List CellEndpoint := [
  ⟨3847454,4109181⟩,
  ⟨3847394,4109126⟩,
  ⟨3847335,4109070⟩,
  ⟨3847275,4109014⟩,
  ⟨3847216,4108958⟩,
  ⟨3847156,4108903⟩,
  ⟨3847097,4108847⟩,
  ⟨3847037,4108791⟩,
  ⟨3846978,4108736⟩,
  ⟨3846919,4108680⟩,
  ⟨3846859,4108624⟩,
  ⟨3846800,4108569⟩,
  ⟨3846740,4108513⟩,
  ⟨3846681,4108457⟩,
  ⟨3846622,4108402⟩,
  ⟨3846562,4108346⟩,
  ⟨3846503,4108290⟩,
  ⟨3846443,4108235⟩,
  ⟨3846384,4108179⟩,
  ⟨3846325,4108123⟩,
  ⟨3846265,4108068⟩,
  ⟨3846206,4108012⟩,
  ⟨3846147,4107957⟩,
  ⟨3846087,4107901⟩,
  ⟨3846028,4107845⟩,
  ⟨3845969,4107790⟩,
  ⟨3845909,4107734⟩,
  ⟨3845850,4107679⟩,
  ⟨3845791,4107623⟩,
  ⟨3845732,4107568⟩,
  ⟨3845672,4107512⟩,
  ⟨3845613,4107456⟩
]

theorem screenB570600Block08288_08320 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08288 screenB570600Boundary08320 screenB570600Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8288 screenB570600Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08320_08352 : List CellEndpoint := [
  ⟨3845554,4107401⟩,
  ⟨3845494,4107345⟩,
  ⟨3845435,4107290⟩,
  ⟨3845376,4107234⟩,
  ⟨3845317,4107179⟩,
  ⟨3845257,4107123⟩,
  ⟨3845198,4107068⟩,
  ⟨3845139,4107012⟩,
  ⟨3845080,4106957⟩,
  ⟨3845020,4106901⟩,
  ⟨3844961,4106846⟩,
  ⟨3844902,4106790⟩,
  ⟨3844843,4106735⟩,
  ⟨3844784,4106679⟩,
  ⟨3844724,4106624⟩,
  ⟨3844665,4106568⟩,
  ⟨3844606,4106513⟩,
  ⟨3844547,4106458⟩,
  ⟨3844488,4106402⟩,
  ⟨3844428,4106347⟩,
  ⟨3844369,4106291⟩,
  ⟨3844310,4106236⟩,
  ⟨3844251,4106180⟩,
  ⟨3844192,4106125⟩,
  ⟨3844133,4106070⟩,
  ⟨3844073,4106014⟩,
  ⟨3844014,4105959⟩,
  ⟨3843955,4105904⟩,
  ⟨3843896,4105848⟩,
  ⟨3843837,4105793⟩,
  ⟨3843778,4105737⟩,
  ⟨3843719,4105682⟩
]

theorem screenB570600Block08320_08352 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08320 screenB570600Boundary08352 screenB570600Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8320 screenB570600Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08352_08384 : List CellEndpoint := [
  ⟨3843660,4105627⟩,
  ⟨3843601,4105571⟩,
  ⟨3843542,4105516⟩,
  ⟨3843482,4105461⟩,
  ⟨3843423,4105405⟩,
  ⟨3843364,4105350⟩,
  ⟨3843305,4105295⟩,
  ⟨3843246,4105239⟩,
  ⟨3843187,4105184⟩,
  ⟨3843128,4105129⟩,
  ⟨3843069,4105073⟩,
  ⟨3843010,4105018⟩,
  ⟨3842951,4104963⟩,
  ⟨3842892,4104908⟩,
  ⟨3842833,4104852⟩,
  ⟨3842774,4104797⟩,
  ⟨3842715,4104742⟩,
  ⟨3842656,4104687⟩,
  ⟨3842597,4104631⟩,
  ⟨3842538,4104576⟩,
  ⟨3842479,4104521⟩,
  ⟨3842420,4104466⟩,
  ⟨3842361,4104410⟩,
  ⟨3842302,4104355⟩,
  ⟨3842243,4104300⟩,
  ⟨3842184,4104245⟩,
  ⟨3842125,4104190⟩,
  ⟨3842066,4104134⟩,
  ⟨3842008,4104079⟩,
  ⟨3841949,4104024⟩,
  ⟨3841890,4103969⟩,
  ⟨3841831,4103914⟩
]

theorem screenB570600Block08352_08384 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08352 screenB570600Boundary08384 screenB570600Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8352 screenB570600Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08384_08416 : List CellEndpoint := [
  ⟨3841772,4103859⟩,
  ⟨3841713,4103803⟩,
  ⟨3841654,4103748⟩,
  ⟨3841595,4103693⟩,
  ⟨3841536,4103638⟩,
  ⟨3841477,4103583⟩,
  ⟨3841419,4103528⟩,
  ⟨3841360,4103473⟩,
  ⟨3841301,4103417⟩,
  ⟨3841242,4103362⟩,
  ⟨3841183,4103307⟩,
  ⟨3841124,4103252⟩,
  ⟨3841066,4103197⟩,
  ⟨3841007,4103142⟩,
  ⟨3840948,4103087⟩,
  ⟨3840889,4103032⟩,
  ⟨3840830,4102977⟩,
  ⟨3840772,4102922⟩,
  ⟨3840713,4102867⟩,
  ⟨3840654,4102812⟩,
  ⟨3840595,4102757⟩,
  ⟨3840536,4102701⟩,
  ⟨3840478,4102646⟩,
  ⟨3840419,4102591⟩,
  ⟨3840360,4102536⟩,
  ⟨3840301,4102481⟩,
  ⟨3840243,4102426⟩,
  ⟨3840184,4102371⟩,
  ⟨3840125,4102316⟩,
  ⟨3840067,4102261⟩,
  ⟨3840008,4102206⟩,
  ⟨3839949,4102151⟩
]

theorem screenB570600Block08384_08416 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08384 screenB570600Boundary08416 screenB570600Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8384 screenB570600Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08416_08448 : List CellEndpoint := [
  ⟨3839890,4102096⟩,
  ⟨3839832,4102041⟩,
  ⟨3839773,4101987⟩,
  ⟨3839714,4101932⟩,
  ⟨3839656,4101877⟩,
  ⟨3839597,4101822⟩,
  ⟨3839538,4101767⟩,
  ⟨3839480,4101712⟩,
  ⟨3839421,4101657⟩,
  ⟨3839362,4101602⟩,
  ⟨3839304,4101547⟩,
  ⟨3839245,4101492⟩,
  ⟨3839186,4101437⟩,
  ⟨3839128,4101382⟩,
  ⟨3839069,4101327⟩,
  ⟨3839011,4101273⟩,
  ⟨3838952,4101218⟩,
  ⟨3838893,4101163⟩,
  ⟨3838835,4101108⟩,
  ⟨3838776,4101053⟩,
  ⟨3838718,4100998⟩,
  ⟨3838659,4100943⟩,
  ⟨3838600,4100888⟩,
  ⟨3838542,4100834⟩,
  ⟨3838483,4100779⟩,
  ⟨3838425,4100724⟩,
  ⟨3838366,4100669⟩,
  ⟨3838308,4100614⟩,
  ⟨3838249,4100560⟩,
  ⟨3838191,4100505⟩,
  ⟨3838132,4100450⟩,
  ⟨3838074,4100395⟩
]

theorem screenB570600Block08416_08448 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08416 screenB570600Boundary08448 screenB570600Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8416 screenB570600Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08448_08480 : List CellEndpoint := [
  ⟨3838015,4100340⟩,
  ⟨3837957,4100286⟩,
  ⟨3837898,4100231⟩,
  ⟨3837839,4100176⟩,
  ⟨3837781,4100121⟩,
  ⟨3837722,4100067⟩,
  ⟨3837664,4100012⟩,
  ⟨3837605,4099957⟩,
  ⟨3837547,4099902⟩,
  ⟨3837489,4099848⟩,
  ⟨3837430,4099793⟩,
  ⟨3837372,4099738⟩,
  ⟨3837313,4099683⟩,
  ⟨3837255,4099629⟩,
  ⟨3837196,4099574⟩,
  ⟨3837138,4099519⟩,
  ⟨3837079,4099465⟩,
  ⟨3837021,4099410⟩,
  ⟨3836963,4099355⟩,
  ⟨3836904,4099301⟩,
  ⟨3836846,4099246⟩,
  ⟨3836787,4099191⟩,
  ⟨3836729,4099137⟩,
  ⟨3836671,4099082⟩,
  ⟨3836612,4099027⟩,
  ⟨3836554,4098973⟩,
  ⟨3836495,4098918⟩,
  ⟨3836437,4098863⟩,
  ⟨3836379,4098809⟩,
  ⟨3836320,4098754⟩,
  ⟨3836262,4098699⟩,
  ⟨3836204,4098645⟩
]

theorem screenB570600Block08448_08480 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08448 screenB570600Boundary08480 screenB570600Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8448 screenB570600Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08480_08512 : List CellEndpoint := [
  ⟨3836145,4098590⟩,
  ⟨3836087,4098536⟩,
  ⟨3836029,4098481⟩,
  ⟨3835970,4098426⟩,
  ⟨3835912,4098372⟩,
  ⟨3835854,4098317⟩,
  ⟨3835795,4098263⟩,
  ⟨3835737,4098208⟩,
  ⟨3835679,4098154⟩,
  ⟨3835621,4098099⟩,
  ⟨3835562,4098045⟩,
  ⟨3835504,4097990⟩,
  ⟨3835446,4097935⟩,
  ⟨3835387,4097881⟩,
  ⟨3835329,4097826⟩,
  ⟨3835271,4097772⟩,
  ⟨3835213,4097717⟩,
  ⟨3835154,4097663⟩,
  ⟨3835096,4097608⟩,
  ⟨3835038,4097554⟩,
  ⟨3834980,4097499⟩,
  ⟨3834922,4097445⟩,
  ⟨3834863,4097390⟩,
  ⟨3834805,4097336⟩,
  ⟨3834747,4097282⟩,
  ⟨3834689,4097227⟩,
  ⟨3834631,4097173⟩,
  ⟨3834572,4097118⟩,
  ⟨3834514,4097064⟩,
  ⟨3834456,4097009⟩,
  ⟨3834398,4096955⟩,
  ⟨3834340,4096900⟩
]

theorem screenB570600Block08480_08512 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08480 screenB570600Boundary08512 screenB570600Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8480 screenB570600Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08512_08544 : List CellEndpoint := [
  ⟨3834282,4096846⟩,
  ⟨3834224,4096792⟩,
  ⟨3834165,4096737⟩,
  ⟨3834107,4096683⟩,
  ⟨3834049,4096628⟩,
  ⟨3833991,4096574⟩,
  ⟨3833933,4096520⟩,
  ⟨3833875,4096465⟩,
  ⟨3833817,4096411⟩,
  ⟨3833759,4096357⟩,
  ⟨3833701,4096302⟩,
  ⟨3833642,4096248⟩,
  ⟨3833584,4096193⟩,
  ⟨3833526,4096139⟩,
  ⟨3833468,4096085⟩,
  ⟨3833410,4096030⟩,
  ⟨3833352,4095976⟩,
  ⟨3833294,4095922⟩,
  ⟨3833236,4095867⟩,
  ⟨3833178,4095813⟩,
  ⟨3833120,4095759⟩,
  ⟨3833062,4095705⟩,
  ⟨3833004,4095650⟩,
  ⟨3832946,4095596⟩,
  ⟨3832888,4095542⟩,
  ⟨3832830,4095487⟩,
  ⟨3832772,4095433⟩,
  ⟨3832714,4095379⟩,
  ⟨3832656,4095325⟩,
  ⟨3832598,4095270⟩,
  ⟨3832540,4095216⟩,
  ⟨3832482,4095162⟩
]

theorem screenB570600Block08512_08544 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08512 screenB570600Boundary08544 screenB570600Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8512 screenB570600Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08544_08576 : List CellEndpoint := [
  ⟨3832424,4095108⟩,
  ⟨3832366,4095053⟩,
  ⟨3832308,4094999⟩,
  ⟨3832250,4094945⟩,
  ⟨3832192,4094891⟩,
  ⟨3832135,4094837⟩,
  ⟨3832077,4094782⟩,
  ⟨3832019,4094728⟩,
  ⟨3831961,4094674⟩,
  ⟨3831903,4094620⟩,
  ⟨3831845,4094566⟩,
  ⟨3831787,4094511⟩,
  ⟨3831729,4094457⟩,
  ⟨3831671,4094403⟩,
  ⟨3831613,4094349⟩,
  ⟨3831556,4094295⟩,
  ⟨3831498,4094241⟩,
  ⟨3831440,4094187⟩,
  ⟨3831382,4094132⟩,
  ⟨3831324,4094078⟩,
  ⟨3831266,4094024⟩,
  ⟨3831209,4093970⟩,
  ⟨3831151,4093916⟩,
  ⟨3831093,4093862⟩,
  ⟨3831035,4093808⟩,
  ⟨3830977,4093754⟩,
  ⟨3830919,4093700⟩,
  ⟨3830862,4093646⟩,
  ⟨3830804,4093591⟩,
  ⟨3830746,4093537⟩,
  ⟨3830688,4093483⟩,
  ⟨3830630,4093429⟩
]

theorem screenB570600Block08544_08576 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08544 screenB570600Boundary08576 screenB570600Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8544 screenB570600Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08576_08608 : List CellEndpoint := [
  ⟨3830573,4093375⟩,
  ⟨3830515,4093321⟩,
  ⟨3830457,4093267⟩,
  ⟨3830399,4093213⟩,
  ⟨3830342,4093159⟩,
  ⟨3830284,4093105⟩,
  ⟨3830226,4093051⟩,
  ⟨3830168,4092997⟩,
  ⟨3830111,4092943⟩,
  ⟨3830053,4092889⟩,
  ⟨3829995,4092835⟩,
  ⟨3829937,4092781⟩,
  ⟨3829880,4092727⟩,
  ⟨3829822,4092673⟩,
  ⟨3829764,4092619⟩,
  ⟨3829707,4092565⟩,
  ⟨3829649,4092511⟩,
  ⟨3829591,4092457⟩,
  ⟨3829533,4092403⟩,
  ⟨3829476,4092349⟩,
  ⟨3829418,4092295⟩,
  ⟨3829360,4092241⟩,
  ⟨3829303,4092187⟩,
  ⟨3829245,4092134⟩,
  ⟨3829187,4092080⟩,
  ⟨3829130,4092026⟩,
  ⟨3829072,4091972⟩,
  ⟨3829015,4091918⟩,
  ⟨3828957,4091864⟩,
  ⟨3828899,4091810⟩,
  ⟨3828842,4091756⟩,
  ⟨3828784,4091702⟩
]

theorem screenB570600Block08576_08608 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08576 screenB570600Boundary08608 screenB570600Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8576 screenB570600Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08608_08640 : List CellEndpoint := [
  ⟨3828727,4091648⟩,
  ⟨3828669,4091595⟩,
  ⟨3828611,4091541⟩,
  ⟨3828554,4091487⟩,
  ⟨3828496,4091433⟩,
  ⟨3828439,4091379⟩,
  ⟨3828381,4091325⟩,
  ⟨3828323,4091272⟩,
  ⟨3828266,4091218⟩,
  ⟨3828208,4091164⟩,
  ⟨3828151,4091110⟩,
  ⟨3828093,4091056⟩,
  ⟨3828036,4091002⟩,
  ⟨3827978,4090949⟩,
  ⟨3827921,4090895⟩,
  ⟨3827863,4090841⟩,
  ⟨3827806,4090787⟩,
  ⟨3827748,4090734⟩,
  ⟨3827691,4090680⟩,
  ⟨3827633,4090626⟩,
  ⟨3827576,4090572⟩,
  ⟨3827518,4090518⟩,
  ⟨3827461,4090465⟩,
  ⟨3827403,4090411⟩,
  ⟨3827346,4090357⟩,
  ⟨3827288,4090304⟩,
  ⟨3827231,4090250⟩,
  ⟨3827174,4090196⟩,
  ⟨3827116,4090142⟩,
  ⟨3827059,4090089⟩,
  ⟨3827001,4090035⟩,
  ⟨3826944,4089981⟩
]

theorem screenB570600Block08608_08640 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08608 screenB570600Boundary08640 screenB570600Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8608 screenB570600Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08640_08672 : List CellEndpoint := [
  ⟨3826886,4089928⟩,
  ⟨3826829,4089874⟩,
  ⟨3826772,4089820⟩,
  ⟨3826714,4089766⟩,
  ⟨3826657,4089713⟩,
  ⟨3826599,4089659⟩,
  ⟨3826542,4089605⟩,
  ⟨3826485,4089552⟩,
  ⟨3826427,4089498⟩,
  ⟨3826370,4089445⟩,
  ⟨3826313,4089391⟩,
  ⟨3826255,4089337⟩,
  ⟨3826198,4089284⟩,
  ⟨3826141,4089230⟩,
  ⟨3826083,4089176⟩,
  ⟨3826026,4089123⟩,
  ⟨3825969,4089069⟩,
  ⟨3825911,4089016⟩,
  ⟨3825854,4088962⟩,
  ⟨3825797,4088908⟩,
  ⟨3825739,4088855⟩,
  ⟨3825682,4088801⟩,
  ⟨3825625,4088748⟩,
  ⟨3825568,4088694⟩,
  ⟨3825510,4088641⟩,
  ⟨3825453,4088587⟩,
  ⟨3825396,4088533⟩,
  ⟨3825338,4088480⟩,
  ⟨3825281,4088426⟩,
  ⟨3825224,4088373⟩,
  ⟨3825167,4088319⟩,
  ⟨3825109,4088266⟩
]

theorem screenB570600Block08640_08672 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08640 screenB570600Boundary08672 screenB570600Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8640 screenB570600Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08672_08704 : List CellEndpoint := [
  ⟨3825052,4088212⟩,
  ⟨3824995,4088159⟩,
  ⟨3824938,4088105⟩,
  ⟨3824881,4088052⟩,
  ⟨3824823,4087998⟩,
  ⟨3824766,4087945⟩,
  ⟨3824709,4087891⟩,
  ⟨3824652,4087838⟩,
  ⟨3824595,4087784⟩,
  ⟨3824537,4087731⟩,
  ⟨3824480,4087677⟩,
  ⟨3824423,4087624⟩,
  ⟨3824366,4087571⟩,
  ⟨3824309,4087517⟩,
  ⟨3824252,4087464⟩,
  ⟨3824194,4087410⟩,
  ⟨3824137,4087357⟩,
  ⟨3824080,4087303⟩,
  ⟨3824023,4087250⟩,
  ⟨3823966,4087197⟩,
  ⟨3823909,4087143⟩,
  ⟨3823852,4087090⟩,
  ⟨3823794,4087036⟩,
  ⟨3823737,4086983⟩,
  ⟨3823680,4086930⟩,
  ⟨3823623,4086876⟩,
  ⟨3823566,4086823⟩,
  ⟨3823509,4086769⟩,
  ⟨3823452,4086716⟩,
  ⟨3823395,4086663⟩,
  ⟨3823338,4086609⟩,
  ⟨3823281,4086556⟩
]

theorem screenB570600Block08672_08704 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08672 screenB570600Boundary08704 screenB570600Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8672 screenB570600Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08704_08736 : List CellEndpoint := [
  ⟨3823224,4086503⟩,
  ⟨3823167,4086449⟩,
  ⟨3823109,4086396⟩,
  ⟨3823052,4086343⟩,
  ⟨3822995,4086289⟩,
  ⟨3822938,4086236⟩,
  ⟨3822881,4086183⟩,
  ⟨3822824,4086129⟩,
  ⟨3822767,4086076⟩,
  ⟨3822710,4086023⟩,
  ⟨3822653,4085970⟩,
  ⟨3822596,4085916⟩,
  ⟨3822539,4085863⟩,
  ⟨3822482,4085810⟩,
  ⟨3822425,4085757⟩,
  ⟨3822368,4085703⟩,
  ⟨3822311,4085650⟩,
  ⟨3822254,4085597⟩,
  ⟨3822197,4085544⟩,
  ⟨3822140,4085490⟩,
  ⟨3822084,4085437⟩,
  ⟨3822027,4085384⟩,
  ⟨3821970,4085331⟩,
  ⟨3821913,4085277⟩,
  ⟨3821856,4085224⟩,
  ⟨3821799,4085171⟩,
  ⟨3821742,4085118⟩,
  ⟨3821685,4085065⟩,
  ⟨3821628,4085011⟩,
  ⟨3821571,4084958⟩,
  ⟨3821514,4084905⟩,
  ⟨3821457,4084852⟩
]

theorem screenB570600Block08704_08736 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08704 screenB570600Boundary08736 screenB570600Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8704 screenB570600Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08736_08768 : List CellEndpoint := [
  ⟨3821401,4084799⟩,
  ⟨3821344,4084746⟩,
  ⟨3821287,4084692⟩,
  ⟨3821230,4084639⟩,
  ⟨3821173,4084586⟩,
  ⟨3821116,4084533⟩,
  ⟨3821059,4084480⟩,
  ⟨3821003,4084427⟩,
  ⟨3820946,4084374⟩,
  ⟨3820889,4084321⟩,
  ⟨3820832,4084267⟩,
  ⟨3820775,4084214⟩,
  ⟨3820718,4084161⟩,
  ⟨3820662,4084108⟩,
  ⟨3820605,4084055⟩,
  ⟨3820548,4084002⟩,
  ⟨3820491,4083949⟩,
  ⟨3820434,4083896⟩,
  ⟨3820378,4083843⟩,
  ⟨3820321,4083790⟩,
  ⟨3820264,4083737⟩,
  ⟨3820207,4083684⟩,
  ⟨3820151,4083631⟩,
  ⟨3820094,4083578⟩,
  ⟨3820037,4083524⟩,
  ⟨3819980,4083471⟩,
  ⟨3819924,4083418⟩,
  ⟨3819867,4083365⟩,
  ⟨3819810,4083312⟩,
  ⟨3819753,4083259⟩,
  ⟨3819697,4083206⟩,
  ⟨3819640,4083153⟩
]

theorem screenB570600Block08736_08768 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08736 screenB570600Boundary08768 screenB570600Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8736 screenB570600Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08768_08800 : List CellEndpoint := [
  ⟨3819583,4083100⟩,
  ⟨3819527,4083047⟩,
  ⟨3819470,4082994⟩,
  ⟨3819413,4082941⟩,
  ⟨3819356,4082889⟩,
  ⟨3819300,4082836⟩,
  ⟨3819243,4082783⟩,
  ⟨3819186,4082730⟩,
  ⟨3819130,4082677⟩,
  ⟨3819073,4082624⟩,
  ⟨3819016,4082571⟩,
  ⟨3818960,4082518⟩,
  ⟨3818903,4082465⟩,
  ⟨3818847,4082412⟩,
  ⟨3818790,4082359⟩,
  ⟨3818733,4082306⟩,
  ⟨3818677,4082253⟩,
  ⟨3818620,4082200⟩,
  ⟨3818563,4082148⟩,
  ⟨3818507,4082095⟩,
  ⟨3818450,4082042⟩,
  ⟨3818394,4081989⟩,
  ⟨3818337,4081936⟩,
  ⟨3818280,4081883⟩,
  ⟨3818224,4081830⟩,
  ⟨3818167,4081777⟩,
  ⟨3818111,4081725⟩,
  ⟨3818054,4081672⟩,
  ⟨3817998,4081619⟩,
  ⟨3817941,4081566⟩,
  ⟨3817885,4081513⟩,
  ⟨3817828,4081460⟩
]

theorem screenB570600Block08768_08800 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08768 screenB570600Boundary08800 screenB570600Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8768 screenB570600Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08800_08832 : List CellEndpoint := [
  ⟨3817771,4081408⟩,
  ⟨3817715,4081355⟩,
  ⟨3817658,4081302⟩,
  ⟨3817602,4081249⟩,
  ⟨3817545,4081196⟩,
  ⟨3817489,4081144⟩,
  ⟨3817432,4081091⟩,
  ⟨3817376,4081038⟩,
  ⟨3817319,4080985⟩,
  ⟨3817263,4080932⟩,
  ⟨3817206,4080880⟩,
  ⟨3817150,4080827⟩,
  ⟨3817093,4080774⟩,
  ⟨3817037,4080721⟩,
  ⟨3816981,4080669⟩,
  ⟨3816924,4080616⟩,
  ⟨3816868,4080563⟩,
  ⟨3816811,4080511⟩,
  ⟨3816755,4080458⟩,
  ⟨3816698,4080405⟩,
  ⟨3816642,4080352⟩,
  ⟨3816586,4080300⟩,
  ⟨3816529,4080247⟩,
  ⟨3816473,4080194⟩,
  ⟨3816416,4080142⟩,
  ⟨3816360,4080089⟩,
  ⟨3816304,4080036⟩,
  ⟨3816247,4079984⟩,
  ⟨3816191,4079931⟩,
  ⟨3816134,4079878⟩,
  ⟨3816078,4079826⟩,
  ⟨3816022,4079773⟩
]

theorem screenB570600Block08800_08832 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08800 screenB570600Boundary08832 screenB570600Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8800 screenB570600Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08832_08864 : List CellEndpoint := [
  ⟨3815965,4079720⟩,
  ⟨3815909,4079668⟩,
  ⟨3815853,4079615⟩,
  ⟨3815796,4079562⟩,
  ⟨3815740,4079510⟩,
  ⟨3815684,4079457⟩,
  ⟨3815627,4079405⟩,
  ⟨3815571,4079352⟩,
  ⟨3815515,4079299⟩,
  ⟨3815458,4079247⟩,
  ⟨3815402,4079194⟩,
  ⟨3815346,4079142⟩,
  ⟨3815289,4079089⟩,
  ⟨3815233,4079036⟩,
  ⟨3815177,4078984⟩,
  ⟨3815120,4078931⟩,
  ⟨3815064,4078879⟩,
  ⟨3815008,4078826⟩,
  ⟨3814952,4078774⟩,
  ⟨3814895,4078721⟩,
  ⟨3814839,4078669⟩,
  ⟨3814783,4078616⟩,
  ⟨3814727,4078563⟩,
  ⟨3814670,4078511⟩,
  ⟨3814614,4078458⟩,
  ⟨3814558,4078406⟩,
  ⟨3814502,4078353⟩,
  ⟨3814446,4078301⟩,
  ⟨3814389,4078248⟩,
  ⟨3814333,4078196⟩,
  ⟨3814277,4078143⟩,
  ⟨3814221,4078091⟩
]

theorem screenB570600Block08832_08864 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08832 screenB570600Boundary08864 screenB570600Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8832 screenB570600Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08864_08896 : List CellEndpoint := [
  ⟨3814165,4078038⟩,
  ⟨3814108,4077986⟩,
  ⟨3814052,4077934⟩,
  ⟨3813996,4077881⟩,
  ⟨3813940,4077829⟩,
  ⟨3813884,4077776⟩,
  ⟨3813828,4077724⟩,
  ⟨3813771,4077671⟩,
  ⟨3813715,4077619⟩,
  ⟨3813659,4077566⟩,
  ⟨3813603,4077514⟩,
  ⟨3813547,4077462⟩,
  ⟨3813491,4077409⟩,
  ⟨3813435,4077357⟩,
  ⟨3813378,4077304⟩,
  ⟨3813322,4077252⟩,
  ⟨3813266,4077200⟩,
  ⟨3813210,4077147⟩,
  ⟨3813154,4077095⟩,
  ⟨3813098,4077042⟩,
  ⟨3813042,4076990⟩,
  ⟨3812986,4076938⟩,
  ⟨3812930,4076885⟩,
  ⟨3812874,4076833⟩,
  ⟨3812818,4076781⟩,
  ⟨3812762,4076728⟩,
  ⟨3812705,4076676⟩,
  ⟨3812649,4076624⟩,
  ⟨3812593,4076571⟩,
  ⟨3812537,4076519⟩,
  ⟨3812481,4076467⟩,
  ⟨3812425,4076414⟩
]

theorem screenB570600Block08864_08896 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08864 screenB570600Boundary08896 screenB570600Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8864 screenB570600Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08896_08928 : List CellEndpoint := [
  ⟨3812369,4076362⟩,
  ⟨3812313,4076310⟩,
  ⟨3812257,4076257⟩,
  ⟨3812201,4076205⟩,
  ⟨3812145,4076153⟩,
  ⟨3812089,4076101⟩,
  ⟨3812033,4076048⟩,
  ⟨3811977,4075996⟩,
  ⟨3811921,4075944⟩,
  ⟨3811865,4075892⟩,
  ⟨3811809,4075839⟩,
  ⟨3811753,4075787⟩,
  ⟨3811697,4075735⟩,
  ⟨3811642,4075683⟩,
  ⟨3811586,4075630⟩,
  ⟨3811530,4075578⟩,
  ⟨3811474,4075526⟩,
  ⟨3811418,4075474⟩,
  ⟨3811362,4075421⟩,
  ⟨3811306,4075369⟩,
  ⟨3811250,4075317⟩,
  ⟨3811194,4075265⟩,
  ⟨3811138,4075213⟩,
  ⟨3811082,4075161⟩,
  ⟨3811026,4075108⟩,
  ⟨3810970,4075056⟩,
  ⟨3810915,4075004⟩,
  ⟨3810859,4074952⟩,
  ⟨3810803,4074900⟩,
  ⟨3810747,4074848⟩,
  ⟨3810691,4074795⟩,
  ⟨3810635,4074743⟩
]

theorem screenB570600Block08896_08928 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08896 screenB570600Boundary08928 screenB570600Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8896 screenB570600Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08928_08960 : List CellEndpoint := [
  ⟨3810579,4074691⟩,
  ⟨3810524,4074639⟩,
  ⟨3810468,4074587⟩,
  ⟨3810412,4074535⟩,
  ⟨3810356,4074483⟩,
  ⟨3810300,4074430⟩,
  ⟨3810244,4074378⟩,
  ⟨3810189,4074326⟩,
  ⟨3810133,4074274⟩,
  ⟨3810077,4074222⟩,
  ⟨3810021,4074170⟩,
  ⟨3809965,4074118⟩,
  ⟨3809910,4074066⟩,
  ⟨3809854,4074014⟩,
  ⟨3809798,4073962⟩,
  ⟨3809742,4073910⟩,
  ⟨3809686,4073858⟩,
  ⟨3809631,4073806⟩,
  ⟨3809575,4073754⟩,
  ⟨3809519,4073701⟩,
  ⟨3809463,4073649⟩,
  ⟨3809408,4073597⟩,
  ⟨3809352,4073545⟩,
  ⟨3809296,4073493⟩,
  ⟨3809241,4073441⟩,
  ⟨3809185,4073389⟩,
  ⟨3809129,4073337⟩,
  ⟨3809073,4073285⟩,
  ⟨3809018,4073233⟩,
  ⟨3808962,4073181⟩,
  ⟨3808906,4073129⟩,
  ⟨3808851,4073077⟩
]

theorem screenB570600Block08928_08960 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08928 screenB570600Boundary08960 screenB570600Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8928 screenB570600Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08960_08992 : List CellEndpoint := [
  ⟨3808795,4073025⟩,
  ⟨3808739,4072974⟩,
  ⟨3808684,4072922⟩,
  ⟨3808628,4072870⟩,
  ⟨3808572,4072818⟩,
  ⟨3808517,4072766⟩,
  ⟨3808461,4072714⟩,
  ⟨3808405,4072662⟩,
  ⟨3808350,4072610⟩,
  ⟨3808294,4072558⟩,
  ⟨3808238,4072506⟩,
  ⟨3808183,4072454⟩,
  ⟨3808127,4072402⟩,
  ⟨3808072,4072350⟩,
  ⟨3808016,4072298⟩,
  ⟨3807960,4072247⟩,
  ⟨3807905,4072195⟩,
  ⟨3807849,4072143⟩,
  ⟨3807794,4072091⟩,
  ⟨3807738,4072039⟩,
  ⟨3807682,4071987⟩,
  ⟨3807627,4071935⟩,
  ⟨3807571,4071883⟩,
  ⟨3807516,4071832⟩,
  ⟨3807460,4071780⟩,
  ⟨3807405,4071728⟩,
  ⟨3807349,4071676⟩,
  ⟨3807294,4071624⟩,
  ⟨3807238,4071572⟩,
  ⟨3807182,4071521⟩,
  ⟨3807127,4071469⟩,
  ⟨3807071,4071417⟩
]

theorem screenB570600Block08960_08992 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08960 screenB570600Boundary08992 screenB570600Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8960 screenB570600Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08992_09024 : List CellEndpoint := [
  ⟨3807016,4071365⟩,
  ⟨3806960,4071313⟩,
  ⟨3806905,4071262⟩,
  ⟨3806849,4071210⟩,
  ⟨3806794,4071158⟩,
  ⟨3806738,4071106⟩,
  ⟨3806683,4071054⟩,
  ⟨3806627,4071003⟩,
  ⟨3806572,4070951⟩,
  ⟨3806516,4070899⟩,
  ⟨3806461,4070847⟩,
  ⟨3806406,4070796⟩,
  ⟨3806350,4070744⟩,
  ⟨3806295,4070692⟩,
  ⟨3806239,4070640⟩,
  ⟨3806184,4070589⟩,
  ⟨3806128,4070537⟩,
  ⟨3806073,4070485⟩,
  ⟨3806017,4070434⟩,
  ⟨3805962,4070382⟩,
  ⟨3805907,4070330⟩,
  ⟨3805851,4070278⟩,
  ⟨3805796,4070227⟩,
  ⟨3805740,4070175⟩,
  ⟨3805685,4070123⟩,
  ⟨3805630,4070072⟩,
  ⟨3805574,4070020⟩,
  ⟨3805519,4069968⟩,
  ⟨3805463,4069917⟩,
  ⟨3805408,4069865⟩,
  ⟨3805353,4069813⟩,
  ⟨3805297,4069762⟩
]

theorem screenB570600Block08992_09024 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08992 screenB570600Boundary09024 screenB570600Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8992 screenB570600Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09024_09056 : List CellEndpoint := [
  ⟨3805242,4069710⟩,
  ⟨3805187,4069659⟩,
  ⟨3805131,4069607⟩,
  ⟨3805076,4069555⟩,
  ⟨3805021,4069504⟩,
  ⟨3804965,4069452⟩,
  ⟨3804910,4069400⟩,
  ⟨3804855,4069349⟩,
  ⟨3804799,4069297⟩,
  ⟨3804744,4069246⟩,
  ⟨3804689,4069194⟩,
  ⟨3804633,4069142⟩,
  ⟨3804578,4069091⟩,
  ⟨3804523,4069039⟩,
  ⟨3804468,4068988⟩,
  ⟨3804412,4068936⟩,
  ⟨3804357,4068885⟩,
  ⟨3804302,4068833⟩,
  ⟨3804247,4068782⟩,
  ⟨3804191,4068730⟩,
  ⟨3804136,4068678⟩,
  ⟨3804081,4068627⟩,
  ⟨3804026,4068575⟩,
  ⟨3803970,4068524⟩,
  ⟨3803915,4068472⟩,
  ⟨3803860,4068421⟩,
  ⟨3803805,4068369⟩,
  ⟨3803749,4068318⟩,
  ⟨3803694,4068266⟩,
  ⟨3803639,4068215⟩,
  ⟨3803584,4068163⟩,
  ⟨3803529,4068112⟩
]

theorem screenB570600Block09024_09056 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09024 screenB570600Boundary09056 screenB570600Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9024 screenB570600Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09056_09088 : List CellEndpoint := [
  ⟨3803473,4068060⟩,
  ⟨3803418,4068009⟩,
  ⟨3803363,4067957⟩,
  ⟨3803308,4067906⟩,
  ⟨3803253,4067855⟩,
  ⟨3803198,4067803⟩,
  ⟨3803142,4067752⟩,
  ⟨3803087,4067700⟩,
  ⟨3803032,4067649⟩,
  ⟨3802977,4067597⟩,
  ⟨3802922,4067546⟩,
  ⟨3802867,4067494⟩,
  ⟨3802812,4067443⟩,
  ⟨3802756,4067392⟩,
  ⟨3802701,4067340⟩,
  ⟨3802646,4067289⟩,
  ⟨3802591,4067237⟩,
  ⟨3802536,4067186⟩,
  ⟨3802481,4067135⟩,
  ⟨3802426,4067083⟩,
  ⟨3802371,4067032⟩,
  ⟨3802316,4066981⟩,
  ⟨3802261,4066929⟩,
  ⟨3802206,4066878⟩,
  ⟨3802150,4066826⟩,
  ⟨3802095,4066775⟩,
  ⟨3802040,4066724⟩,
  ⟨3801985,4066672⟩,
  ⟨3801930,4066621⟩,
  ⟨3801875,4066570⟩,
  ⟨3801820,4066518⟩,
  ⟨3801765,4066467⟩
]

theorem screenB570600Block09056_09088 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09056 screenB570600Boundary09088 screenB570600Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9056 screenB570600Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09088_09120 : List CellEndpoint := [
  ⟨3801710,4066416⟩,
  ⟨3801655,4066365⟩,
  ⟨3801600,4066313⟩,
  ⟨3801545,4066262⟩,
  ⟨3801490,4066211⟩,
  ⟨3801435,4066159⟩,
  ⟨3801380,4066108⟩,
  ⟨3801325,4066057⟩,
  ⟨3801270,4066006⟩,
  ⟨3801215,4065954⟩,
  ⟨3801160,4065903⟩,
  ⟨3801105,4065852⟩,
  ⟨3801050,4065800⟩,
  ⟨3800995,4065749⟩,
  ⟨3800940,4065698⟩,
  ⟨3800885,4065647⟩,
  ⟨3800830,4065596⟩,
  ⟨3800775,4065544⟩,
  ⟨3800721,4065493⟩,
  ⟨3800666,4065442⟩,
  ⟨3800611,4065391⟩,
  ⟨3800556,4065339⟩,
  ⟨3800501,4065288⟩,
  ⟨3800446,4065237⟩,
  ⟨3800391,4065186⟩,
  ⟨3800336,4065135⟩,
  ⟨3800281,4065083⟩,
  ⟨3800226,4065032⟩,
  ⟨3800171,4064981⟩,
  ⟨3800117,4064930⟩,
  ⟨3800062,4064879⟩,
  ⟨3800007,4064828⟩
]

theorem screenB570600Block09088_09120 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09088 screenB570600Boundary09120 screenB570600Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9088 screenB570600Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09120_09152 : List CellEndpoint := [
  ⟨3799952,4064776⟩,
  ⟨3799897,4064725⟩,
  ⟨3799842,4064674⟩,
  ⟨3799787,4064623⟩,
  ⟨3799733,4064572⟩,
  ⟨3799678,4064521⟩,
  ⟨3799623,4064470⟩,
  ⟨3799568,4064419⟩,
  ⟨3799513,4064367⟩,
  ⟨3799458,4064316⟩,
  ⟨3799404,4064265⟩,
  ⟨3799349,4064214⟩,
  ⟨3799294,4064163⟩,
  ⟨3799239,4064112⟩,
  ⟨3799184,4064061⟩,
  ⟨3799130,4064010⟩,
  ⟨3799075,4063959⟩,
  ⟨3799020,4063908⟩,
  ⟨3798965,4063857⟩,
  ⟨3798910,4063806⟩,
  ⟨3798856,4063755⟩,
  ⟨3798801,4063703⟩,
  ⟨3798746,4063652⟩,
  ⟨3798691,4063601⟩,
  ⟨3798637,4063550⟩,
  ⟨3798582,4063499⟩,
  ⟨3798527,4063448⟩,
  ⟨3798473,4063397⟩,
  ⟨3798418,4063346⟩,
  ⟨3798363,4063295⟩,
  ⟨3798308,4063244⟩,
  ⟨3798254,4063193⟩
]

theorem screenB570600Block09120_09152 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09120 screenB570600Boundary09152 screenB570600Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9120 screenB570600Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09152_09184 : List CellEndpoint := [
  ⟨3798199,4063142⟩,
  ⟨3798144,4063091⟩,
  ⟨3798090,4063040⟩,
  ⟨3798035,4062989⟩,
  ⟨3797980,4062938⟩,
  ⟨3797925,4062887⟩,
  ⟨3797871,4062836⟩,
  ⟨3797816,4062785⟩,
  ⟨3797761,4062735⟩,
  ⟨3797707,4062684⟩,
  ⟨3797652,4062633⟩,
  ⟨3797597,4062582⟩,
  ⟨3797543,4062531⟩,
  ⟨3797488,4062480⟩,
  ⟨3797434,4062429⟩,
  ⟨3797379,4062378⟩,
  ⟨3797324,4062327⟩,
  ⟨3797270,4062276⟩,
  ⟨3797215,4062225⟩,
  ⟨3797160,4062174⟩,
  ⟨3797106,4062123⟩,
  ⟨3797051,4062073⟩,
  ⟨3796997,4062022⟩,
  ⟨3796942,4061971⟩,
  ⟨3796887,4061920⟩,
  ⟨3796833,4061869⟩,
  ⟨3796778,4061818⟩,
  ⟨3796724,4061767⟩,
  ⟨3796669,4061717⟩,
  ⟨3796615,4061666⟩,
  ⟨3796560,4061615⟩,
  ⟨3796506,4061564⟩
]

theorem screenB570600Block09152_09184 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09152 screenB570600Boundary09184 screenB570600Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9152 screenB570600Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows09184_09216 : List CellEndpoint := [
  ⟨3796451,4061513⟩,
  ⟨3796396,4061462⟩,
  ⟨3796342,4061412⟩,
  ⟨3796287,4061361⟩,
  ⟨3796233,4061310⟩,
  ⟨3796178,4061259⟩,
  ⟨3796124,4061208⟩,
  ⟨3796069,4061157⟩,
  ⟨3796015,4061107⟩,
  ⟨3795960,4061056⟩,
  ⟨3795906,4061005⟩,
  ⟨3795851,4060954⟩,
  ⟨3795797,4060904⟩,
  ⟨3795742,4060853⟩,
  ⟨3795688,4060802⟩,
  ⟨3795633,4060751⟩,
  ⟨3795579,4060701⟩,
  ⟨3795525,4060650⟩,
  ⟨3795470,4060599⟩,
  ⟨3795416,4060548⟩,
  ⟨3795361,4060498⟩,
  ⟨3795307,4060447⟩,
  ⟨3795252,4060396⟩,
  ⟨3795198,4060345⟩,
  ⟨3795143,4060295⟩,
  ⟨3795089,4060244⟩,
  ⟨3795035,4060193⟩,
  ⟨3794980,4060143⟩,
  ⟨3794926,4060092⟩,
  ⟨3794871,4060041⟩,
  ⟨3794817,4059990⟩,
  ⟨3794763,4059940⟩
]

theorem screenB570600Block09184_09216 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09184 screenB570600Boundary09216 screenB570600Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 9184 screenB570600Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08192_08256 : List CellEndpoint := screenB570600Rows08192_08224++screenB570600Rows08224_08256
theorem screenB570600Block08192_08256 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08192 screenB570600Boundary08256 screenB570600Rows08192_08256 :=
  screenB570600Block08192_08224.append screenB570600Block08224_08256

def screenB570600Rows08256_08320 : List CellEndpoint := screenB570600Rows08256_08288++screenB570600Rows08288_08320
theorem screenB570600Block08256_08320 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08256 screenB570600Boundary08320 screenB570600Rows08256_08320 :=
  screenB570600Block08256_08288.append screenB570600Block08288_08320

def screenB570600Rows08192_08320 : List CellEndpoint := screenB570600Rows08192_08256++screenB570600Rows08256_08320
theorem screenB570600Block08192_08320 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08192 screenB570600Boundary08320 screenB570600Rows08192_08320 :=
  screenB570600Block08192_08256.append screenB570600Block08256_08320

def screenB570600Rows08320_08384 : List CellEndpoint := screenB570600Rows08320_08352++screenB570600Rows08352_08384
theorem screenB570600Block08320_08384 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08320 screenB570600Boundary08384 screenB570600Rows08320_08384 :=
  screenB570600Block08320_08352.append screenB570600Block08352_08384

def screenB570600Rows08384_08448 : List CellEndpoint := screenB570600Rows08384_08416++screenB570600Rows08416_08448
theorem screenB570600Block08384_08448 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08384 screenB570600Boundary08448 screenB570600Rows08384_08448 :=
  screenB570600Block08384_08416.append screenB570600Block08416_08448

def screenB570600Rows08320_08448 : List CellEndpoint := screenB570600Rows08320_08384++screenB570600Rows08384_08448
theorem screenB570600Block08320_08448 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08320 screenB570600Boundary08448 screenB570600Rows08320_08448 :=
  screenB570600Block08320_08384.append screenB570600Block08384_08448

def screenB570600Rows08192_08448 : List CellEndpoint := screenB570600Rows08192_08320++screenB570600Rows08320_08448
theorem screenB570600Block08192_08448 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08192 screenB570600Boundary08448 screenB570600Rows08192_08448 :=
  screenB570600Block08192_08320.append screenB570600Block08320_08448

def screenB570600Rows08448_08512 : List CellEndpoint := screenB570600Rows08448_08480++screenB570600Rows08480_08512
theorem screenB570600Block08448_08512 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08448 screenB570600Boundary08512 screenB570600Rows08448_08512 :=
  screenB570600Block08448_08480.append screenB570600Block08480_08512

def screenB570600Rows08512_08576 : List CellEndpoint := screenB570600Rows08512_08544++screenB570600Rows08544_08576
theorem screenB570600Block08512_08576 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08512 screenB570600Boundary08576 screenB570600Rows08512_08576 :=
  screenB570600Block08512_08544.append screenB570600Block08544_08576

def screenB570600Rows08448_08576 : List CellEndpoint := screenB570600Rows08448_08512++screenB570600Rows08512_08576
theorem screenB570600Block08448_08576 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08448 screenB570600Boundary08576 screenB570600Rows08448_08576 :=
  screenB570600Block08448_08512.append screenB570600Block08512_08576

def screenB570600Rows08576_08640 : List CellEndpoint := screenB570600Rows08576_08608++screenB570600Rows08608_08640
theorem screenB570600Block08576_08640 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08576 screenB570600Boundary08640 screenB570600Rows08576_08640 :=
  screenB570600Block08576_08608.append screenB570600Block08608_08640

def screenB570600Rows08640_08704 : List CellEndpoint := screenB570600Rows08640_08672++screenB570600Rows08672_08704
theorem screenB570600Block08640_08704 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08640 screenB570600Boundary08704 screenB570600Rows08640_08704 :=
  screenB570600Block08640_08672.append screenB570600Block08672_08704

def screenB570600Rows08576_08704 : List CellEndpoint := screenB570600Rows08576_08640++screenB570600Rows08640_08704
theorem screenB570600Block08576_08704 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08576 screenB570600Boundary08704 screenB570600Rows08576_08704 :=
  screenB570600Block08576_08640.append screenB570600Block08640_08704

def screenB570600Rows08448_08704 : List CellEndpoint := screenB570600Rows08448_08576++screenB570600Rows08576_08704
theorem screenB570600Block08448_08704 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08448 screenB570600Boundary08704 screenB570600Rows08448_08704 :=
  screenB570600Block08448_08576.append screenB570600Block08576_08704

def screenB570600Rows08192_08704 : List CellEndpoint := screenB570600Rows08192_08448++screenB570600Rows08448_08704
theorem screenB570600Block08192_08704 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08192 screenB570600Boundary08704 screenB570600Rows08192_08704 :=
  screenB570600Block08192_08448.append screenB570600Block08448_08704

def screenB570600Rows08704_08768 : List CellEndpoint := screenB570600Rows08704_08736++screenB570600Rows08736_08768
theorem screenB570600Block08704_08768 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08704 screenB570600Boundary08768 screenB570600Rows08704_08768 :=
  screenB570600Block08704_08736.append screenB570600Block08736_08768

def screenB570600Rows08768_08832 : List CellEndpoint := screenB570600Rows08768_08800++screenB570600Rows08800_08832
theorem screenB570600Block08768_08832 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08768 screenB570600Boundary08832 screenB570600Rows08768_08832 :=
  screenB570600Block08768_08800.append screenB570600Block08800_08832

def screenB570600Rows08704_08832 : List CellEndpoint := screenB570600Rows08704_08768++screenB570600Rows08768_08832
theorem screenB570600Block08704_08832 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08704 screenB570600Boundary08832 screenB570600Rows08704_08832 :=
  screenB570600Block08704_08768.append screenB570600Block08768_08832

def screenB570600Rows08832_08896 : List CellEndpoint := screenB570600Rows08832_08864++screenB570600Rows08864_08896
theorem screenB570600Block08832_08896 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08832 screenB570600Boundary08896 screenB570600Rows08832_08896 :=
  screenB570600Block08832_08864.append screenB570600Block08864_08896

def screenB570600Rows08896_08960 : List CellEndpoint := screenB570600Rows08896_08928++screenB570600Rows08928_08960
theorem screenB570600Block08896_08960 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08896 screenB570600Boundary08960 screenB570600Rows08896_08960 :=
  screenB570600Block08896_08928.append screenB570600Block08928_08960

def screenB570600Rows08832_08960 : List CellEndpoint := screenB570600Rows08832_08896++screenB570600Rows08896_08960
theorem screenB570600Block08832_08960 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08832 screenB570600Boundary08960 screenB570600Rows08832_08960 :=
  screenB570600Block08832_08896.append screenB570600Block08896_08960

def screenB570600Rows08704_08960 : List CellEndpoint := screenB570600Rows08704_08832++screenB570600Rows08832_08960
theorem screenB570600Block08704_08960 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08704 screenB570600Boundary08960 screenB570600Rows08704_08960 :=
  screenB570600Block08704_08832.append screenB570600Block08832_08960

def screenB570600Rows08960_09024 : List CellEndpoint := screenB570600Rows08960_08992++screenB570600Rows08992_09024
theorem screenB570600Block08960_09024 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08960 screenB570600Boundary09024 screenB570600Rows08960_09024 :=
  screenB570600Block08960_08992.append screenB570600Block08992_09024

def screenB570600Rows09024_09088 : List CellEndpoint := screenB570600Rows09024_09056++screenB570600Rows09056_09088
theorem screenB570600Block09024_09088 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09024 screenB570600Boundary09088 screenB570600Rows09024_09088 :=
  screenB570600Block09024_09056.append screenB570600Block09056_09088

def screenB570600Rows08960_09088 : List CellEndpoint := screenB570600Rows08960_09024++screenB570600Rows09024_09088
theorem screenB570600Block08960_09088 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08960 screenB570600Boundary09088 screenB570600Rows08960_09088 :=
  screenB570600Block08960_09024.append screenB570600Block09024_09088

def screenB570600Rows09088_09152 : List CellEndpoint := screenB570600Rows09088_09120++screenB570600Rows09120_09152
theorem screenB570600Block09088_09152 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09088 screenB570600Boundary09152 screenB570600Rows09088_09152 :=
  screenB570600Block09088_09120.append screenB570600Block09120_09152

def screenB570600Rows09152_09216 : List CellEndpoint := screenB570600Rows09152_09184++screenB570600Rows09184_09216
theorem screenB570600Block09152_09216 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09152 screenB570600Boundary09216 screenB570600Rows09152_09216 :=
  screenB570600Block09152_09184.append screenB570600Block09184_09216

def screenB570600Rows09088_09216 : List CellEndpoint := screenB570600Rows09088_09152++screenB570600Rows09152_09216
theorem screenB570600Block09088_09216 : GridCertificateBlock screenB570600Parameters screenB570600Boundary09088 screenB570600Boundary09216 screenB570600Rows09088_09216 :=
  screenB570600Block09088_09152.append screenB570600Block09152_09216

def screenB570600Rows08960_09216 : List CellEndpoint := screenB570600Rows08960_09088++screenB570600Rows09088_09216
theorem screenB570600Block08960_09216 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08960 screenB570600Boundary09216 screenB570600Rows08960_09216 :=
  screenB570600Block08960_09088.append screenB570600Block09088_09216

def screenB570600Rows08704_09216 : List CellEndpoint := screenB570600Rows08704_08960++screenB570600Rows08960_09216
theorem screenB570600Block08704_09216 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08704 screenB570600Boundary09216 screenB570600Rows08704_09216 :=
  screenB570600Block08704_08960.append screenB570600Block08960_09216

def screenB570600Rows08192_09216 : List CellEndpoint := screenB570600Rows08192_08704++screenB570600Rows08704_09216
theorem screenB570600Block08192_09216 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08192 screenB570600Boundary09216 screenB570600Rows08192_09216 :=
  screenB570600Block08192_08704.append screenB570600Block08704_09216

end V8.RealModel.ScreenGrid
