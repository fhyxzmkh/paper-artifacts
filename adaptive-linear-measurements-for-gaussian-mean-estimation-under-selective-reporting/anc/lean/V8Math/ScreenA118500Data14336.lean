import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows14336_14368 : List CellEndpoint := [
  ⟨3095955,3418164⟩,
  ⟨3095911,3418126⟩,
  ⟨3095868,3418088⟩,
  ⟨3095824,3418050⟩,
  ⟨3095780,3418012⟩,
  ⟨3095737,3417974⟩,
  ⟨3095693,3417936⟩,
  ⟨3095649,3417898⟩,
  ⟨3095606,3417860⟩,
  ⟨3095562,3417822⟩,
  ⟨3095519,3417784⟩,
  ⟨3095475,3417746⟩,
  ⟨3095431,3417708⟩,
  ⟨3095388,3417670⟩,
  ⟨3095344,3417632⟩,
  ⟨3095300,3417594⟩,
  ⟨3095257,3417556⟩,
  ⟨3095213,3417518⟩,
  ⟨3095170,3417481⟩,
  ⟨3095126,3417443⟩,
  ⟨3095082,3417405⟩,
  ⟨3095039,3417367⟩,
  ⟨3094995,3417329⟩,
  ⟨3094952,3417291⟩,
  ⟨3094908,3417253⟩,
  ⟨3094864,3417215⟩,
  ⟨3094821,3417177⟩,
  ⟨3094777,3417139⟩,
  ⟨3094734,3417101⟩,
  ⟨3094690,3417063⟩,
  ⟨3094647,3417026⟩,
  ⟨3094603,3416988⟩
]

theorem screenA118500Block14336_14368 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14336 screenA118500Boundary14368 screenA118500Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14336 screenA118500Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14368_14400 : List CellEndpoint := [
  ⟨3094559,3416950⟩,
  ⟨3094516,3416912⟩,
  ⟨3094472,3416874⟩,
  ⟨3094429,3416836⟩,
  ⟨3094385,3416798⟩,
  ⟨3094342,3416760⟩,
  ⟨3094298,3416722⟩,
  ⟨3094254,3416685⟩,
  ⟨3094211,3416647⟩,
  ⟨3094167,3416609⟩,
  ⟨3094124,3416571⟩,
  ⟨3094080,3416533⟩,
  ⟨3094037,3416495⟩,
  ⟨3093993,3416457⟩,
  ⟨3093950,3416419⟩,
  ⟨3093906,3416382⟩,
  ⟨3093862,3416344⟩,
  ⟨3093819,3416306⟩,
  ⟨3093775,3416268⟩,
  ⟨3093732,3416230⟩,
  ⟨3093688,3416192⟩,
  ⟨3093645,3416154⟩,
  ⟨3093601,3416117⟩,
  ⟨3093558,3416079⟩,
  ⟨3093514,3416041⟩,
  ⟨3093471,3416003⟩,
  ⟨3093427,3415965⟩,
  ⟨3093384,3415927⟩,
  ⟨3093340,3415890⟩,
  ⟨3093297,3415852⟩,
  ⟨3093253,3415814⟩,
  ⟨3093210,3415776⟩
]

theorem screenA118500Block14368_14400 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14368 screenA118500Boundary14400 screenA118500Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14368 screenA118500Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14400_14432 : List CellEndpoint := [
  ⟨3093166,3415738⟩,
  ⟨3093123,3415700⟩,
  ⟨3093079,3415663⟩,
  ⟨3093036,3415625⟩,
  ⟨3092992,3415587⟩,
  ⟨3092949,3415549⟩,
  ⟨3092905,3415511⟩,
  ⟨3092862,3415474⟩,
  ⟨3092818,3415436⟩,
  ⟨3092775,3415398⟩,
  ⟨3092731,3415360⟩,
  ⟨3092688,3415322⟩,
  ⟨3092644,3415285⟩,
  ⟨3092601,3415247⟩,
  ⟨3092557,3415209⟩,
  ⟨3092514,3415171⟩,
  ⟨3092470,3415133⟩,
  ⟨3092427,3415096⟩,
  ⟨3092383,3415058⟩,
  ⟨3092340,3415020⟩,
  ⟨3092297,3414982⟩,
  ⟨3092253,3414944⟩,
  ⟨3092210,3414907⟩,
  ⟨3092166,3414869⟩,
  ⟨3092123,3414831⟩,
  ⟨3092079,3414793⟩,
  ⟨3092036,3414756⟩,
  ⟨3091992,3414718⟩,
  ⟨3091949,3414680⟩,
  ⟨3091906,3414642⟩,
  ⟨3091862,3414605⟩,
  ⟨3091819,3414567⟩
]

theorem screenA118500Block14400_14432 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14400 screenA118500Boundary14432 screenA118500Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14400 screenA118500Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14432_14464 : List CellEndpoint := [
  ⟨3091775,3414529⟩,
  ⟨3091732,3414491⟩,
  ⟨3091688,3414454⟩,
  ⟨3091645,3414416⟩,
  ⟨3091602,3414378⟩,
  ⟨3091558,3414340⟩,
  ⟨3091515,3414303⟩,
  ⟨3091471,3414265⟩,
  ⟨3091428,3414227⟩,
  ⟨3091384,3414189⟩,
  ⟨3091341,3414152⟩,
  ⟨3091298,3414114⟩,
  ⟨3091254,3414076⟩,
  ⟨3091211,3414039⟩,
  ⟨3091167,3414001⟩,
  ⟨3091124,3413963⟩,
  ⟨3091081,3413925⟩,
  ⟨3091037,3413888⟩,
  ⟨3090994,3413850⟩,
  ⟨3090950,3413812⟩,
  ⟨3090907,3413775⟩,
  ⟨3090864,3413737⟩,
  ⟨3090820,3413699⟩,
  ⟨3090777,3413661⟩,
  ⟨3090733,3413624⟩,
  ⟨3090690,3413586⟩,
  ⟨3090647,3413548⟩,
  ⟨3090603,3413511⟩,
  ⟨3090560,3413473⟩,
  ⟨3090517,3413435⟩,
  ⟨3090473,3413398⟩,
  ⟨3090430,3413360⟩
]

theorem screenA118500Block14432_14464 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14432 screenA118500Boundary14464 screenA118500Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14432 screenA118500Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14464_14496 : List CellEndpoint := [
  ⟨3090387,3413322⟩,
  ⟨3090343,3413285⟩,
  ⟨3090300,3413247⟩,
  ⟨3090256,3413209⟩,
  ⟨3090213,3413171⟩,
  ⟨3090170,3413134⟩,
  ⟨3090126,3413096⟩,
  ⟨3090083,3413058⟩,
  ⟨3090040,3413021⟩,
  ⟨3089996,3412983⟩,
  ⟨3089953,3412946⟩,
  ⟨3089910,3412908⟩,
  ⟨3089866,3412870⟩,
  ⟨3089823,3412833⟩,
  ⟨3089780,3412795⟩,
  ⟨3089736,3412757⟩,
  ⟨3089693,3412720⟩,
  ⟨3089650,3412682⟩,
  ⟨3089606,3412644⟩,
  ⟨3089563,3412607⟩,
  ⟨3089520,3412569⟩,
  ⟨3089476,3412531⟩,
  ⟨3089433,3412494⟩,
  ⟨3089390,3412456⟩,
  ⟨3089347,3412419⟩,
  ⟨3089303,3412381⟩,
  ⟨3089260,3412343⟩,
  ⟨3089217,3412306⟩,
  ⟨3089173,3412268⟩,
  ⟨3089130,3412230⟩,
  ⟨3089087,3412193⟩,
  ⟨3089043,3412155⟩
]

theorem screenA118500Block14464_14496 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14464 screenA118500Boundary14496 screenA118500Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14464 screenA118500Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14496_14528 : List CellEndpoint := [
  ⟨3089000,3412118⟩,
  ⟨3088957,3412080⟩,
  ⟨3088914,3412042⟩,
  ⟨3088870,3412005⟩,
  ⟨3088827,3411967⟩,
  ⟨3088784,3411930⟩,
  ⟨3088740,3411892⟩,
  ⟨3088697,3411854⟩,
  ⟨3088654,3411817⟩,
  ⟨3088611,3411779⟩,
  ⟨3088567,3411742⟩,
  ⟨3088524,3411704⟩,
  ⟨3088481,3411666⟩,
  ⟨3088437,3411629⟩,
  ⟨3088394,3411591⟩,
  ⟨3088351,3411554⟩,
  ⟨3088308,3411516⟩,
  ⟨3088264,3411479⟩,
  ⟨3088221,3411441⟩,
  ⟨3088178,3411403⟩,
  ⟨3088135,3411366⟩,
  ⟨3088091,3411328⟩,
  ⟨3088048,3411291⟩,
  ⟨3088005,3411253⟩,
  ⟨3087962,3411216⟩,
  ⟨3087918,3411178⟩,
  ⟨3087875,3411141⟩,
  ⟨3087832,3411103⟩,
  ⟨3087789,3411065⟩,
  ⟨3087745,3411028⟩,
  ⟨3087702,3410990⟩,
  ⟨3087659,3410953⟩
]

theorem screenA118500Block14496_14528 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14496 screenA118500Boundary14528 screenA118500Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14496 screenA118500Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14528_14560 : List CellEndpoint := [
  ⟨3087616,3410915⟩,
  ⟨3087573,3410878⟩,
  ⟨3087529,3410840⟩,
  ⟨3087486,3410803⟩,
  ⟨3087443,3410765⟩,
  ⟨3087400,3410728⟩,
  ⟨3087356,3410690⟩,
  ⟨3087313,3410653⟩,
  ⟨3087270,3410615⟩,
  ⟨3087227,3410578⟩,
  ⟨3087184,3410540⟩,
  ⟨3087140,3410502⟩,
  ⟨3087097,3410465⟩,
  ⟨3087054,3410427⟩,
  ⟨3087011,3410390⟩,
  ⟨3086968,3410352⟩,
  ⟨3086924,3410315⟩,
  ⟨3086881,3410277⟩,
  ⟨3086838,3410240⟩,
  ⟨3086795,3410202⟩,
  ⟨3086752,3410165⟩,
  ⟨3086708,3410127⟩,
  ⟨3086665,3410090⟩,
  ⟨3086622,3410053⟩,
  ⟨3086579,3410015⟩,
  ⟨3086536,3409978⟩,
  ⟨3086493,3409940⟩,
  ⟨3086449,3409903⟩,
  ⟨3086406,3409865⟩,
  ⟨3086363,3409828⟩,
  ⟨3086320,3409790⟩,
  ⟨3086277,3409753⟩
]

theorem screenA118500Block14528_14560 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14528 screenA118500Boundary14560 screenA118500Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14528 screenA118500Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14560_14592 : List CellEndpoint := [
  ⟨3086234,3409715⟩,
  ⟨3086190,3409678⟩,
  ⟨3086147,3409640⟩,
  ⟨3086104,3409603⟩,
  ⟨3086061,3409565⟩,
  ⟨3086018,3409528⟩,
  ⟨3085975,3409490⟩,
  ⟨3085931,3409453⟩,
  ⟨3085888,3409416⟩,
  ⟨3085845,3409378⟩,
  ⟨3085802,3409341⟩,
  ⟨3085759,3409303⟩,
  ⟨3085716,3409266⟩,
  ⟨3085673,3409228⟩,
  ⟨3085630,3409191⟩,
  ⟨3085586,3409153⟩,
  ⟨3085543,3409116⟩,
  ⟨3085500,3409079⟩,
  ⟨3085457,3409041⟩,
  ⟨3085414,3409004⟩,
  ⟨3085371,3408966⟩,
  ⟨3085328,3408929⟩,
  ⟨3085285,3408892⟩,
  ⟨3085241,3408854⟩,
  ⟨3085198,3408817⟩,
  ⟨3085155,3408779⟩,
  ⟨3085112,3408742⟩,
  ⟨3085069,3408704⟩,
  ⟨3085026,3408667⟩,
  ⟨3084983,3408630⟩,
  ⟨3084940,3408592⟩,
  ⟨3084897,3408555⟩
]

theorem screenA118500Block14560_14592 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14560 screenA118500Boundary14592 screenA118500Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14560 screenA118500Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14592_14624 : List CellEndpoint := [
  ⟨3084854,3408517⟩,
  ⟨3084810,3408480⟩,
  ⟨3084767,3408443⟩,
  ⟨3084724,3408405⟩,
  ⟨3084681,3408368⟩,
  ⟨3084638,3408331⟩,
  ⟨3084595,3408293⟩,
  ⟨3084552,3408256⟩,
  ⟨3084509,3408218⟩,
  ⟨3084466,3408181⟩,
  ⟨3084423,3408144⟩,
  ⟨3084380,3408106⟩,
  ⟨3084337,3408069⟩,
  ⟨3084294,3408031⟩,
  ⟨3084251,3407994⟩,
  ⟨3084207,3407957⟩,
  ⟨3084164,3407919⟩,
  ⟨3084121,3407882⟩,
  ⟨3084078,3407845⟩,
  ⟨3084035,3407807⟩,
  ⟨3083992,3407770⟩,
  ⟨3083949,3407733⟩,
  ⟨3083906,3407695⟩,
  ⟨3083863,3407658⟩,
  ⟨3083820,3407621⟩,
  ⟨3083777,3407583⟩,
  ⟨3083734,3407546⟩,
  ⟨3083691,3407509⟩,
  ⟨3083648,3407471⟩,
  ⟨3083605,3407434⟩,
  ⟨3083562,3407397⟩,
  ⟨3083519,3407359⟩
]

theorem screenA118500Block14592_14624 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14592 screenA118500Boundary14624 screenA118500Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14592 screenA118500Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14624_14656 : List CellEndpoint := [
  ⟨3083476,3407322⟩,
  ⟨3083433,3407285⟩,
  ⟨3083390,3407247⟩,
  ⟨3083347,3407210⟩,
  ⟨3083304,3407173⟩,
  ⟨3083261,3407135⟩,
  ⟨3083218,3407098⟩,
  ⟨3083175,3407061⟩,
  ⟨3083132,3407023⟩,
  ⟨3083089,3406986⟩,
  ⟨3083046,3406949⟩,
  ⟨3083003,3406911⟩,
  ⟨3082960,3406874⟩,
  ⟨3082917,3406837⟩,
  ⟨3082874,3406800⟩,
  ⟨3082831,3406762⟩,
  ⟨3082788,3406725⟩,
  ⟨3082745,3406688⟩,
  ⟨3082702,3406650⟩,
  ⟨3082659,3406613⟩,
  ⟨3082616,3406576⟩,
  ⟨3082573,3406539⟩,
  ⟨3082530,3406501⟩,
  ⟨3082487,3406464⟩,
  ⟨3082444,3406427⟩,
  ⟨3082401,3406389⟩,
  ⟨3082358,3406352⟩,
  ⟨3082315,3406315⟩,
  ⟨3082272,3406278⟩,
  ⟨3082229,3406240⟩,
  ⟨3082186,3406203⟩,
  ⟨3082143,3406166⟩
]

theorem screenA118500Block14624_14656 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14624 screenA118500Boundary14656 screenA118500Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14624 screenA118500Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14656_14688 : List CellEndpoint := [
  ⟨3082100,3406129⟩,
  ⟨3082057,3406091⟩,
  ⟨3082014,3406054⟩,
  ⟨3081971,3406017⟩,
  ⟨3081928,3405980⟩,
  ⟨3081885,3405942⟩,
  ⟨3081842,3405905⟩,
  ⟨3081799,3405868⟩,
  ⟨3081757,3405831⟩,
  ⟨3081714,3405793⟩,
  ⟨3081671,3405756⟩,
  ⟨3081628,3405719⟩,
  ⟨3081585,3405682⟩,
  ⟨3081542,3405645⟩,
  ⟨3081499,3405607⟩,
  ⟨3081456,3405570⟩,
  ⟨3081413,3405533⟩,
  ⟨3081370,3405496⟩,
  ⟨3081327,3405458⟩,
  ⟨3081284,3405421⟩,
  ⟨3081241,3405384⟩,
  ⟨3081199,3405347⟩,
  ⟨3081156,3405310⟩,
  ⟨3081113,3405272⟩,
  ⟨3081070,3405235⟩,
  ⟨3081027,3405198⟩,
  ⟨3080984,3405161⟩,
  ⟨3080941,3405124⟩,
  ⟨3080898,3405086⟩,
  ⟨3080855,3405049⟩,
  ⟨3080812,3405012⟩,
  ⟨3080770,3404975⟩
]

theorem screenA118500Block14656_14688 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14656 screenA118500Boundary14688 screenA118500Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14656 screenA118500Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14688_14720 : List CellEndpoint := [
  ⟨3080727,3404938⟩,
  ⟨3080684,3404900⟩,
  ⟨3080641,3404863⟩,
  ⟨3080598,3404826⟩,
  ⟨3080555,3404789⟩,
  ⟨3080512,3404752⟩,
  ⟨3080469,3404715⟩,
  ⟨3080426,3404677⟩,
  ⟨3080384,3404640⟩,
  ⟨3080341,3404603⟩,
  ⟨3080298,3404566⟩,
  ⟨3080255,3404529⟩,
  ⟨3080212,3404492⟩,
  ⟨3080169,3404454⟩,
  ⟨3080126,3404417⟩,
  ⟨3080084,3404380⟩,
  ⟨3080041,3404343⟩,
  ⟨3079998,3404306⟩,
  ⟨3079955,3404269⟩,
  ⟨3079912,3404232⟩,
  ⟨3079869,3404194⟩,
  ⟨3079826,3404157⟩,
  ⟨3079784,3404120⟩,
  ⟨3079741,3404083⟩,
  ⟨3079698,3404046⟩,
  ⟨3079655,3404009⟩,
  ⟨3079612,3403972⟩,
  ⟨3079569,3403934⟩,
  ⟨3079527,3403897⟩,
  ⟨3079484,3403860⟩,
  ⟨3079441,3403823⟩,
  ⟨3079398,3403786⟩
]

theorem screenA118500Block14688_14720 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14688 screenA118500Boundary14720 screenA118500Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14688 screenA118500Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14720_14752 : List CellEndpoint := [
  ⟨3079355,3403749⟩,
  ⟨3079312,3403712⟩,
  ⟨3079270,3403675⟩,
  ⟨3079227,3403637⟩,
  ⟨3079184,3403600⟩,
  ⟨3079141,3403563⟩,
  ⟨3079098,3403526⟩,
  ⟨3079055,3403489⟩,
  ⟨3079013,3403452⟩,
  ⟨3078970,3403415⟩,
  ⟨3078927,3403378⟩,
  ⟨3078884,3403341⟩,
  ⟨3078841,3403304⟩,
  ⟨3078799,3403267⟩,
  ⟨3078756,3403229⟩,
  ⟨3078713,3403192⟩,
  ⟨3078670,3403155⟩,
  ⟨3078628,3403118⟩,
  ⟨3078585,3403081⟩,
  ⟨3078542,3403044⟩,
  ⟨3078499,3403007⟩,
  ⟨3078456,3402970⟩,
  ⟨3078414,3402933⟩,
  ⟨3078371,3402896⟩,
  ⟨3078328,3402859⟩,
  ⟨3078285,3402822⟩,
  ⟨3078243,3402785⟩,
  ⟨3078200,3402747⟩,
  ⟨3078157,3402710⟩,
  ⟨3078114,3402673⟩,
  ⟨3078071,3402636⟩,
  ⟨3078029,3402599⟩
]

theorem screenA118500Block14720_14752 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14720 screenA118500Boundary14752 screenA118500Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14720 screenA118500Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14752_14784 : List CellEndpoint := [
  ⟨3077986,3402562⟩,
  ⟨3077943,3402525⟩,
  ⟨3077900,3402488⟩,
  ⟨3077858,3402451⟩,
  ⟨3077815,3402414⟩,
  ⟨3077772,3402377⟩,
  ⟨3077729,3402340⟩,
  ⟨3077687,3402303⟩,
  ⟨3077644,3402266⟩,
  ⟨3077601,3402229⟩,
  ⟨3077558,3402192⟩,
  ⟨3077516,3402155⟩,
  ⟨3077473,3402118⟩,
  ⟨3077430,3402081⟩,
  ⟨3077388,3402044⟩,
  ⟨3077345,3402007⟩,
  ⟨3077302,3401970⟩,
  ⟨3077259,3401933⟩,
  ⟨3077217,3401896⟩,
  ⟨3077174,3401859⟩,
  ⟨3077131,3401822⟩,
  ⟨3077088,3401785⟩,
  ⟨3077046,3401748⟩,
  ⟨3077003,3401711⟩,
  ⟨3076960,3401674⟩,
  ⟨3076918,3401637⟩,
  ⟨3076875,3401600⟩,
  ⟨3076832,3401563⟩,
  ⟨3076790,3401526⟩,
  ⟨3076747,3401489⟩,
  ⟨3076704,3401452⟩,
  ⟨3076661,3401415⟩
]

theorem screenA118500Block14752_14784 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14752 screenA118500Boundary14784 screenA118500Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14752 screenA118500Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14784_14816 : List CellEndpoint := [
  ⟨3076619,3401378⟩,
  ⟨3076576,3401341⟩,
  ⟨3076533,3401304⟩,
  ⟨3076491,3401267⟩,
  ⟨3076448,3401230⟩,
  ⟨3076405,3401193⟩,
  ⟨3076363,3401156⟩,
  ⟨3076320,3401119⟩,
  ⟨3076277,3401082⟩,
  ⟨3076235,3401045⟩,
  ⟨3076192,3401008⟩,
  ⟨3076149,3400971⟩,
  ⟨3076107,3400934⟩,
  ⟨3076064,3400897⟩,
  ⟨3076021,3400860⟩,
  ⟨3075979,3400823⟩,
  ⟨3075936,3400786⟩,
  ⟨3075893,3400750⟩,
  ⟨3075851,3400713⟩,
  ⟨3075808,3400676⟩,
  ⟨3075765,3400639⟩,
  ⟨3075723,3400602⟩,
  ⟨3075680,3400565⟩,
  ⟨3075637,3400528⟩,
  ⟨3075595,3400491⟩,
  ⟨3075552,3400454⟩,
  ⟨3075509,3400417⟩,
  ⟨3075467,3400380⟩,
  ⟨3075424,3400343⟩,
  ⟨3075382,3400306⟩,
  ⟨3075339,3400270⟩,
  ⟨3075296,3400233⟩
]

theorem screenA118500Block14784_14816 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14784 screenA118500Boundary14816 screenA118500Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14784 screenA118500Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14816_14848 : List CellEndpoint := [
  ⟨3075254,3400196⟩,
  ⟨3075211,3400159⟩,
  ⟨3075168,3400122⟩,
  ⟨3075126,3400085⟩,
  ⟨3075083,3400048⟩,
  ⟨3075041,3400011⟩,
  ⟨3074998,3399974⟩,
  ⟨3074955,3399937⟩,
  ⟨3074913,3399900⟩,
  ⟨3074870,3399864⟩,
  ⟨3074828,3399827⟩,
  ⟨3074785,3399790⟩,
  ⟨3074742,3399753⟩,
  ⟨3074700,3399716⟩,
  ⟨3074657,3399679⟩,
  ⟨3074615,3399642⟩,
  ⟨3074572,3399605⟩,
  ⟨3074529,3399569⟩,
  ⟨3074487,3399532⟩,
  ⟨3074444,3399495⟩,
  ⟨3074402,3399458⟩,
  ⟨3074359,3399421⟩,
  ⟨3074316,3399384⟩,
  ⟨3074274,3399347⟩,
  ⟨3074231,3399310⟩,
  ⟨3074189,3399274⟩,
  ⟨3074146,3399237⟩,
  ⟨3074104,3399200⟩,
  ⟨3074061,3399163⟩,
  ⟨3074018,3399126⟩,
  ⟨3073976,3399089⟩,
  ⟨3073933,3399053⟩
]

theorem screenA118500Block14816_14848 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14816 screenA118500Boundary14848 screenA118500Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 14816 screenA118500Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows14336_14400 : List CellEndpoint := screenA118500Rows14336_14368++screenA118500Rows14368_14400
theorem screenA118500Block14336_14400 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14336 screenA118500Boundary14400 screenA118500Rows14336_14400 :=
  screenA118500Block14336_14368.append screenA118500Block14368_14400

def screenA118500Rows14400_14464 : List CellEndpoint := screenA118500Rows14400_14432++screenA118500Rows14432_14464
theorem screenA118500Block14400_14464 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14400 screenA118500Boundary14464 screenA118500Rows14400_14464 :=
  screenA118500Block14400_14432.append screenA118500Block14432_14464

def screenA118500Rows14336_14464 : List CellEndpoint := screenA118500Rows14336_14400++screenA118500Rows14400_14464
theorem screenA118500Block14336_14464 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14336 screenA118500Boundary14464 screenA118500Rows14336_14464 :=
  screenA118500Block14336_14400.append screenA118500Block14400_14464

def screenA118500Rows14464_14528 : List CellEndpoint := screenA118500Rows14464_14496++screenA118500Rows14496_14528
theorem screenA118500Block14464_14528 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14464 screenA118500Boundary14528 screenA118500Rows14464_14528 :=
  screenA118500Block14464_14496.append screenA118500Block14496_14528

def screenA118500Rows14528_14592 : List CellEndpoint := screenA118500Rows14528_14560++screenA118500Rows14560_14592
theorem screenA118500Block14528_14592 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14528 screenA118500Boundary14592 screenA118500Rows14528_14592 :=
  screenA118500Block14528_14560.append screenA118500Block14560_14592

def screenA118500Rows14464_14592 : List CellEndpoint := screenA118500Rows14464_14528++screenA118500Rows14528_14592
theorem screenA118500Block14464_14592 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14464 screenA118500Boundary14592 screenA118500Rows14464_14592 :=
  screenA118500Block14464_14528.append screenA118500Block14528_14592

def screenA118500Rows14336_14592 : List CellEndpoint := screenA118500Rows14336_14464++screenA118500Rows14464_14592
theorem screenA118500Block14336_14592 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14336 screenA118500Boundary14592 screenA118500Rows14336_14592 :=
  screenA118500Block14336_14464.append screenA118500Block14464_14592

def screenA118500Rows14592_14656 : List CellEndpoint := screenA118500Rows14592_14624++screenA118500Rows14624_14656
theorem screenA118500Block14592_14656 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14592 screenA118500Boundary14656 screenA118500Rows14592_14656 :=
  screenA118500Block14592_14624.append screenA118500Block14624_14656

def screenA118500Rows14656_14720 : List CellEndpoint := screenA118500Rows14656_14688++screenA118500Rows14688_14720
theorem screenA118500Block14656_14720 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14656 screenA118500Boundary14720 screenA118500Rows14656_14720 :=
  screenA118500Block14656_14688.append screenA118500Block14688_14720

def screenA118500Rows14592_14720 : List CellEndpoint := screenA118500Rows14592_14656++screenA118500Rows14656_14720
theorem screenA118500Block14592_14720 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14592 screenA118500Boundary14720 screenA118500Rows14592_14720 :=
  screenA118500Block14592_14656.append screenA118500Block14656_14720

def screenA118500Rows14720_14784 : List CellEndpoint := screenA118500Rows14720_14752++screenA118500Rows14752_14784
theorem screenA118500Block14720_14784 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14720 screenA118500Boundary14784 screenA118500Rows14720_14784 :=
  screenA118500Block14720_14752.append screenA118500Block14752_14784

def screenA118500Rows14784_14848 : List CellEndpoint := screenA118500Rows14784_14816++screenA118500Rows14816_14848
theorem screenA118500Block14784_14848 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14784 screenA118500Boundary14848 screenA118500Rows14784_14848 :=
  screenA118500Block14784_14816.append screenA118500Block14816_14848

def screenA118500Rows14720_14848 : List CellEndpoint := screenA118500Rows14720_14784++screenA118500Rows14784_14848
theorem screenA118500Block14720_14848 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14720 screenA118500Boundary14848 screenA118500Rows14720_14848 :=
  screenA118500Block14720_14784.append screenA118500Block14784_14848

def screenA118500Rows14592_14848 : List CellEndpoint := screenA118500Rows14592_14720++screenA118500Rows14720_14848
theorem screenA118500Block14592_14848 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14592 screenA118500Boundary14848 screenA118500Rows14592_14848 :=
  screenA118500Block14592_14720.append screenA118500Block14720_14848

def screenA118500Rows14336_14848 : List CellEndpoint := screenA118500Rows14336_14592++screenA118500Rows14592_14848
theorem screenA118500Block14336_14848 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14336 screenA118500Boundary14848 screenA118500Rows14336_14848 :=
  screenA118500Block14336_14592.append screenA118500Block14592_14848

end V8.RealModel.ScreenGrid
