import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows05632_05664 : List CellEndpoint := [
  ⟨3781674,4046928⟩,
  ⟨3781586,4046844⟩,
  ⟨3781498,4046761⟩,
  ⟨3781409,4046678⟩,
  ⟨3781321,4046595⟩,
  ⟨3781232,4046512⟩,
  ⟨3781144,4046429⟩,
  ⟨3781056,4046346⟩,
  ⟨3780967,4046263⟩,
  ⟨3780879,4046180⟩,
  ⟨3780791,4046097⟩,
  ⟨3780702,4046014⟩,
  ⟨3780614,4045931⟩,
  ⟨3780526,4045848⟩,
  ⟨3780438,4045765⟩,
  ⟨3780349,4045682⟩,
  ⟨3780261,4045599⟩,
  ⟨3780173,4045516⟩,
  ⟨3780085,4045433⟩,
  ⟨3779996,4045350⟩,
  ⟨3779908,4045267⟩,
  ⟨3779820,4045184⟩,
  ⟨3779732,4045101⟩,
  ⟨3779644,4045018⟩,
  ⟨3779556,4044936⟩,
  ⟨3779468,4044853⟩,
  ⟨3779379,4044770⟩,
  ⟨3779291,4044687⟩,
  ⟨3779203,4044604⟩,
  ⟨3779115,4044522⟩,
  ⟨3779027,4044439⟩,
  ⟨3778939,4044356⟩
]

theorem screenA213700Block05632_05664 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05632 screenA213700Boundary05664 screenA213700Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5632 screenA213700Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05664_05696 : List CellEndpoint := [
  ⟨3778851,4044273⟩,
  ⟨3778763,4044191⟩,
  ⟨3778675,4044108⟩,
  ⟨3778587,4044025⟩,
  ⟨3778499,4043942⟩,
  ⟨3778411,4043860⟩,
  ⟨3778323,4043777⟩,
  ⟨3778235,4043694⟩,
  ⟨3778148,4043612⟩,
  ⟨3778060,4043529⟩,
  ⟨3777972,4043447⟩,
  ⟨3777884,4043364⟩,
  ⟨3777796,4043281⟩,
  ⟨3777708,4043199⟩,
  ⟨3777620,4043116⟩,
  ⟨3777533,4043034⟩,
  ⟨3777445,4042951⟩,
  ⟨3777357,4042869⟩,
  ⟨3777269,4042786⟩,
  ⟨3777181,4042704⟩,
  ⟨3777094,4042621⟩,
  ⟨3777006,4042539⟩,
  ⟨3776918,4042456⟩,
  ⟨3776831,4042374⟩,
  ⟨3776743,4042291⟩,
  ⟨3776655,4042209⟩,
  ⟨3776568,4042126⟩,
  ⟨3776480,4042044⟩,
  ⟨3776392,4041962⟩,
  ⟨3776305,4041879⟩,
  ⟨3776217,4041797⟩,
  ⟨3776129,4041715⟩
]

theorem screenA213700Block05664_05696 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05664 screenA213700Boundary05696 screenA213700Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5664 screenA213700Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05696_05728 : List CellEndpoint := [
  ⟨3776042,4041632⟩,
  ⟨3775954,4041550⟩,
  ⟨3775867,4041468⟩,
  ⟨3775779,4041385⟩,
  ⟨3775692,4041303⟩,
  ⟨3775604,4041221⟩,
  ⟨3775517,4041139⟩,
  ⟨3775429,4041056⟩,
  ⟨3775342,4040974⟩,
  ⟨3775254,4040892⟩,
  ⟨3775167,4040810⟩,
  ⟨3775079,4040728⟩,
  ⟨3774992,4040645⟩,
  ⟨3774905,4040563⟩,
  ⟨3774817,4040481⟩,
  ⟨3774730,4040399⟩,
  ⟨3774642,4040317⟩,
  ⟨3774555,4040235⟩,
  ⟨3774468,4040153⟩,
  ⟨3774380,4040071⟩,
  ⟨3774293,4039989⟩,
  ⟨3774206,4039906⟩,
  ⟨3774119,4039824⟩,
  ⟨3774031,4039742⟩,
  ⟨3773944,4039660⟩,
  ⟨3773857,4039578⟩,
  ⟨3773770,4039496⟩,
  ⟨3773682,4039414⟩,
  ⟨3773595,4039332⟩,
  ⟨3773508,4039250⟩,
  ⟨3773421,4039169⟩,
  ⟨3773334,4039087⟩
]

theorem screenA213700Block05696_05728 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05696 screenA213700Boundary05728 screenA213700Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5696 screenA213700Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05728_05760 : List CellEndpoint := [
  ⟨3773246,4039005⟩,
  ⟨3773159,4038923⟩,
  ⟨3773072,4038841⟩,
  ⟨3772985,4038759⟩,
  ⟨3772898,4038677⟩,
  ⟨3772811,4038595⟩,
  ⟨3772724,4038513⟩,
  ⟨3772637,4038432⟩,
  ⟨3772550,4038350⟩,
  ⟨3772463,4038268⟩,
  ⟨3772376,4038186⟩,
  ⟨3772289,4038104⟩,
  ⟨3772202,4038023⟩,
  ⟨3772115,4037941⟩,
  ⟨3772028,4037859⟩,
  ⟨3771941,4037777⟩,
  ⟨3771854,4037696⟩,
  ⟨3771767,4037614⟩,
  ⟨3771680,4037532⟩,
  ⟨3771593,4037451⟩,
  ⟨3771506,4037369⟩,
  ⟨3771419,4037287⟩,
  ⟨3771332,4037206⟩,
  ⟨3771246,4037124⟩,
  ⟨3771159,4037043⟩,
  ⟨3771072,4036961⟩,
  ⟨3770985,4036879⟩,
  ⟨3770898,4036798⟩,
  ⟨3770812,4036716⟩,
  ⟨3770725,4036635⟩,
  ⟨3770638,4036553⟩,
  ⟨3770551,4036472⟩
]

theorem screenA213700Block05728_05760 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05728 screenA213700Boundary05760 screenA213700Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5728 screenA213700Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05760_05792 : List CellEndpoint := [
  ⟨3770465,4036390⟩,
  ⟨3770378,4036309⟩,
  ⟨3770291,4036227⟩,
  ⟨3770204,4036146⟩,
  ⟨3770118,4036064⟩,
  ⟨3770031,4035983⟩,
  ⟨3769944,4035901⟩,
  ⟨3769858,4035820⟩,
  ⟨3769771,4035739⟩,
  ⟨3769685,4035657⟩,
  ⟨3769598,4035576⟩,
  ⟨3769511,4035494⟩,
  ⟨3769425,4035413⟩,
  ⟨3769338,4035332⟩,
  ⟨3769252,4035250⟩,
  ⟨3769165,4035169⟩,
  ⟨3769079,4035088⟩,
  ⟨3768992,4035006⟩,
  ⟨3768906,4034925⟩,
  ⟨3768819,4034844⟩,
  ⟨3768733,4034763⟩,
  ⟨3768646,4034681⟩,
  ⟨3768560,4034600⟩,
  ⟨3768473,4034519⟩,
  ⟨3768387,4034438⟩,
  ⟨3768301,4034357⟩,
  ⟨3768214,4034275⟩,
  ⟨3768128,4034194⟩,
  ⟨3768041,4034113⟩,
  ⟨3767955,4034032⟩,
  ⟨3767869,4033951⟩,
  ⟨3767782,4033870⟩
]

theorem screenA213700Block05760_05792 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05760 screenA213700Boundary05792 screenA213700Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5760 screenA213700Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05792_05824 : List CellEndpoint := [
  ⟨3767696,4033789⟩,
  ⟨3767610,4033707⟩,
  ⟨3767524,4033626⟩,
  ⟨3767437,4033545⟩,
  ⟨3767351,4033464⟩,
  ⟨3767265,4033383⟩,
  ⟨3767179,4033302⟩,
  ⟨3767092,4033221⟩,
  ⟨3767006,4033140⟩,
  ⟨3766920,4033059⟩,
  ⟨3766834,4032978⟩,
  ⟨3766748,4032897⟩,
  ⟨3766661,4032816⟩,
  ⟨3766575,4032735⟩,
  ⟨3766489,4032654⟩,
  ⟨3766403,4032573⟩,
  ⟨3766317,4032493⟩,
  ⟨3766231,4032412⟩,
  ⟨3766145,4032331⟩,
  ⟨3766059,4032250⟩,
  ⟨3765973,4032169⟩,
  ⟨3765887,4032088⟩,
  ⟨3765801,4032007⟩,
  ⟨3765715,4031927⟩,
  ⟨3765629,4031846⟩,
  ⟨3765543,4031765⟩,
  ⟨3765457,4031684⟩,
  ⟨3765371,4031603⟩,
  ⟨3765285,4031523⟩,
  ⟨3765199,4031442⟩,
  ⟨3765113,4031361⟩,
  ⟨3765027,4031280⟩
]

theorem screenA213700Block05792_05824 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05792 screenA213700Boundary05824 screenA213700Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5792 screenA213700Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05824_05856 : List CellEndpoint := [
  ⟨3764941,4031200⟩,
  ⟨3764855,4031119⟩,
  ⟨3764769,4031038⟩,
  ⟨3764683,4030958⟩,
  ⟨3764598,4030877⟩,
  ⟨3764512,4030796⟩,
  ⟨3764426,4030716⟩,
  ⟨3764340,4030635⟩,
  ⟨3764254,4030555⟩,
  ⟨3764169,4030474⟩,
  ⟨3764083,4030393⟩,
  ⟨3763997,4030313⟩,
  ⟨3763911,4030232⟩,
  ⟨3763826,4030152⟩,
  ⟨3763740,4030071⟩,
  ⟨3763654,4029991⟩,
  ⟨3763569,4029910⟩,
  ⟨3763483,4029830⟩,
  ⟨3763397,4029749⟩,
  ⟨3763312,4029669⟩,
  ⟨3763226,4029588⟩,
  ⟨3763140,4029508⟩,
  ⟨3763055,4029427⟩,
  ⟨3762969,4029347⟩,
  ⟨3762883,4029267⟩,
  ⟨3762798,4029186⟩,
  ⟨3762712,4029106⟩,
  ⟨3762627,4029025⟩,
  ⟨3762541,4028945⟩,
  ⟨3762456,4028865⟩,
  ⟨3762370,4028784⟩,
  ⟨3762285,4028704⟩
]

theorem screenA213700Block05824_05856 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05824 screenA213700Boundary05856 screenA213700Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5824 screenA213700Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05856_05888 : List CellEndpoint := [
  ⟨3762199,4028624⟩,
  ⟨3762114,4028543⟩,
  ⟨3762028,4028463⟩,
  ⟨3761943,4028383⟩,
  ⟨3761857,4028303⟩,
  ⟨3761772,4028222⟩,
  ⟨3761687,4028142⟩,
  ⟨3761601,4028062⟩,
  ⟨3761516,4027982⟩,
  ⟨3761430,4027901⟩,
  ⟨3761345,4027821⟩,
  ⟨3761260,4027741⟩,
  ⟨3761174,4027661⟩,
  ⟨3761089,4027581⟩,
  ⟨3761004,4027501⟩,
  ⟨3760919,4027420⟩,
  ⟨3760833,4027340⟩,
  ⟨3760748,4027260⟩,
  ⟨3760663,4027180⟩,
  ⟨3760577,4027100⟩,
  ⟨3760492,4027020⟩,
  ⟨3760407,4026940⟩,
  ⟨3760322,4026860⟩,
  ⟨3760237,4026780⟩,
  ⟨3760151,4026700⟩,
  ⟨3760066,4026620⟩,
  ⟨3759981,4026540⟩,
  ⟨3759896,4026460⟩,
  ⟨3759811,4026380⟩,
  ⟨3759726,4026300⟩,
  ⟨3759641,4026220⟩,
  ⟨3759556,4026140⟩
]

theorem screenA213700Block05856_05888 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05856 screenA213700Boundary05888 screenA213700Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5856 screenA213700Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05888_05920 : List CellEndpoint := [
  ⟨3759470,4026060⟩,
  ⟨3759385,4025980⟩,
  ⟨3759300,4025900⟩,
  ⟨3759215,4025820⟩,
  ⟨3759130,4025741⟩,
  ⟨3759045,4025661⟩,
  ⟨3758960,4025581⟩,
  ⟨3758875,4025501⟩,
  ⟨3758790,4025421⟩,
  ⟨3758705,4025341⟩,
  ⟨3758620,4025262⟩,
  ⟨3758535,4025182⟩,
  ⟨3758451,4025102⟩,
  ⟨3758366,4025022⟩,
  ⟨3758281,4024943⟩,
  ⟨3758196,4024863⟩,
  ⟨3758111,4024783⟩,
  ⟨3758026,4024703⟩,
  ⟨3757941,4024624⟩,
  ⟨3757856,4024544⟩,
  ⟨3757772,4024464⟩,
  ⟨3757687,4024385⟩,
  ⟨3757602,4024305⟩,
  ⟨3757517,4024225⟩,
  ⟨3757432,4024146⟩,
  ⟨3757348,4024066⟩,
  ⟨3757263,4023986⟩,
  ⟨3757178,4023907⟩,
  ⟨3757093,4023827⟩,
  ⟨3757009,4023748⟩,
  ⟨3756924,4023668⟩,
  ⟨3756839,4023589⟩
]

theorem screenA213700Block05888_05920 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05888 screenA213700Boundary05920 screenA213700Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5888 screenA213700Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05920_05952 : List CellEndpoint := [
  ⟨3756755,4023509⟩,
  ⟨3756670,4023430⟩,
  ⟨3756585,4023350⟩,
  ⟨3756501,4023271⟩,
  ⟨3756416,4023191⟩,
  ⟨3756331,4023112⟩,
  ⟨3756247,4023032⟩,
  ⟨3756162,4022953⟩,
  ⟨3756078,4022873⟩,
  ⟨3755993,4022794⟩,
  ⟨3755908,4022714⟩,
  ⟨3755824,4022635⟩,
  ⟨3755739,4022556⟩,
  ⟨3755655,4022476⟩,
  ⟨3755570,4022397⟩,
  ⟨3755486,4022318⟩,
  ⟨3755401,4022238⟩,
  ⟨3755317,4022159⟩,
  ⟨3755233,4022080⟩,
  ⟨3755148,4022000⟩,
  ⟨3755064,4021921⟩,
  ⟨3754979,4021842⟩,
  ⟨3754895,4021762⟩,
  ⟨3754810,4021683⟩,
  ⟨3754726,4021604⟩,
  ⟨3754642,4021525⟩,
  ⟨3754557,4021445⟩,
  ⟨3754473,4021366⟩,
  ⟨3754389,4021287⟩,
  ⟨3754304,4021208⟩,
  ⟨3754220,4021129⟩,
  ⟨3754136,4021049⟩
]

theorem screenA213700Block05920_05952 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05920 screenA213700Boundary05952 screenA213700Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5920 screenA213700Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05952_05984 : List CellEndpoint := [
  ⟨3754051,4020970⟩,
  ⟨3753967,4020891⟩,
  ⟨3753883,4020812⟩,
  ⟨3753799,4020733⟩,
  ⟨3753714,4020654⟩,
  ⟨3753630,4020575⟩,
  ⟨3753546,4020496⟩,
  ⟨3753462,4020417⟩,
  ⟨3753378,4020338⟩,
  ⟨3753294,4020259⟩,
  ⟨3753209,4020179⟩,
  ⟨3753125,4020100⟩,
  ⟨3753041,4020021⟩,
  ⟨3752957,4019942⟩,
  ⟨3752873,4019863⟩,
  ⟨3752789,4019784⟩,
  ⟨3752705,4019706⟩,
  ⟨3752621,4019627⟩,
  ⟨3752537,4019548⟩,
  ⟨3752453,4019469⟩,
  ⟨3752368,4019390⟩,
  ⟨3752284,4019311⟩,
  ⟨3752200,4019232⟩,
  ⟨3752116,4019153⟩,
  ⟨3752032,4019074⟩,
  ⟨3751948,4018995⟩,
  ⟨3751865,4018917⟩,
  ⟨3751781,4018838⟩,
  ⟨3751697,4018759⟩,
  ⟨3751613,4018680⟩,
  ⟨3751529,4018601⟩,
  ⟨3751445,4018523⟩
]

theorem screenA213700Block05952_05984 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05952 screenA213700Boundary05984 screenA213700Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5952 screenA213700Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05984_06016 : List CellEndpoint := [
  ⟨3751361,4018444⟩,
  ⟨3751277,4018365⟩,
  ⟨3751193,4018286⟩,
  ⟨3751109,4018207⟩,
  ⟨3751026,4018129⟩,
  ⟨3750942,4018050⟩,
  ⟨3750858,4017971⟩,
  ⟨3750774,4017893⟩,
  ⟨3750690,4017814⟩,
  ⟨3750607,4017735⟩,
  ⟨3750523,4017657⟩,
  ⟨3750439,4017578⟩,
  ⟨3750355,4017499⟩,
  ⟨3750272,4017421⟩,
  ⟨3750188,4017342⟩,
  ⟨3750104,4017264⟩,
  ⟨3750021,4017185⟩,
  ⟨3749937,4017106⟩,
  ⟨3749853,4017028⟩,
  ⟨3749770,4016949⟩,
  ⟨3749686,4016871⟩,
  ⟨3749602,4016792⟩,
  ⟨3749519,4016714⟩,
  ⟨3749435,4016635⟩,
  ⟨3749351,4016557⟩,
  ⟨3749268,4016478⟩,
  ⟨3749184,4016400⟩,
  ⟨3749101,4016321⟩,
  ⟨3749017,4016243⟩,
  ⟨3748934,4016164⟩,
  ⟨3748850,4016086⟩,
  ⟨3748767,4016008⟩
]

theorem screenA213700Block05984_06016 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05984 screenA213700Boundary06016 screenA213700Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 5984 screenA213700Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06016_06048 : List CellEndpoint := [
  ⟨3748683,4015929⟩,
  ⟨3748600,4015851⟩,
  ⟨3748516,4015772⟩,
  ⟨3748433,4015694⟩,
  ⟨3748349,4015616⟩,
  ⟨3748266,4015537⟩,
  ⟨3748182,4015459⟩,
  ⟨3748099,4015381⟩,
  ⟨3748016,4015302⟩,
  ⟨3747932,4015224⟩,
  ⟨3747849,4015146⟩,
  ⟨3747765,4015068⟩,
  ⟨3747682,4014989⟩,
  ⟨3747599,4014911⟩,
  ⟨3747515,4014833⟩,
  ⟨3747432,4014755⟩,
  ⟨3747349,4014676⟩,
  ⟨3747265,4014598⟩,
  ⟨3747182,4014520⟩,
  ⟨3747099,4014442⟩,
  ⟨3747016,4014364⟩,
  ⟨3746932,4014286⟩,
  ⟨3746849,4014207⟩,
  ⟨3746766,4014129⟩,
  ⟨3746683,4014051⟩,
  ⟨3746600,4013973⟩,
  ⟨3746516,4013895⟩,
  ⟨3746433,4013817⟩,
  ⟨3746350,4013739⟩,
  ⟨3746267,4013661⟩,
  ⟨3746184,4013583⟩,
  ⟨3746101,4013505⟩
]

theorem screenA213700Block06016_06048 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06016 screenA213700Boundary06048 screenA213700Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6016 screenA213700Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06048_06080 : List CellEndpoint := [
  ⟨3746017,4013427⟩,
  ⟨3745934,4013349⟩,
  ⟨3745851,4013271⟩,
  ⟨3745768,4013193⟩,
  ⟨3745685,4013115⟩,
  ⟨3745602,4013037⟩,
  ⟨3745519,4012959⟩,
  ⟨3745436,4012881⟩,
  ⟨3745353,4012803⟩,
  ⟨3745270,4012725⟩,
  ⟨3745187,4012647⟩,
  ⟨3745104,4012569⟩,
  ⟨3745021,4012491⟩,
  ⟨3744938,4012413⟩,
  ⟨3744855,4012335⟩,
  ⟨3744772,4012258⟩,
  ⟨3744689,4012180⟩,
  ⟨3744606,4012102⟩,
  ⟨3744524,4012024⟩,
  ⟨3744441,4011946⟩,
  ⟨3744358,4011868⟩,
  ⟨3744275,4011791⟩,
  ⟨3744192,4011713⟩,
  ⟨3744109,4011635⟩,
  ⟨3744026,4011557⟩,
  ⟨3743944,4011480⟩,
  ⟨3743861,4011402⟩,
  ⟨3743778,4011324⟩,
  ⟨3743695,4011246⟩,
  ⟨3743612,4011169⟩,
  ⟨3743530,4011091⟩,
  ⟨3743447,4011013⟩
]

theorem screenA213700Block06048_06080 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06048 screenA213700Boundary06080 screenA213700Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6048 screenA213700Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06080_06112 : List CellEndpoint := [
  ⟨3743364,4010936⟩,
  ⟨3743282,4010858⟩,
  ⟨3743199,4010780⟩,
  ⟨3743116,4010703⟩,
  ⟨3743033,4010625⟩,
  ⟨3742951,4010548⟩,
  ⟨3742868,4010470⟩,
  ⟨3742785,4010392⟩,
  ⟨3742703,4010315⟩,
  ⟨3742620,4010237⟩,
  ⟨3742538,4010160⟩,
  ⟨3742455,4010082⟩,
  ⟨3742372,4010005⟩,
  ⟨3742290,4009927⟩,
  ⟨3742207,4009850⟩,
  ⟨3742125,4009772⟩,
  ⟨3742042,4009695⟩,
  ⟨3741960,4009617⟩,
  ⟨3741877,4009540⟩,
  ⟨3741795,4009462⟩,
  ⟨3741712,4009385⟩,
  ⟨3741630,4009308⟩,
  ⟨3741547,4009230⟩,
  ⟨3741465,4009153⟩,
  ⟨3741382,4009075⟩,
  ⟨3741300,4008998⟩,
  ⟨3741217,4008921⟩,
  ⟨3741135,4008843⟩,
  ⟨3741053,4008766⟩,
  ⟨3740970,4008689⟩,
  ⟨3740888,4008611⟩,
  ⟨3740805,4008534⟩
]

theorem screenA213700Block06080_06112 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06080 screenA213700Boundary06112 screenA213700Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6080 screenA213700Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06112_06144 : List CellEndpoint := [
  ⟨3740723,4008457⟩,
  ⟨3740641,4008379⟩,
  ⟨3740558,4008302⟩,
  ⟨3740476,4008225⟩,
  ⟨3740394,4008148⟩,
  ⟨3740311,4008070⟩,
  ⟨3740229,4007993⟩,
  ⟨3740147,4007916⟩,
  ⟨3740065,4007839⟩,
  ⟨3739982,4007761⟩,
  ⟨3739900,4007684⟩,
  ⟨3739818,4007607⟩,
  ⟨3739736,4007530⟩,
  ⟨3739653,4007453⟩,
  ⟨3739571,4007376⟩,
  ⟨3739489,4007299⟩,
  ⟨3739407,4007221⟩,
  ⟨3739325,4007144⟩,
  ⟨3739243,4007067⟩,
  ⟨3739161,4006990⟩,
  ⟨3739078,4006913⟩,
  ⟨3738996,4006836⟩,
  ⟨3738914,4006759⟩,
  ⟨3738832,4006682⟩,
  ⟨3738750,4006605⟩,
  ⟨3738668,4006528⟩,
  ⟨3738586,4006451⟩,
  ⟨3738504,4006374⟩,
  ⟨3738422,4006297⟩,
  ⟨3738340,4006220⟩,
  ⟨3738258,4006143⟩,
  ⟨3738176,4006066⟩
]

theorem screenA213700Block06112_06144 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06112 screenA213700Boundary06144 screenA213700Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6112 screenA213700Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows05632_05696 : List CellEndpoint := screenA213700Rows05632_05664++screenA213700Rows05664_05696
theorem screenA213700Block05632_05696 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05632 screenA213700Boundary05696 screenA213700Rows05632_05696 :=
  screenA213700Block05632_05664.append screenA213700Block05664_05696

def screenA213700Rows05696_05760 : List CellEndpoint := screenA213700Rows05696_05728++screenA213700Rows05728_05760
theorem screenA213700Block05696_05760 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05696 screenA213700Boundary05760 screenA213700Rows05696_05760 :=
  screenA213700Block05696_05728.append screenA213700Block05728_05760

def screenA213700Rows05632_05760 : List CellEndpoint := screenA213700Rows05632_05696++screenA213700Rows05696_05760
theorem screenA213700Block05632_05760 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05632 screenA213700Boundary05760 screenA213700Rows05632_05760 :=
  screenA213700Block05632_05696.append screenA213700Block05696_05760

def screenA213700Rows05760_05824 : List CellEndpoint := screenA213700Rows05760_05792++screenA213700Rows05792_05824
theorem screenA213700Block05760_05824 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05760 screenA213700Boundary05824 screenA213700Rows05760_05824 :=
  screenA213700Block05760_05792.append screenA213700Block05792_05824

def screenA213700Rows05824_05888 : List CellEndpoint := screenA213700Rows05824_05856++screenA213700Rows05856_05888
theorem screenA213700Block05824_05888 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05824 screenA213700Boundary05888 screenA213700Rows05824_05888 :=
  screenA213700Block05824_05856.append screenA213700Block05856_05888

def screenA213700Rows05760_05888 : List CellEndpoint := screenA213700Rows05760_05824++screenA213700Rows05824_05888
theorem screenA213700Block05760_05888 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05760 screenA213700Boundary05888 screenA213700Rows05760_05888 :=
  screenA213700Block05760_05824.append screenA213700Block05824_05888

def screenA213700Rows05632_05888 : List CellEndpoint := screenA213700Rows05632_05760++screenA213700Rows05760_05888
theorem screenA213700Block05632_05888 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05632 screenA213700Boundary05888 screenA213700Rows05632_05888 :=
  screenA213700Block05632_05760.append screenA213700Block05760_05888

def screenA213700Rows05888_05952 : List CellEndpoint := screenA213700Rows05888_05920++screenA213700Rows05920_05952
theorem screenA213700Block05888_05952 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05888 screenA213700Boundary05952 screenA213700Rows05888_05952 :=
  screenA213700Block05888_05920.append screenA213700Block05920_05952

def screenA213700Rows05952_06016 : List CellEndpoint := screenA213700Rows05952_05984++screenA213700Rows05984_06016
theorem screenA213700Block05952_06016 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05952 screenA213700Boundary06016 screenA213700Rows05952_06016 :=
  screenA213700Block05952_05984.append screenA213700Block05984_06016

def screenA213700Rows05888_06016 : List CellEndpoint := screenA213700Rows05888_05952++screenA213700Rows05952_06016
theorem screenA213700Block05888_06016 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05888 screenA213700Boundary06016 screenA213700Rows05888_06016 :=
  screenA213700Block05888_05952.append screenA213700Block05952_06016

def screenA213700Rows06016_06080 : List CellEndpoint := screenA213700Rows06016_06048++screenA213700Rows06048_06080
theorem screenA213700Block06016_06080 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06016 screenA213700Boundary06080 screenA213700Rows06016_06080 :=
  screenA213700Block06016_06048.append screenA213700Block06048_06080

def screenA213700Rows06080_06144 : List CellEndpoint := screenA213700Rows06080_06112++screenA213700Rows06112_06144
theorem screenA213700Block06080_06144 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06080 screenA213700Boundary06144 screenA213700Rows06080_06144 :=
  screenA213700Block06080_06112.append screenA213700Block06112_06144

def screenA213700Rows06016_06144 : List CellEndpoint := screenA213700Rows06016_06080++screenA213700Rows06080_06144
theorem screenA213700Block06016_06144 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06016 screenA213700Boundary06144 screenA213700Rows06016_06144 :=
  screenA213700Block06016_06080.append screenA213700Block06080_06144

def screenA213700Rows05888_06144 : List CellEndpoint := screenA213700Rows05888_06016++screenA213700Rows06016_06144
theorem screenA213700Block05888_06144 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05888 screenA213700Boundary06144 screenA213700Rows05888_06144 :=
  screenA213700Block05888_06016.append screenA213700Block06016_06144

def screenA213700Rows05632_06144 : List CellEndpoint := screenA213700Rows05632_05888++screenA213700Rows05888_06144
theorem screenA213700Block05632_06144 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05632 screenA213700Boundary06144 screenA213700Rows05632_06144 :=
  screenA213700Block05632_05888.append screenA213700Block05888_06144

end V8.RealModel.ScreenGrid
