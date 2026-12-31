import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows11520_11552 : List CellEndpoint := [
  ⟨3471208,3759000⟩,
  ⟨3471161,3758956⟩,
  ⟨3471113,3758913⟩,
  ⟨3471065,3758869⟩,
  ⟨3471017,3758826⟩,
  ⟨3470969,3758782⟩,
  ⟨3470922,3758739⟩,
  ⟨3470874,3758696⟩,
  ⟨3470826,3758652⟩,
  ⟨3470778,3758609⟩,
  ⟨3470730,3758565⟩,
  ⟨3470683,3758522⟩,
  ⟨3470635,3758479⟩,
  ⟨3470587,3758435⟩,
  ⟨3470539,3758392⟩,
  ⟨3470492,3758348⟩,
  ⟨3470444,3758305⟩,
  ⟨3470396,3758262⟩,
  ⟨3470348,3758218⟩,
  ⟨3470300,3758175⟩,
  ⟨3470253,3758131⟩,
  ⟨3470205,3758088⟩,
  ⟨3470157,3758045⟩,
  ⟨3470109,3758001⟩,
  ⟨3470062,3757958⟩,
  ⟨3470014,3757915⟩,
  ⟨3469966,3757871⟩,
  ⟨3469918,3757828⟩,
  ⟨3469871,3757784⟩,
  ⟨3469823,3757741⟩,
  ⟨3469775,3757698⟩,
  ⟨3469728,3757654⟩
]

theorem screenA268900Block11520_11552 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11520 screenA268900Boundary11552 screenA268900Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11520 screenA268900Rows11520_11552 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11552_11584 : List CellEndpoint := [
  ⟨3469680,3757611⟩,
  ⟨3469632,3757568⟩,
  ⟨3469584,3757524⟩,
  ⟨3469537,3757481⟩,
  ⟨3469489,3757438⟩,
  ⟨3469441,3757394⟩,
  ⟨3469394,3757351⟩,
  ⟨3469346,3757308⟩,
  ⟨3469298,3757265⟩,
  ⟨3469250,3757221⟩,
  ⟨3469203,3757178⟩,
  ⟨3469155,3757135⟩,
  ⟨3469107,3757091⟩,
  ⟨3469060,3757048⟩,
  ⟨3469012,3757005⟩,
  ⟨3468964,3756961⟩,
  ⟨3468917,3756918⟩,
  ⟨3468869,3756875⟩,
  ⟨3468821,3756832⟩,
  ⟨3468774,3756788⟩,
  ⟨3468726,3756745⟩,
  ⟨3468678,3756702⟩,
  ⟨3468631,3756659⟩,
  ⟨3468583,3756615⟩,
  ⟨3468536,3756572⟩,
  ⟨3468488,3756529⟩,
  ⟨3468440,3756486⟩,
  ⟨3468393,3756442⟩,
  ⟨3468345,3756399⟩,
  ⟨3468297,3756356⟩,
  ⟨3468250,3756313⟩,
  ⟨3468202,3756269⟩
]

theorem screenA268900Block11552_11584 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11552 screenA268900Boundary11584 screenA268900Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11552 screenA268900Rows11552_11584 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11584_11616 : List CellEndpoint := [
  ⟨3468155,3756226⟩,
  ⟨3468107,3756183⟩,
  ⟨3468059,3756140⟩,
  ⟨3468012,3756096⟩,
  ⟨3467964,3756053⟩,
  ⟨3467917,3756010⟩,
  ⟨3467869,3755967⟩,
  ⟨3467821,3755924⟩,
  ⟨3467774,3755880⟩,
  ⟨3467726,3755837⟩,
  ⟨3467679,3755794⟩,
  ⟨3467631,3755751⟩,
  ⟨3467583,3755708⟩,
  ⟨3467536,3755664⟩,
  ⟨3467488,3755621⟩,
  ⟨3467441,3755578⟩,
  ⟨3467393,3755535⟩,
  ⟨3467346,3755492⟩,
  ⟨3467298,3755448⟩,
  ⟨3467251,3755405⟩,
  ⟨3467203,3755362⟩,
  ⟨3467155,3755319⟩,
  ⟨3467108,3755276⟩,
  ⟨3467060,3755233⟩,
  ⟨3467013,3755189⟩,
  ⟨3466965,3755146⟩,
  ⟨3466918,3755103⟩,
  ⟨3466870,3755060⟩,
  ⟨3466823,3755017⟩,
  ⟨3466775,3754974⟩,
  ⟨3466728,3754931⟩,
  ⟨3466680,3754887⟩
]

theorem screenA268900Block11584_11616 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11584 screenA268900Boundary11616 screenA268900Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11584 screenA268900Rows11584_11616 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11616_11648 : List CellEndpoint := [
  ⟨3466633,3754844⟩,
  ⟨3466585,3754801⟩,
  ⟨3466538,3754758⟩,
  ⟨3466490,3754715⟩,
  ⟨3466443,3754672⟩,
  ⟨3466395,3754629⟩,
  ⟨3466348,3754586⟩,
  ⟨3466300,3754543⟩,
  ⟨3466253,3754499⟩,
  ⟨3466205,3754456⟩,
  ⟨3466158,3754413⟩,
  ⟨3466110,3754370⟩,
  ⟨3466063,3754327⟩,
  ⟨3466015,3754284⟩,
  ⟨3465968,3754241⟩,
  ⟨3465920,3754198⟩,
  ⟨3465873,3754155⟩,
  ⟨3465826,3754112⟩,
  ⟨3465778,3754069⟩,
  ⟨3465731,3754026⟩,
  ⟨3465683,3753983⟩,
  ⟨3465636,3753939⟩,
  ⟨3465588,3753896⟩,
  ⟨3465541,3753853⟩,
  ⟨3465493,3753810⟩,
  ⟨3465446,3753767⟩,
  ⟨3465399,3753724⟩,
  ⟨3465351,3753681⟩,
  ⟨3465304,3753638⟩,
  ⟨3465256,3753595⟩,
  ⟨3465209,3753552⟩,
  ⟨3465161,3753509⟩
]

theorem screenA268900Block11616_11648 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11616 screenA268900Boundary11648 screenA268900Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11616 screenA268900Rows11616_11648 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11648_11680 : List CellEndpoint := [
  ⟨3465114,3753466⟩,
  ⟨3465067,3753423⟩,
  ⟨3465019,3753380⟩,
  ⟨3464972,3753337⟩,
  ⟨3464924,3753294⟩,
  ⟨3464877,3753251⟩,
  ⟨3464830,3753208⟩,
  ⟨3464782,3753165⟩,
  ⟨3464735,3753122⟩,
  ⟨3464687,3753079⟩,
  ⟨3464640,3753036⟩,
  ⟨3464593,3752993⟩,
  ⟨3464545,3752950⟩,
  ⟨3464498,3752907⟩,
  ⟨3464451,3752864⟩,
  ⟨3464403,3752821⟩,
  ⟨3464356,3752778⟩,
  ⟨3464308,3752735⟩,
  ⟨3464261,3752692⟩,
  ⟨3464214,3752649⟩,
  ⟨3464166,3752606⟩,
  ⟨3464119,3752563⟩,
  ⟨3464072,3752520⟩,
  ⟨3464024,3752477⟩,
  ⟨3463977,3752434⟩,
  ⟨3463930,3752392⟩,
  ⟨3463882,3752349⟩,
  ⟨3463835,3752306⟩,
  ⟨3463788,3752263⟩,
  ⟨3463740,3752220⟩,
  ⟨3463693,3752177⟩,
  ⟨3463646,3752134⟩
]

theorem screenA268900Block11648_11680 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11648 screenA268900Boundary11680 screenA268900Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11648 screenA268900Rows11648_11680 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11680_11712 : List CellEndpoint := [
  ⟨3463598,3752091⟩,
  ⟨3463551,3752048⟩,
  ⟨3463504,3752005⟩,
  ⟨3463457,3751962⟩,
  ⟨3463409,3751919⟩,
  ⟨3463362,3751876⟩,
  ⟨3463315,3751834⟩,
  ⟨3463267,3751791⟩,
  ⟨3463220,3751748⟩,
  ⟨3463173,3751705⟩,
  ⟨3463126,3751662⟩,
  ⟨3463078,3751619⟩,
  ⟨3463031,3751576⟩,
  ⟨3462984,3751533⟩,
  ⟨3462936,3751490⟩,
  ⟨3462889,3751448⟩,
  ⟨3462842,3751405⟩,
  ⟨3462795,3751362⟩,
  ⟨3462747,3751319⟩,
  ⟨3462700,3751276⟩,
  ⟨3462653,3751233⟩,
  ⟨3462606,3751190⟩,
  ⟨3462559,3751148⟩,
  ⟨3462511,3751105⟩,
  ⟨3462464,3751062⟩,
  ⟨3462417,3751019⟩,
  ⟨3462370,3750976⟩,
  ⟨3462322,3750933⟩,
  ⟨3462275,3750891⟩,
  ⟨3462228,3750848⟩,
  ⟨3462181,3750805⟩,
  ⟨3462134,3750762⟩
]

theorem screenA268900Block11680_11712 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11680 screenA268900Boundary11712 screenA268900Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11680 screenA268900Rows11680_11712 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11712_11744 : List CellEndpoint := [
  ⟨3462086,3750719⟩,
  ⟨3462039,3750677⟩,
  ⟨3461992,3750634⟩,
  ⟨3461945,3750591⟩,
  ⟨3461898,3750548⟩,
  ⟨3461850,3750505⟩,
  ⟨3461803,3750462⟩,
  ⟨3461756,3750420⟩,
  ⟨3461709,3750377⟩,
  ⟨3461662,3750334⟩,
  ⟨3461615,3750291⟩,
  ⟨3461567,3750249⟩,
  ⟨3461520,3750206⟩,
  ⟨3461473,3750163⟩,
  ⟨3461426,3750120⟩,
  ⟨3461379,3750077⟩,
  ⟨3461332,3750035⟩,
  ⟨3461284,3749992⟩,
  ⟨3461237,3749949⟩,
  ⟨3461190,3749906⟩,
  ⟨3461143,3749864⟩,
  ⟨3461096,3749821⟩,
  ⟨3461049,3749778⟩,
  ⟨3461002,3749735⟩,
  ⟨3460954,3749693⟩,
  ⟨3460907,3749650⟩,
  ⟨3460860,3749607⟩,
  ⟨3460813,3749565⟩,
  ⟨3460766,3749522⟩,
  ⟨3460719,3749479⟩,
  ⟨3460672,3749436⟩,
  ⟨3460625,3749394⟩
]

theorem screenA268900Block11712_11744 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11712 screenA268900Boundary11744 screenA268900Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11712 screenA268900Rows11712_11744 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11744_11776 : List CellEndpoint := [
  ⟨3460578,3749351⟩,
  ⟨3460530,3749308⟩,
  ⟨3460483,3749266⟩,
  ⟨3460436,3749223⟩,
  ⟨3460389,3749180⟩,
  ⟨3460342,3749137⟩,
  ⟨3460295,3749095⟩,
  ⟨3460248,3749052⟩,
  ⟨3460201,3749009⟩,
  ⟨3460154,3748967⟩,
  ⟨3460107,3748924⟩,
  ⟨3460060,3748881⟩,
  ⟨3460013,3748839⟩,
  ⟨3459965,3748796⟩,
  ⟨3459918,3748753⟩,
  ⟨3459871,3748711⟩,
  ⟨3459824,3748668⟩,
  ⟨3459777,3748625⟩,
  ⟨3459730,3748583⟩,
  ⟨3459683,3748540⟩,
  ⟨3459636,3748497⟩,
  ⟨3459589,3748455⟩,
  ⟨3459542,3748412⟩,
  ⟨3459495,3748369⟩,
  ⟨3459448,3748327⟩,
  ⟨3459401,3748284⟩,
  ⟨3459354,3748242⟩,
  ⟨3459307,3748199⟩,
  ⟨3459260,3748156⟩,
  ⟨3459213,3748114⟩,
  ⟨3459166,3748071⟩,
  ⟨3459119,3748028⟩
]

theorem screenA268900Block11744_11776 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11744 screenA268900Boundary11776 screenA268900Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 11744 screenA268900Rows11744_11776 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows11520_11584 : List CellEndpoint := screenA268900Rows11520_11552++screenA268900Rows11552_11584
theorem screenA268900Block11520_11584 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11520 screenA268900Boundary11584 screenA268900Rows11520_11584 :=
  screenA268900Block11520_11552.append screenA268900Block11552_11584

def screenA268900Rows11584_11648 : List CellEndpoint := screenA268900Rows11584_11616++screenA268900Rows11616_11648
theorem screenA268900Block11584_11648 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11584 screenA268900Boundary11648 screenA268900Rows11584_11648 :=
  screenA268900Block11584_11616.append screenA268900Block11616_11648

def screenA268900Rows11520_11648 : List CellEndpoint := screenA268900Rows11520_11584++screenA268900Rows11584_11648
theorem screenA268900Block11520_11648 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11520 screenA268900Boundary11648 screenA268900Rows11520_11648 :=
  screenA268900Block11520_11584.append screenA268900Block11584_11648

def screenA268900Rows11648_11712 : List CellEndpoint := screenA268900Rows11648_11680++screenA268900Rows11680_11712
theorem screenA268900Block11648_11712 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11648 screenA268900Boundary11712 screenA268900Rows11648_11712 :=
  screenA268900Block11648_11680.append screenA268900Block11680_11712

def screenA268900Rows11712_11776 : List CellEndpoint := screenA268900Rows11712_11744++screenA268900Rows11744_11776
theorem screenA268900Block11712_11776 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11712 screenA268900Boundary11776 screenA268900Rows11712_11776 :=
  screenA268900Block11712_11744.append screenA268900Block11744_11776

def screenA268900Rows11648_11776 : List CellEndpoint := screenA268900Rows11648_11712++screenA268900Rows11712_11776
theorem screenA268900Block11648_11776 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11648 screenA268900Boundary11776 screenA268900Rows11648_11776 :=
  screenA268900Block11648_11712.append screenA268900Block11712_11776

def screenA268900Rows11520_11776 : List CellEndpoint := screenA268900Rows11520_11648++screenA268900Rows11648_11776
theorem screenA268900Block11520_11776 : GridCertificateBlock screenA268900Parameters screenA268900Boundary11520 screenA268900Boundary11776 screenA268900Rows11520_11776 :=
  screenA268900Block11520_11648.append screenA268900Block11648_11776

end V8.RealModel.ScreenGrid
