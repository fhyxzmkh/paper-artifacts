import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows04096_04128 : List CellEndpoint := [
  ⟨3919182,4176514⟩,
  ⟨3919064,4176403⟩,
  ⟨3918947,4176292⟩,
  ⟨3918829,4176181⟩,
  ⟨3918712,4176070⟩,
  ⟨3918594,4175959⟩,
  ⟨3918476,4175848⟩,
  ⟨3918359,4175737⟩,
  ⟨3918241,4175626⟩,
  ⟨3918124,4175515⟩,
  ⟨3918007,4175404⟩,
  ⟨3917889,4175293⟩,
  ⟨3917772,4175183⟩,
  ⟨3917654,4175072⟩,
  ⟨3917537,4174961⟩,
  ⟨3917420,4174850⟩,
  ⟨3917302,4174739⟩,
  ⟨3917185,4174629⟩,
  ⟨3917068,4174518⟩,
  ⟨3916951,4174407⟩,
  ⟨3916834,4174297⟩,
  ⟨3916716,4174186⟩,
  ⟨3916599,4174076⟩,
  ⟨3916482,4173965⟩,
  ⟨3916365,4173854⟩,
  ⟨3916248,4173744⟩,
  ⟨3916131,4173633⟩,
  ⟨3916014,4173523⟩,
  ⟨3915897,4173412⟩,
  ⟨3915780,4173302⟩,
  ⟨3915663,4173192⟩,
  ⟨3915546,4173081⟩
]

theorem screenA198400Block04096_04128 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04096 screenA198400Boundary04128 screenA198400Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4096 screenA198400Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04128_04160 : List CellEndpoint := [
  ⟨3915429,4172971⟩,
  ⟨3915312,4172861⟩,
  ⟨3915196,4172750⟩,
  ⟨3915079,4172640⟩,
  ⟨3914962,4172530⟩,
  ⟨3914845,4172419⟩,
  ⟨3914729,4172309⟩,
  ⟨3914612,4172199⟩,
  ⟨3914495,4172089⟩,
  ⟨3914378,4171979⟩,
  ⟨3914262,4171869⟩,
  ⟨3914145,4171759⟩,
  ⟨3914029,4171648⟩,
  ⟨3913912,4171538⟩,
  ⟨3913796,4171428⟩,
  ⟨3913679,4171318⟩,
  ⟨3913563,4171208⟩,
  ⟨3913446,4171098⟩,
  ⟨3913330,4170989⟩,
  ⟨3913213,4170879⟩,
  ⟨3913097,4170769⟩,
  ⟨3912981,4170659⟩,
  ⟨3912864,4170549⟩,
  ⟨3912748,4170439⟩,
  ⟨3912632,4170330⟩,
  ⟨3912515,4170220⟩,
  ⟨3912399,4170110⟩,
  ⟨3912283,4170000⟩,
  ⟨3912167,4169891⟩,
  ⟨3912051,4169781⟩,
  ⟨3911934,4169671⟩,
  ⟨3911818,4169562⟩
]

theorem screenA198400Block04128_04160 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04128 screenA198400Boundary04160 screenA198400Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4128 screenA198400Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04160_04192 : List CellEndpoint := [
  ⟨3911702,4169452⟩,
  ⟨3911586,4169343⟩,
  ⟨3911470,4169233⟩,
  ⟨3911354,4169123⟩,
  ⟨3911238,4169014⟩,
  ⟨3911122,4168905⟩,
  ⟨3911006,4168795⟩,
  ⟨3910890,4168686⟩,
  ⟨3910774,4168576⟩,
  ⟨3910659,4168467⟩,
  ⟨3910543,4168357⟩,
  ⟨3910427,4168248⟩,
  ⟨3910311,4168139⟩,
  ⟨3910195,4168030⟩,
  ⟨3910080,4167920⟩,
  ⟨3909964,4167811⟩,
  ⟨3909848,4167702⟩,
  ⟨3909733,4167593⟩,
  ⟨3909617,4167484⟩,
  ⟨3909501,4167374⟩,
  ⟨3909386,4167265⟩,
  ⟨3909270,4167156⟩,
  ⟨3909155,4167047⟩,
  ⟨3909039,4166938⟩,
  ⟨3908924,4166829⟩,
  ⟨3908808,4166720⟩,
  ⟨3908693,4166611⟩,
  ⟨3908577,4166502⟩,
  ⟨3908462,4166393⟩,
  ⟨3908347,4166284⟩,
  ⟨3908231,4166175⟩,
  ⟨3908116,4166066⟩
]

theorem screenA198400Block04160_04192 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04160 screenA198400Boundary04192 screenA198400Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4160 screenA198400Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04192_04224 : List CellEndpoint := [
  ⟨3908001,4165958⟩,
  ⟨3907885,4165849⟩,
  ⟨3907770,4165740⟩,
  ⟨3907655,4165631⟩,
  ⟨3907540,4165523⟩,
  ⟨3907424,4165414⟩,
  ⟨3907309,4165305⟩,
  ⟨3907194,4165196⟩,
  ⟨3907079,4165088⟩,
  ⟨3906964,4164979⟩,
  ⟨3906849,4164871⟩,
  ⟨3906734,4164762⟩,
  ⟨3906619,4164653⟩,
  ⟨3906504,4164545⟩,
  ⟨3906389,4164436⟩,
  ⟨3906274,4164328⟩,
  ⟨3906159,4164219⟩,
  ⟨3906044,4164111⟩,
  ⟨3905929,4164003⟩,
  ⟨3905815,4163894⟩,
  ⟨3905700,4163786⟩,
  ⟨3905585,4163677⟩,
  ⟨3905470,4163569⟩,
  ⟨3905355,4163461⟩,
  ⟨3905241,4163353⟩,
  ⟨3905126,4163244⟩,
  ⟨3905011,4163136⟩,
  ⟨3904897,4163028⟩,
  ⟨3904782,4162920⟩,
  ⟨3904668,4162811⟩,
  ⟨3904553,4162703⟩,
  ⟨3904438,4162595⟩
]

theorem screenA198400Block04192_04224 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04192 screenA198400Boundary04224 screenA198400Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4192 screenA198400Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04224_04256 : List CellEndpoint := [
  ⟨3904324,4162487⟩,
  ⟨3904209,4162379⟩,
  ⟨3904095,4162271⟩,
  ⟨3903981,4162163⟩,
  ⟨3903866,4162055⟩,
  ⟨3903752,4161947⟩,
  ⟨3903637,4161839⟩,
  ⟨3903523,4161731⟩,
  ⟨3903409,4161623⟩,
  ⟨3903294,4161515⟩,
  ⟨3903180,4161407⟩,
  ⟨3903066,4161300⟩,
  ⟨3902952,4161192⟩,
  ⟨3902837,4161084⟩,
  ⟨3902723,4160976⟩,
  ⟨3902609,4160868⟩,
  ⟨3902495,4160761⟩,
  ⟨3902381,4160653⟩,
  ⟨3902267,4160545⟩,
  ⟨3902153,4160438⟩,
  ⟨3902039,4160330⟩,
  ⟨3901925,4160222⟩,
  ⟨3901811,4160115⟩,
  ⟨3901697,4160007⟩,
  ⟨3901583,4159900⟩,
  ⟨3901469,4159792⟩,
  ⟨3901355,4159685⟩,
  ⟨3901241,4159577⟩,
  ⟨3901127,4159470⟩,
  ⟨3901013,4159362⟩,
  ⟨3900899,4159255⟩,
  ⟨3900786,4159148⟩
]

theorem screenA198400Block04224_04256 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04224 screenA198400Boundary04256 screenA198400Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4224 screenA198400Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04256_04288 : List CellEndpoint := [
  ⟨3900672,4159040⟩,
  ⟨3900558,4158933⟩,
  ⟨3900444,4158826⟩,
  ⟨3900331,4158718⟩,
  ⟨3900217,4158611⟩,
  ⟨3900103,4158504⟩,
  ⟨3899990,4158397⟩,
  ⟨3899876,4158289⟩,
  ⟨3899763,4158182⟩,
  ⟨3899649,4158075⟩,
  ⟨3899536,4157968⟩,
  ⟨3899422,4157861⟩,
  ⟨3899309,4157754⟩,
  ⟨3899195,4157647⟩,
  ⟨3899082,4157540⟩,
  ⟨3898968,4157432⟩,
  ⟨3898855,4157325⟩,
  ⟨3898742,4157219⟩,
  ⟨3898628,4157112⟩,
  ⟨3898515,4157005⟩,
  ⟨3898402,4156898⟩,
  ⟨3898288,4156791⟩,
  ⟨3898175,4156684⟩,
  ⟨3898062,4156577⟩,
  ⟨3897949,4156470⟩,
  ⟨3897836,4156363⟩,
  ⟨3897723,4156257⟩,
  ⟨3897609,4156150⟩,
  ⟨3897496,4156043⟩,
  ⟨3897383,4155937⟩,
  ⟨3897270,4155830⟩,
  ⟨3897157,4155723⟩
]

theorem screenA198400Block04256_04288 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04256 screenA198400Boundary04288 screenA198400Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4256 screenA198400Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04288_04320 : List CellEndpoint := [
  ⟨3897044,4155617⟩,
  ⟨3896931,4155510⟩,
  ⟨3896818,4155403⟩,
  ⟨3896705,4155297⟩,
  ⟨3896592,4155190⟩,
  ⟨3896479,4155084⟩,
  ⟨3896367,4154977⟩,
  ⟨3896254,4154871⟩,
  ⟨3896141,4154764⟩,
  ⟨3896028,4154658⟩,
  ⟨3895915,4154551⟩,
  ⟨3895803,4154445⟩,
  ⟨3895690,4154339⟩,
  ⟨3895577,4154232⟩,
  ⟨3895465,4154126⟩,
  ⟨3895352,4154020⟩,
  ⟨3895239,4153913⟩,
  ⟨3895127,4153807⟩,
  ⟨3895014,4153701⟩,
  ⟨3894902,4153595⟩,
  ⟨3894789,4153488⟩,
  ⟨3894676,4153382⟩,
  ⟨3894564,4153276⟩,
  ⟨3894452,4153170⟩,
  ⟨3894339,4153064⟩,
  ⟨3894227,4152958⟩,
  ⟨3894114,4152852⟩,
  ⟨3894002,4152746⟩,
  ⟨3893890,4152640⟩,
  ⟨3893777,4152534⟩,
  ⟨3893665,4152428⟩,
  ⟨3893553,4152322⟩
]

theorem screenA198400Block04288_04320 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04288 screenA198400Boundary04320 screenA198400Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4288 screenA198400Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04320_04352 : List CellEndpoint := [
  ⟨3893440,4152216⟩,
  ⟨3893328,4152110⟩,
  ⟨3893216,4152004⟩,
  ⟨3893104,4151898⟩,
  ⟨3892992,4151792⟩,
  ⟨3892879,4151686⟩,
  ⟨3892767,4151581⟩,
  ⟨3892655,4151475⟩,
  ⟨3892543,4151369⟩,
  ⟨3892431,4151263⟩,
  ⟨3892319,4151158⟩,
  ⟨3892207,4151052⟩,
  ⟨3892095,4150946⟩,
  ⟨3891983,4150841⟩,
  ⟨3891871,4150735⟩,
  ⟨3891759,4150629⟩,
  ⟨3891647,4150524⟩,
  ⟨3891535,4150418⟩,
  ⟨3891424,4150313⟩,
  ⟨3891312,4150207⟩,
  ⟨3891200,4150102⟩,
  ⟨3891088,4149996⟩,
  ⟨3890976,4149891⟩,
  ⟨3890865,4149785⟩,
  ⟨3890753,4149680⟩,
  ⟨3890641,4149575⟩,
  ⟨3890530,4149469⟩,
  ⟨3890418,4149364⟩,
  ⟨3890306,4149259⟩,
  ⟨3890195,4149153⟩,
  ⟨3890083,4149048⟩,
  ⟨3889972,4148943⟩
]

theorem screenA198400Block04320_04352 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04320 screenA198400Boundary04352 screenA198400Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4320 screenA198400Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04352_04384 : List CellEndpoint := [
  ⟨3889860,4148838⟩,
  ⟨3889749,4148732⟩,
  ⟨3889637,4148627⟩,
  ⟨3889526,4148522⟩,
  ⟨3889414,4148417⟩,
  ⟨3889303,4148312⟩,
  ⟨3889191,4148207⟩,
  ⟨3889080,4148102⟩,
  ⟨3888969,4147997⟩,
  ⟨3888857,4147892⟩,
  ⟨3888746,4147787⟩,
  ⟨3888635,4147682⟩,
  ⟨3888524,4147577⟩,
  ⟨3888412,4147472⟩,
  ⟨3888301,4147367⟩,
  ⟨3888190,4147262⟩,
  ⟨3888079,4147157⟩,
  ⟨3887968,4147052⟩,
  ⟨3887856,4146947⟩,
  ⟨3887745,4146842⟩,
  ⟨3887634,4146738⟩,
  ⟨3887523,4146633⟩,
  ⟨3887412,4146528⟩,
  ⟨3887301,4146423⟩,
  ⟨3887190,4146319⟩,
  ⟨3887079,4146214⟩,
  ⟨3886968,4146109⟩,
  ⟨3886857,4146005⟩,
  ⟨3886746,4145900⟩,
  ⟨3886636,4145795⟩,
  ⟨3886525,4145691⟩,
  ⟨3886414,4145586⟩
]

theorem screenA198400Block04352_04384 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04352 screenA198400Boundary04384 screenA198400Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4352 screenA198400Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04384_04416 : List CellEndpoint := [
  ⟨3886303,4145482⟩,
  ⟨3886192,4145377⟩,
  ⟨3886082,4145273⟩,
  ⟨3885971,4145168⟩,
  ⟨3885860,4145064⟩,
  ⟨3885749,4144959⟩,
  ⟨3885639,4144855⟩,
  ⟨3885528,4144751⟩,
  ⟨3885417,4144646⟩,
  ⟨3885307,4144542⟩,
  ⟨3885196,4144438⟩,
  ⟨3885086,4144333⟩,
  ⟨3884975,4144229⟩,
  ⟨3884865,4144125⟩,
  ⟨3884754,4144020⟩,
  ⟨3884644,4143916⟩,
  ⟨3884533,4143812⟩,
  ⟨3884423,4143708⟩,
  ⟨3884312,4143604⟩,
  ⟨3884202,4143500⟩,
  ⟨3884092,4143395⟩,
  ⟨3883981,4143291⟩,
  ⟨3883871,4143187⟩,
  ⟨3883761,4143083⟩,
  ⟨3883650,4142979⟩,
  ⟨3883540,4142875⟩,
  ⟨3883430,4142771⟩,
  ⟨3883320,4142667⟩,
  ⟨3883210,4142563⟩,
  ⟨3883099,4142459⟩,
  ⟨3882989,4142356⟩,
  ⟨3882879,4142252⟩
]

theorem screenA198400Block04384_04416 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04384 screenA198400Boundary04416 screenA198400Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4384 screenA198400Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04416_04448 : List CellEndpoint := [
  ⟨3882769,4142148⟩,
  ⟨3882659,4142044⟩,
  ⟨3882549,4141940⟩,
  ⟨3882439,4141836⟩,
  ⟨3882329,4141733⟩,
  ⟨3882219,4141629⟩,
  ⟨3882109,4141525⟩,
  ⟨3881999,4141421⟩,
  ⟨3881889,4141318⟩,
  ⟨3881779,4141214⟩,
  ⟨3881669,4141110⟩,
  ⟨3881559,4141007⟩,
  ⟨3881450,4140903⟩,
  ⟨3881340,4140800⟩,
  ⟨3881230,4140696⟩,
  ⟨3881120,4140593⟩,
  ⟨3881011,4140489⟩,
  ⟨3880901,4140385⟩,
  ⟨3880791,4140282⟩,
  ⟨3880681,4140179⟩,
  ⟨3880572,4140075⟩,
  ⟨3880462,4139972⟩,
  ⟨3880353,4139868⟩,
  ⟨3880243,4139765⟩,
  ⟨3880133,4139662⟩,
  ⟨3880024,4139558⟩,
  ⟨3879914,4139455⟩,
  ⟨3879805,4139352⟩,
  ⟨3879695,4139248⟩,
  ⟨3879586,4139145⟩,
  ⟨3879476,4139042⟩,
  ⟨3879367,4138939⟩
]

theorem screenA198400Block04416_04448 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04416 screenA198400Boundary04448 screenA198400Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4416 screenA198400Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04448_04480 : List CellEndpoint := [
  ⟨3879258,4138836⟩,
  ⟨3879148,4138732⟩,
  ⟨3879039,4138629⟩,
  ⟨3878930,4138526⟩,
  ⟨3878820,4138423⟩,
  ⟨3878711,4138320⟩,
  ⟨3878602,4138217⟩,
  ⟨3878493,4138114⟩,
  ⟨3878383,4138011⟩,
  ⟨3878274,4137908⟩,
  ⟨3878165,4137805⟩,
  ⟨3878056,4137702⟩,
  ⟨3877947,4137599⟩,
  ⟨3877838,4137496⟩,
  ⟨3877728,4137393⟩,
  ⟨3877619,4137290⟩,
  ⟨3877510,4137187⟩,
  ⟨3877401,4137085⟩,
  ⟨3877292,4136982⟩,
  ⟨3877183,4136879⟩,
  ⟨3877074,4136776⟩,
  ⟨3876965,4136674⟩,
  ⟨3876857,4136571⟩,
  ⟨3876748,4136468⟩,
  ⟨3876639,4136365⟩,
  ⟨3876530,4136263⟩,
  ⟨3876421,4136160⟩,
  ⟨3876312,4136057⟩,
  ⟨3876203,4135955⟩,
  ⟨3876095,4135852⟩,
  ⟨3875986,4135750⟩,
  ⟨3875877,4135647⟩
]

theorem screenA198400Block04448_04480 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04448 screenA198400Boundary04480 screenA198400Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4448 screenA198400Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04480_04512 : List CellEndpoint := [
  ⟨3875769,4135545⟩,
  ⟨3875660,4135442⟩,
  ⟨3875551,4135340⟩,
  ⟨3875443,4135237⟩,
  ⟨3875334,4135135⟩,
  ⟨3875225,4135032⟩,
  ⟨3875117,4134930⟩,
  ⟨3875008,4134828⟩,
  ⟨3874900,4134725⟩,
  ⟨3874791,4134623⟩,
  ⟨3874683,4134521⟩,
  ⟨3874574,4134418⟩,
  ⟨3874466,4134316⟩,
  ⟨3874357,4134214⟩,
  ⟨3874249,4134112⟩,
  ⟨3874141,4134009⟩,
  ⟨3874032,4133907⟩,
  ⟨3873924,4133805⟩,
  ⟨3873816,4133703⟩,
  ⟨3873707,4133601⟩,
  ⟨3873599,4133499⟩,
  ⟨3873491,4133396⟩,
  ⟨3873383,4133294⟩,
  ⟨3873274,4133192⟩,
  ⟨3873166,4133090⟩,
  ⟨3873058,4132988⟩,
  ⟨3872950,4132886⟩,
  ⟨3872842,4132784⟩,
  ⟨3872734,4132682⟩,
  ⟨3872626,4132580⟩,
  ⟨3872517,4132479⟩,
  ⟨3872409,4132377⟩
]

theorem screenA198400Block04480_04512 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04480 screenA198400Boundary04512 screenA198400Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4480 screenA198400Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04512_04544 : List CellEndpoint := [
  ⟨3872301,4132275⟩,
  ⟨3872193,4132173⟩,
  ⟨3872085,4132071⟩,
  ⟨3871977,4131969⟩,
  ⟨3871870,4131868⟩,
  ⟨3871762,4131766⟩,
  ⟨3871654,4131664⟩,
  ⟨3871546,4131562⟩,
  ⟨3871438,4131461⟩,
  ⟨3871330,4131359⟩,
  ⟨3871222,4131257⟩,
  ⟨3871115,4131156⟩,
  ⟨3871007,4131054⟩,
  ⟨3870899,4130952⟩,
  ⟨3870791,4130851⟩,
  ⟨3870684,4130749⟩,
  ⟨3870576,4130648⟩,
  ⟨3870468,4130546⟩,
  ⟨3870361,4130445⟩,
  ⟨3870253,4130343⟩,
  ⟨3870145,4130242⟩,
  ⟨3870038,4130140⟩,
  ⟨3869930,4130039⟩,
  ⟨3869823,4129937⟩,
  ⟨3869715,4129836⟩,
  ⟨3869608,4129735⟩,
  ⟨3869500,4129633⟩,
  ⟨3869393,4129532⟩,
  ⟨3869285,4129431⟩,
  ⟨3869178,4129330⟩,
  ⟨3869071,4129228⟩,
  ⟨3868963,4129127⟩
]

theorem screenA198400Block04512_04544 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04512 screenA198400Boundary04544 screenA198400Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4512 screenA198400Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04544_04576 : List CellEndpoint := [
  ⟨3868856,4129026⟩,
  ⟨3868749,4128925⟩,
  ⟨3868641,4128823⟩,
  ⟨3868534,4128722⟩,
  ⟨3868427,4128621⟩,
  ⟨3868320,4128520⟩,
  ⟨3868212,4128419⟩,
  ⟨3868105,4128318⟩,
  ⟨3867998,4128217⟩,
  ⟨3867891,4128116⟩,
  ⟨3867784,4128015⟩,
  ⟨3867677,4127914⟩,
  ⟨3867569,4127813⟩,
  ⟨3867462,4127712⟩,
  ⟨3867355,4127611⟩,
  ⟨3867248,4127510⟩,
  ⟨3867141,4127409⟩,
  ⟨3867034,4127308⟩,
  ⟨3866927,4127207⟩,
  ⟨3866820,4127106⟩,
  ⟨3866713,4127006⟩,
  ⟨3866607,4126905⟩,
  ⟨3866500,4126804⟩,
  ⟨3866393,4126703⟩,
  ⟨3866286,4126602⟩,
  ⟨3866179,4126502⟩,
  ⟨3866072,4126401⟩,
  ⟨3865966,4126300⟩,
  ⟨3865859,4126200⟩,
  ⟨3865752,4126099⟩,
  ⟨3865645,4125998⟩,
  ⟨3865539,4125898⟩
]

theorem screenA198400Block04544_04576 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04544 screenA198400Boundary04576 screenA198400Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4544 screenA198400Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04576_04608 : List CellEndpoint := [
  ⟨3865432,4125797⟩,
  ⟨3865325,4125697⟩,
  ⟨3865219,4125596⟩,
  ⟨3865112,4125496⟩,
  ⟨3865005,4125395⟩,
  ⟨3864899,4125295⟩,
  ⟨3864792,4125194⟩,
  ⟨3864686,4125094⟩,
  ⟨3864579,4124993⟩,
  ⟨3864473,4124893⟩,
  ⟨3864366,4124792⟩,
  ⟨3864260,4124692⟩,
  ⟨3864153,4124592⟩,
  ⟨3864047,4124491⟩,
  ⟨3863941,4124391⟩,
  ⟨3863834,4124291⟩,
  ⟨3863728,4124191⟩,
  ⟨3863622,4124090⟩,
  ⟨3863515,4123990⟩,
  ⟨3863409,4123890⟩,
  ⟨3863303,4123790⟩,
  ⟨3863196,4123690⟩,
  ⟨3863090,4123589⟩,
  ⟨3862984,4123489⟩,
  ⟨3862878,4123389⟩,
  ⟨3862772,4123289⟩,
  ⟨3862665,4123189⟩,
  ⟨3862559,4123089⟩,
  ⟨3862453,4122989⟩,
  ⟨3862347,4122889⟩,
  ⟨3862241,4122789⟩,
  ⟨3862135,4122689⟩
]

theorem screenA198400Block04576_04608 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04576 screenA198400Boundary04608 screenA198400Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 4576 screenA198400Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows04096_04160 : List CellEndpoint := screenA198400Rows04096_04128++screenA198400Rows04128_04160
theorem screenA198400Block04096_04160 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04096 screenA198400Boundary04160 screenA198400Rows04096_04160 :=
  screenA198400Block04096_04128.append screenA198400Block04128_04160

def screenA198400Rows04160_04224 : List CellEndpoint := screenA198400Rows04160_04192++screenA198400Rows04192_04224
theorem screenA198400Block04160_04224 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04160 screenA198400Boundary04224 screenA198400Rows04160_04224 :=
  screenA198400Block04160_04192.append screenA198400Block04192_04224

def screenA198400Rows04096_04224 : List CellEndpoint := screenA198400Rows04096_04160++screenA198400Rows04160_04224
theorem screenA198400Block04096_04224 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04096 screenA198400Boundary04224 screenA198400Rows04096_04224 :=
  screenA198400Block04096_04160.append screenA198400Block04160_04224

def screenA198400Rows04224_04288 : List CellEndpoint := screenA198400Rows04224_04256++screenA198400Rows04256_04288
theorem screenA198400Block04224_04288 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04224 screenA198400Boundary04288 screenA198400Rows04224_04288 :=
  screenA198400Block04224_04256.append screenA198400Block04256_04288

def screenA198400Rows04288_04352 : List CellEndpoint := screenA198400Rows04288_04320++screenA198400Rows04320_04352
theorem screenA198400Block04288_04352 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04288 screenA198400Boundary04352 screenA198400Rows04288_04352 :=
  screenA198400Block04288_04320.append screenA198400Block04320_04352

def screenA198400Rows04224_04352 : List CellEndpoint := screenA198400Rows04224_04288++screenA198400Rows04288_04352
theorem screenA198400Block04224_04352 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04224 screenA198400Boundary04352 screenA198400Rows04224_04352 :=
  screenA198400Block04224_04288.append screenA198400Block04288_04352

def screenA198400Rows04096_04352 : List CellEndpoint := screenA198400Rows04096_04224++screenA198400Rows04224_04352
theorem screenA198400Block04096_04352 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04096 screenA198400Boundary04352 screenA198400Rows04096_04352 :=
  screenA198400Block04096_04224.append screenA198400Block04224_04352

def screenA198400Rows04352_04416 : List CellEndpoint := screenA198400Rows04352_04384++screenA198400Rows04384_04416
theorem screenA198400Block04352_04416 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04352 screenA198400Boundary04416 screenA198400Rows04352_04416 :=
  screenA198400Block04352_04384.append screenA198400Block04384_04416

def screenA198400Rows04416_04480 : List CellEndpoint := screenA198400Rows04416_04448++screenA198400Rows04448_04480
theorem screenA198400Block04416_04480 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04416 screenA198400Boundary04480 screenA198400Rows04416_04480 :=
  screenA198400Block04416_04448.append screenA198400Block04448_04480

def screenA198400Rows04352_04480 : List CellEndpoint := screenA198400Rows04352_04416++screenA198400Rows04416_04480
theorem screenA198400Block04352_04480 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04352 screenA198400Boundary04480 screenA198400Rows04352_04480 :=
  screenA198400Block04352_04416.append screenA198400Block04416_04480

def screenA198400Rows04480_04544 : List CellEndpoint := screenA198400Rows04480_04512++screenA198400Rows04512_04544
theorem screenA198400Block04480_04544 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04480 screenA198400Boundary04544 screenA198400Rows04480_04544 :=
  screenA198400Block04480_04512.append screenA198400Block04512_04544

def screenA198400Rows04544_04608 : List CellEndpoint := screenA198400Rows04544_04576++screenA198400Rows04576_04608
theorem screenA198400Block04544_04608 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04544 screenA198400Boundary04608 screenA198400Rows04544_04608 :=
  screenA198400Block04544_04576.append screenA198400Block04576_04608

def screenA198400Rows04480_04608 : List CellEndpoint := screenA198400Rows04480_04544++screenA198400Rows04544_04608
theorem screenA198400Block04480_04608 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04480 screenA198400Boundary04608 screenA198400Rows04480_04608 :=
  screenA198400Block04480_04544.append screenA198400Block04544_04608

def screenA198400Rows04352_04608 : List CellEndpoint := screenA198400Rows04352_04480++screenA198400Rows04480_04608
theorem screenA198400Block04352_04608 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04352 screenA198400Boundary04608 screenA198400Rows04352_04608 :=
  screenA198400Block04352_04480.append screenA198400Block04480_04608

def screenA198400Rows04096_04608 : List CellEndpoint := screenA198400Rows04096_04352++screenA198400Rows04352_04608
theorem screenA198400Block04096_04608 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04096 screenA198400Boundary04608 screenA198400Rows04096_04608 :=
  screenA198400Block04096_04352.append screenA198400Block04352_04608

end V8.RealModel.ScreenGrid
