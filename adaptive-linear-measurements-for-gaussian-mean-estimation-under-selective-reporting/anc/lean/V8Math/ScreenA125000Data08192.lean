import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows08192_08224 : List CellEndpoint := [
  ⟨3440158,3728371⟩,
  ⟨3440092,3728309⟩,
  ⟨3440025,3728248⟩,
  ⟨3439958,3728186⟩,
  ⟨3439891,3728125⟩,
  ⟨3439824,3728063⟩,
  ⟨3439757,3728002⟩,
  ⟨3439690,3727940⟩,
  ⟨3439623,3727879⟩,
  ⟨3439557,3727817⟩,
  ⟨3439490,3727756⟩,
  ⟨3439423,3727694⟩,
  ⟨3439356,3727633⟩,
  ⟨3439289,3727571⟩,
  ⟨3439223,3727510⟩,
  ⟨3439156,3727449⟩,
  ⟨3439089,3727387⟩,
  ⟨3439022,3727326⟩,
  ⟨3438955,3727264⟩,
  ⟨3438889,3727203⟩,
  ⟨3438822,3727141⟩,
  ⟨3438755,3727080⟩,
  ⟨3438688,3727019⟩,
  ⟨3438621,3726957⟩,
  ⟨3438555,3726896⟩,
  ⟨3438488,3726834⟩,
  ⟨3438421,3726773⟩,
  ⟨3438355,3726712⟩,
  ⟨3438288,3726650⟩,
  ⟨3438221,3726589⟩,
  ⟨3438154,3726528⟩,
  ⟨3438088,3726466⟩
]

theorem screenA125000Block08192_08224 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08192 screenA125000Boundary08224 screenA125000Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8192 screenA125000Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08224_08256 : List CellEndpoint := [
  ⟨3438021,3726405⟩,
  ⟨3437954,3726344⟩,
  ⟨3437888,3726282⟩,
  ⟨3437821,3726221⟩,
  ⟨3437754,3726160⟩,
  ⟨3437688,3726098⟩,
  ⟨3437621,3726037⟩,
  ⟨3437554,3725976⟩,
  ⟨3437488,3725915⟩,
  ⟨3437421,3725853⟩,
  ⟨3437354,3725792⟩,
  ⟨3437288,3725731⟩,
  ⟨3437221,3725670⟩,
  ⟨3437155,3725608⟩,
  ⟨3437088,3725547⟩,
  ⟨3437021,3725486⟩,
  ⟨3436955,3725425⟩,
  ⟨3436888,3725363⟩,
  ⟨3436822,3725302⟩,
  ⟨3436755,3725241⟩,
  ⟨3436689,3725180⟩,
  ⟨3436622,3725119⟩,
  ⟨3436555,3725057⟩,
  ⟨3436489,3724996⟩,
  ⟨3436422,3724935⟩,
  ⟨3436356,3724874⟩,
  ⟨3436289,3724813⟩,
  ⟨3436223,3724752⟩,
  ⟨3436156,3724690⟩,
  ⟨3436090,3724629⟩,
  ⟨3436023,3724568⟩,
  ⟨3435957,3724507⟩
]

theorem screenA125000Block08224_08256 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08224 screenA125000Boundary08256 screenA125000Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8224 screenA125000Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08256_08288 : List CellEndpoint := [
  ⟨3435890,3724446⟩,
  ⟨3435824,3724385⟩,
  ⟨3435757,3724324⟩,
  ⟨3435691,3724263⟩,
  ⟨3435624,3724201⟩,
  ⟨3435558,3724140⟩,
  ⟨3435492,3724079⟩,
  ⟨3435425,3724018⟩,
  ⟨3435359,3723957⟩,
  ⟨3435292,3723896⟩,
  ⟨3435226,3723835⟩,
  ⟨3435159,3723774⟩,
  ⟨3435093,3723713⟩,
  ⟨3435027,3723652⟩,
  ⟨3434960,3723591⟩,
  ⟨3434894,3723530⟩,
  ⟨3434828,3723469⟩,
  ⟨3434761,3723408⟩,
  ⟨3434695,3723347⟩,
  ⟨3434628,3723286⟩,
  ⟨3434562,3723225⟩,
  ⟨3434496,3723164⟩,
  ⟨3434429,3723103⟩,
  ⟨3434363,3723042⟩,
  ⟨3434297,3722981⟩,
  ⟨3434230,3722920⟩,
  ⟨3434164,3722859⟩,
  ⟨3434098,3722798⟩,
  ⟨3434032,3722737⟩,
  ⟨3433965,3722676⟩,
  ⟨3433899,3722615⟩,
  ⟨3433833,3722554⟩
]

theorem screenA125000Block08256_08288 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08256 screenA125000Boundary08288 screenA125000Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8256 screenA125000Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08288_08320 : List CellEndpoint := [
  ⟨3433766,3722493⟩,
  ⟨3433700,3722433⟩,
  ⟨3433634,3722372⟩,
  ⟨3433568,3722311⟩,
  ⟨3433501,3722250⟩,
  ⟨3433435,3722189⟩,
  ⟨3433369,3722128⟩,
  ⟨3433303,3722067⟩,
  ⟨3433237,3722006⟩,
  ⟨3433170,3721946⟩,
  ⟨3433104,3721885⟩,
  ⟨3433038,3721824⟩,
  ⟨3432972,3721763⟩,
  ⟨3432905,3721702⟩,
  ⟨3432839,3721641⟩,
  ⟨3432773,3721581⟩,
  ⟨3432707,3721520⟩,
  ⟨3432641,3721459⟩,
  ⟨3432575,3721398⟩,
  ⟨3432508,3721337⟩,
  ⟨3432442,3721277⟩,
  ⟨3432376,3721216⟩,
  ⟨3432310,3721155⟩,
  ⟨3432244,3721094⟩,
  ⟨3432178,3721033⟩,
  ⟨3432112,3720973⟩,
  ⟨3432046,3720912⟩,
  ⟨3431979,3720851⟩,
  ⟨3431913,3720790⟩,
  ⟨3431847,3720730⟩,
  ⟨3431781,3720669⟩,
  ⟨3431715,3720608⟩
]

theorem screenA125000Block08288_08320 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08288 screenA125000Boundary08320 screenA125000Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8288 screenA125000Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08320_08352 : List CellEndpoint := [
  ⟨3431649,3720548⟩,
  ⟨3431583,3720487⟩,
  ⟨3431517,3720426⟩,
  ⟨3431451,3720366⟩,
  ⟨3431385,3720305⟩,
  ⟨3431319,3720244⟩,
  ⟨3431253,3720184⟩,
  ⟨3431187,3720123⟩,
  ⟨3431121,3720062⟩,
  ⟨3431055,3720002⟩,
  ⟨3430989,3719941⟩,
  ⟨3430923,3719880⟩,
  ⟨3430857,3719820⟩,
  ⟨3430791,3719759⟩,
  ⟨3430725,3719698⟩,
  ⟨3430659,3719638⟩,
  ⟨3430593,3719577⟩,
  ⟨3430527,3719517⟩,
  ⟨3430461,3719456⟩,
  ⟨3430395,3719395⟩,
  ⟨3430329,3719335⟩,
  ⟨3430263,3719274⟩,
  ⟨3430197,3719214⟩,
  ⟨3430131,3719153⟩,
  ⟨3430065,3719093⟩,
  ⟨3429999,3719032⟩,
  ⟨3429933,3718971⟩,
  ⟨3429868,3718911⟩,
  ⟨3429802,3718850⟩,
  ⟨3429736,3718790⟩,
  ⟨3429670,3718729⟩,
  ⟨3429604,3718669⟩
]

theorem screenA125000Block08320_08352 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08320 screenA125000Boundary08352 screenA125000Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8320 screenA125000Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08352_08384 : List CellEndpoint := [
  ⟨3429538,3718608⟩,
  ⟨3429472,3718548⟩,
  ⟨3429406,3718487⟩,
  ⟨3429341,3718427⟩,
  ⟨3429275,3718366⟩,
  ⟨3429209,3718306⟩,
  ⟨3429143,3718245⟩,
  ⟨3429077,3718185⟩,
  ⟨3429011,3718125⟩,
  ⟨3428946,3718064⟩,
  ⟨3428880,3718004⟩,
  ⟨3428814,3717943⟩,
  ⟨3428748,3717883⟩,
  ⟨3428683,3717822⟩,
  ⟨3428617,3717762⟩,
  ⟨3428551,3717702⟩,
  ⟨3428485,3717641⟩,
  ⟨3428419,3717581⟩,
  ⟨3428354,3717520⟩,
  ⟨3428288,3717460⟩,
  ⟨3428222,3717400⟩,
  ⟨3428156,3717339⟩,
  ⟨3428091,3717279⟩,
  ⟨3428025,3717219⟩,
  ⟨3427959,3717158⟩,
  ⟨3427894,3717098⟩,
  ⟨3427828,3717038⟩,
  ⟨3427762,3716977⟩,
  ⟨3427697,3716917⟩,
  ⟨3427631,3716857⟩,
  ⟨3427565,3716796⟩,
  ⟨3427500,3716736⟩
]

theorem screenA125000Block08352_08384 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08352 screenA125000Boundary08384 screenA125000Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8352 screenA125000Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08384_08416 : List CellEndpoint := [
  ⟨3427434,3716676⟩,
  ⟨3427368,3716615⟩,
  ⟨3427303,3716555⟩,
  ⟨3427237,3716495⟩,
  ⟨3427171,3716434⟩,
  ⟨3427106,3716374⟩,
  ⟨3427040,3716314⟩,
  ⟨3426974,3716254⟩,
  ⟨3426909,3716193⟩,
  ⟨3426843,3716133⟩,
  ⟨3426778,3716073⟩,
  ⟨3426712,3716013⟩,
  ⟨3426646,3715953⟩,
  ⟨3426581,3715892⟩,
  ⟨3426515,3715832⟩,
  ⟨3426450,3715772⟩,
  ⟨3426384,3715712⟩,
  ⟨3426319,3715651⟩,
  ⟨3426253,3715591⟩,
  ⟨3426188,3715531⟩,
  ⟨3426122,3715471⟩,
  ⟨3426057,3715411⟩,
  ⟨3425991,3715351⟩,
  ⟨3425926,3715290⟩,
  ⟨3425860,3715230⟩,
  ⟨3425795,3715170⟩,
  ⟨3425729,3715110⟩,
  ⟨3425664,3715050⟩,
  ⟨3425598,3714990⟩,
  ⟨3425533,3714930⟩,
  ⟨3425467,3714870⟩,
  ⟨3425402,3714809⟩
]

theorem screenA125000Block08384_08416 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08384 screenA125000Boundary08416 screenA125000Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8384 screenA125000Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08416_08448 : List CellEndpoint := [
  ⟨3425336,3714749⟩,
  ⟨3425271,3714689⟩,
  ⟨3425205,3714629⟩,
  ⟨3425140,3714569⟩,
  ⟨3425074,3714509⟩,
  ⟨3425009,3714449⟩,
  ⟨3424944,3714389⟩,
  ⟨3424878,3714329⟩,
  ⟨3424813,3714269⟩,
  ⟨3424747,3714209⟩,
  ⟨3424682,3714149⟩,
  ⟨3424617,3714089⟩,
  ⟨3424551,3714029⟩,
  ⟨3424486,3713969⟩,
  ⟨3424420,3713909⟩,
  ⟨3424355,3713849⟩,
  ⟨3424290,3713789⟩,
  ⟨3424224,3713729⟩,
  ⟨3424159,3713669⟩,
  ⟨3424094,3713609⟩,
  ⟨3424028,3713549⟩,
  ⟨3423963,3713489⟩,
  ⟨3423898,3713429⟩,
  ⟨3423832,3713369⟩,
  ⟨3423767,3713309⟩,
  ⟨3423702,3713249⟩,
  ⟨3423637,3713189⟩,
  ⟨3423571,3713129⟩,
  ⟨3423506,3713069⟩,
  ⟨3423441,3713009⟩,
  ⟨3423375,3712949⟩,
  ⟨3423310,3712889⟩
]

theorem screenA125000Block08416_08448 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08416 screenA125000Boundary08448 screenA125000Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8416 screenA125000Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08448_08480 : List CellEndpoint := [
  ⟨3423245,3712830⟩,
  ⟨3423180,3712770⟩,
  ⟨3423114,3712710⟩,
  ⟨3423049,3712650⟩,
  ⟨3422984,3712590⟩,
  ⟨3422919,3712530⟩,
  ⟨3422853,3712470⟩,
  ⟨3422788,3712410⟩,
  ⟨3422723,3712351⟩,
  ⟨3422658,3712291⟩,
  ⟨3422593,3712231⟩,
  ⟨3422527,3712171⟩,
  ⟨3422462,3712111⟩,
  ⟨3422397,3712051⟩,
  ⟨3422332,3711992⟩,
  ⟨3422267,3711932⟩,
  ⟨3422201,3711872⟩,
  ⟨3422136,3711812⟩,
  ⟨3422071,3711752⟩,
  ⟨3422006,3711693⟩,
  ⟨3421941,3711633⟩,
  ⟨3421876,3711573⟩,
  ⟨3421811,3711513⟩,
  ⟨3421746,3711454⟩,
  ⟨3421680,3711394⟩,
  ⟨3421615,3711334⟩,
  ⟨3421550,3711274⟩,
  ⟨3421485,3711215⟩,
  ⟨3421420,3711155⟩,
  ⟨3421355,3711095⟩,
  ⟨3421290,3711035⟩,
  ⟨3421225,3710976⟩
]

theorem screenA125000Block08448_08480 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08448 screenA125000Boundary08480 screenA125000Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8448 screenA125000Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08480_08512 : List CellEndpoint := [
  ⟨3421160,3710916⟩,
  ⟨3421095,3710856⟩,
  ⟨3421030,3710797⟩,
  ⟨3420965,3710737⟩,
  ⟨3420900,3710677⟩,
  ⟨3420834,3710618⟩,
  ⟨3420769,3710558⟩,
  ⟨3420704,3710498⟩,
  ⟨3420639,3710439⟩,
  ⟨3420574,3710379⟩,
  ⟨3420509,3710319⟩,
  ⟨3420444,3710260⟩,
  ⟨3420379,3710200⟩,
  ⟨3420314,3710141⟩,
  ⟨3420249,3710081⟩,
  ⟨3420185,3710021⟩,
  ⟨3420120,3709962⟩,
  ⟨3420055,3709902⟩,
  ⟨3419990,3709843⟩,
  ⟨3419925,3709783⟩,
  ⟨3419860,3709723⟩,
  ⟨3419795,3709664⟩,
  ⟨3419730,3709604⟩,
  ⟨3419665,3709545⟩,
  ⟨3419600,3709485⟩,
  ⟨3419535,3709426⟩,
  ⟨3419470,3709366⟩,
  ⟨3419405,3709306⟩,
  ⟨3419341,3709247⟩,
  ⟨3419276,3709187⟩,
  ⟨3419211,3709128⟩,
  ⟨3419146,3709068⟩
]

theorem screenA125000Block08480_08512 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08480 screenA125000Boundary08512 screenA125000Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8480 screenA125000Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08512_08544 : List CellEndpoint := [
  ⟨3419081,3709009⟩,
  ⟨3419016,3708949⟩,
  ⟨3418951,3708890⟩,
  ⟨3418887,3708830⟩,
  ⟨3418822,3708771⟩,
  ⟨3418757,3708712⟩,
  ⟨3418692,3708652⟩,
  ⟨3418627,3708593⟩,
  ⟨3418562,3708533⟩,
  ⟨3418498,3708474⟩,
  ⟨3418433,3708414⟩,
  ⟨3418368,3708355⟩,
  ⟨3418303,3708295⟩,
  ⟨3418239,3708236⟩,
  ⟨3418174,3708177⟩,
  ⟨3418109,3708117⟩,
  ⟨3418044,3708058⟩,
  ⟨3417979,3707998⟩,
  ⟨3417915,3707939⟩,
  ⟨3417850,3707880⟩,
  ⟨3417785,3707820⟩,
  ⟨3417721,3707761⟩,
  ⟨3417656,3707701⟩,
  ⟨3417591,3707642⟩,
  ⟨3417526,3707583⟩,
  ⟨3417462,3707523⟩,
  ⟨3417397,3707464⟩,
  ⟨3417332,3707405⟩,
  ⟨3417268,3707345⟩,
  ⟨3417203,3707286⟩,
  ⟨3417138,3707227⟩,
  ⟨3417073,3707167⟩
]

theorem screenA125000Block08512_08544 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08512 screenA125000Boundary08544 screenA125000Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8512 screenA125000Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08544_08576 : List CellEndpoint := [
  ⟨3417009,3707108⟩,
  ⟨3416944,3707049⟩,
  ⟨3416879,3706989⟩,
  ⟨3416815,3706930⟩,
  ⟨3416750,3706871⟩,
  ⟨3416686,3706812⟩,
  ⟨3416621,3706752⟩,
  ⟨3416556,3706693⟩,
  ⟨3416492,3706634⟩,
  ⟨3416427,3706575⟩,
  ⟨3416362,3706515⟩,
  ⟨3416298,3706456⟩,
  ⟨3416233,3706397⟩,
  ⟨3416169,3706338⟩,
  ⟨3416104,3706278⟩,
  ⟨3416039,3706219⟩,
  ⟨3415975,3706160⟩,
  ⟨3415910,3706101⟩,
  ⟨3415846,3706042⟩,
  ⟨3415781,3705982⟩,
  ⟨3415717,3705923⟩,
  ⟨3415652,3705864⟩,
  ⟨3415588,3705805⟩,
  ⟨3415523,3705746⟩,
  ⟨3415459,3705687⟩,
  ⟨3415394,3705627⟩,
  ⟨3415329,3705568⟩,
  ⟨3415265,3705509⟩,
  ⟨3415200,3705450⟩,
  ⟨3415136,3705391⟩,
  ⟨3415071,3705332⟩,
  ⟨3415007,3705273⟩
]

theorem screenA125000Block08544_08576 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08544 screenA125000Boundary08576 screenA125000Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8544 screenA125000Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08576_08608 : List CellEndpoint := [
  ⟨3414943,3705213⟩,
  ⟨3414878,3705154⟩,
  ⟨3414814,3705095⟩,
  ⟨3414749,3705036⟩,
  ⟨3414685,3704977⟩,
  ⟨3414620,3704918⟩,
  ⟨3414556,3704859⟩,
  ⟨3414491,3704800⟩,
  ⟨3414427,3704741⟩,
  ⟨3414362,3704682⟩,
  ⟨3414298,3704623⟩,
  ⟨3414234,3704564⟩,
  ⟨3414169,3704505⟩,
  ⟨3414105,3704446⟩,
  ⟨3414040,3704387⟩,
  ⟨3413976,3704328⟩,
  ⟨3413912,3704269⟩,
  ⟨3413847,3704210⟩,
  ⟨3413783,3704150⟩,
  ⟨3413719,3704092⟩,
  ⟨3413654,3704033⟩,
  ⟨3413590,3703974⟩,
  ⟨3413526,3703915⟩,
  ⟨3413461,3703856⟩,
  ⟨3413397,3703797⟩,
  ⟨3413333,3703738⟩,
  ⟨3413268,3703679⟩,
  ⟨3413204,3703620⟩,
  ⟨3413140,3703561⟩,
  ⟨3413075,3703502⟩,
  ⟨3413011,3703443⟩,
  ⟨3412947,3703384⟩
]

theorem screenA125000Block08576_08608 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08576 screenA125000Boundary08608 screenA125000Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8576 screenA125000Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08608_08640 : List CellEndpoint := [
  ⟨3412883,3703325⟩,
  ⟨3412818,3703266⟩,
  ⟨3412754,3703207⟩,
  ⟨3412690,3703148⟩,
  ⟨3412625,3703089⟩,
  ⟨3412561,3703031⟩,
  ⟨3412497,3702972⟩,
  ⟨3412433,3702913⟩,
  ⟨3412369,3702854⟩,
  ⟨3412304,3702795⟩,
  ⟨3412240,3702736⟩,
  ⟨3412176,3702677⟩,
  ⟨3412112,3702619⟩,
  ⟨3412047,3702560⟩,
  ⟨3411983,3702501⟩,
  ⟨3411919,3702442⟩,
  ⟨3411855,3702383⟩,
  ⟨3411791,3702324⟩,
  ⟨3411727,3702266⟩,
  ⟨3411662,3702207⟩,
  ⟨3411598,3702148⟩,
  ⟨3411534,3702089⟩,
  ⟨3411470,3702030⟩,
  ⟨3411406,3701972⟩,
  ⟨3411342,3701913⟩,
  ⟨3411278,3701854⟩,
  ⟨3411213,3701795⟩,
  ⟨3411149,3701737⟩,
  ⟨3411085,3701678⟩,
  ⟨3411021,3701619⟩,
  ⟨3410957,3701560⟩,
  ⟨3410893,3701502⟩
]

theorem screenA125000Block08608_08640 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08608 screenA125000Boundary08640 screenA125000Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8608 screenA125000Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08640_08672 : List CellEndpoint := [
  ⟨3410829,3701443⟩,
  ⟨3410765,3701384⟩,
  ⟨3410701,3701325⟩,
  ⟨3410637,3701267⟩,
  ⟨3410573,3701208⟩,
  ⟨3410508,3701149⟩,
  ⟨3410444,3701091⟩,
  ⟨3410380,3701032⟩,
  ⟨3410316,3700973⟩,
  ⟨3410252,3700915⟩,
  ⟨3410188,3700856⟩,
  ⟨3410124,3700797⟩,
  ⟨3410060,3700739⟩,
  ⟨3409996,3700680⟩,
  ⟨3409932,3700621⟩,
  ⟨3409868,3700563⟩,
  ⟨3409804,3700504⟩,
  ⟨3409740,3700445⟩,
  ⟨3409676,3700387⟩,
  ⟨3409612,3700328⟩,
  ⟨3409548,3700270⟩,
  ⟨3409484,3700211⟩,
  ⟨3409420,3700152⟩,
  ⟨3409356,3700094⟩,
  ⟨3409292,3700035⟩,
  ⟨3409228,3699977⟩,
  ⟨3409164,3699918⟩,
  ⟨3409100,3699859⟩,
  ⟨3409037,3699801⟩,
  ⟨3408973,3699742⟩,
  ⟨3408909,3699684⟩,
  ⟨3408845,3699625⟩
]

theorem screenA125000Block08640_08672 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08640 screenA125000Boundary08672 screenA125000Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8640 screenA125000Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08672_08704 : List CellEndpoint := [
  ⟨3408781,3699567⟩,
  ⟨3408717,3699508⟩,
  ⟨3408653,3699450⟩,
  ⟨3408589,3699391⟩,
  ⟨3408525,3699333⟩,
  ⟨3408461,3699274⟩,
  ⟨3408398,3699216⟩,
  ⟨3408334,3699157⟩,
  ⟨3408270,3699099⟩,
  ⟨3408206,3699040⟩,
  ⟨3408142,3698982⟩,
  ⟨3408078,3698923⟩,
  ⟨3408015,3698865⟩,
  ⟨3407951,3698806⟩,
  ⟨3407887,3698748⟩,
  ⟨3407823,3698689⟩,
  ⟨3407759,3698631⟩,
  ⟨3407695,3698572⟩,
  ⟨3407632,3698514⟩,
  ⟨3407568,3698456⟩,
  ⟨3407504,3698397⟩,
  ⟨3407440,3698339⟩,
  ⟨3407377,3698280⟩,
  ⟨3407313,3698222⟩,
  ⟨3407249,3698164⟩,
  ⟨3407185,3698105⟩,
  ⟨3407122,3698047⟩,
  ⟨3407058,3697988⟩,
  ⟨3406994,3697930⟩,
  ⟨3406930,3697872⟩,
  ⟨3406867,3697813⟩,
  ⟨3406803,3697755⟩
]

theorem screenA125000Block08672_08704 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08672 screenA125000Boundary08704 screenA125000Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8672 screenA125000Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08192_08256 : List CellEndpoint := screenA125000Rows08192_08224++screenA125000Rows08224_08256
theorem screenA125000Block08192_08256 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08192 screenA125000Boundary08256 screenA125000Rows08192_08256 :=
  screenA125000Block08192_08224.append screenA125000Block08224_08256

def screenA125000Rows08256_08320 : List CellEndpoint := screenA125000Rows08256_08288++screenA125000Rows08288_08320
theorem screenA125000Block08256_08320 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08256 screenA125000Boundary08320 screenA125000Rows08256_08320 :=
  screenA125000Block08256_08288.append screenA125000Block08288_08320

def screenA125000Rows08192_08320 : List CellEndpoint := screenA125000Rows08192_08256++screenA125000Rows08256_08320
theorem screenA125000Block08192_08320 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08192 screenA125000Boundary08320 screenA125000Rows08192_08320 :=
  screenA125000Block08192_08256.append screenA125000Block08256_08320

def screenA125000Rows08320_08384 : List CellEndpoint := screenA125000Rows08320_08352++screenA125000Rows08352_08384
theorem screenA125000Block08320_08384 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08320 screenA125000Boundary08384 screenA125000Rows08320_08384 :=
  screenA125000Block08320_08352.append screenA125000Block08352_08384

def screenA125000Rows08384_08448 : List CellEndpoint := screenA125000Rows08384_08416++screenA125000Rows08416_08448
theorem screenA125000Block08384_08448 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08384 screenA125000Boundary08448 screenA125000Rows08384_08448 :=
  screenA125000Block08384_08416.append screenA125000Block08416_08448

def screenA125000Rows08320_08448 : List CellEndpoint := screenA125000Rows08320_08384++screenA125000Rows08384_08448
theorem screenA125000Block08320_08448 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08320 screenA125000Boundary08448 screenA125000Rows08320_08448 :=
  screenA125000Block08320_08384.append screenA125000Block08384_08448

def screenA125000Rows08192_08448 : List CellEndpoint := screenA125000Rows08192_08320++screenA125000Rows08320_08448
theorem screenA125000Block08192_08448 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08192 screenA125000Boundary08448 screenA125000Rows08192_08448 :=
  screenA125000Block08192_08320.append screenA125000Block08320_08448

def screenA125000Rows08448_08512 : List CellEndpoint := screenA125000Rows08448_08480++screenA125000Rows08480_08512
theorem screenA125000Block08448_08512 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08448 screenA125000Boundary08512 screenA125000Rows08448_08512 :=
  screenA125000Block08448_08480.append screenA125000Block08480_08512

def screenA125000Rows08512_08576 : List CellEndpoint := screenA125000Rows08512_08544++screenA125000Rows08544_08576
theorem screenA125000Block08512_08576 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08512 screenA125000Boundary08576 screenA125000Rows08512_08576 :=
  screenA125000Block08512_08544.append screenA125000Block08544_08576

def screenA125000Rows08448_08576 : List CellEndpoint := screenA125000Rows08448_08512++screenA125000Rows08512_08576
theorem screenA125000Block08448_08576 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08448 screenA125000Boundary08576 screenA125000Rows08448_08576 :=
  screenA125000Block08448_08512.append screenA125000Block08512_08576

def screenA125000Rows08576_08640 : List CellEndpoint := screenA125000Rows08576_08608++screenA125000Rows08608_08640
theorem screenA125000Block08576_08640 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08576 screenA125000Boundary08640 screenA125000Rows08576_08640 :=
  screenA125000Block08576_08608.append screenA125000Block08608_08640

def screenA125000Rows08640_08704 : List CellEndpoint := screenA125000Rows08640_08672++screenA125000Rows08672_08704
theorem screenA125000Block08640_08704 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08640 screenA125000Boundary08704 screenA125000Rows08640_08704 :=
  screenA125000Block08640_08672.append screenA125000Block08672_08704

def screenA125000Rows08576_08704 : List CellEndpoint := screenA125000Rows08576_08640++screenA125000Rows08640_08704
theorem screenA125000Block08576_08704 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08576 screenA125000Boundary08704 screenA125000Rows08576_08704 :=
  screenA125000Block08576_08640.append screenA125000Block08640_08704

def screenA125000Rows08448_08704 : List CellEndpoint := screenA125000Rows08448_08576++screenA125000Rows08576_08704
theorem screenA125000Block08448_08704 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08448 screenA125000Boundary08704 screenA125000Rows08448_08704 :=
  screenA125000Block08448_08576.append screenA125000Block08576_08704

def screenA125000Rows08192_08704 : List CellEndpoint := screenA125000Rows08192_08448++screenA125000Rows08448_08704
theorem screenA125000Block08192_08704 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08192 screenA125000Boundary08704 screenA125000Rows08192_08704 :=
  screenA125000Block08192_08448.append screenA125000Block08448_08704

end V8.RealModel.ScreenGrid
