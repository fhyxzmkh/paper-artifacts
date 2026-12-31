import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows07680_07712 : List CellEndpoint := [
  ⟨3417820,3707275⟩,
  ⟨3417748,3707209⟩,
  ⟨3417677,3707143⟩,
  ⟨3417605,3707077⟩,
  ⟨3417533,3707011⟩,
  ⟨3417462,3706945⟩,
  ⟨3417390,3706879⟩,
  ⟨3417319,3706813⟩,
  ⟨3417247,3706747⟩,
  ⟨3417176,3706681⟩,
  ⟨3417104,3706615⟩,
  ⟨3417033,3706550⟩,
  ⟨3416961,3706484⟩,
  ⟨3416890,3706418⟩,
  ⟨3416818,3706352⟩,
  ⟨3416747,3706286⟩,
  ⟨3416675,3706220⟩,
  ⟨3416604,3706154⟩,
  ⟨3416532,3706089⟩,
  ⟨3416461,3706023⟩,
  ⟨3416389,3705957⟩,
  ⟨3416318,3705891⟩,
  ⟨3416246,3705825⟩,
  ⟨3416175,3705759⟩,
  ⟨3416103,3705694⟩,
  ⟨3416032,3705628⟩,
  ⟨3415961,3705562⟩,
  ⟨3415889,3705496⟩,
  ⟨3415818,3705431⟩,
  ⟨3415746,3705365⟩,
  ⟨3415675,3705299⟩,
  ⟨3415604,3705233⟩
]

theorem screenA102700Block07680_07712 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07680 screenA102700Boundary07712 screenA102700Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7680 screenA102700Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07712_07744 : List CellEndpoint := [
  ⟨3415532,3705168⟩,
  ⟨3415461,3705102⟩,
  ⟨3415390,3705036⟩,
  ⟨3415318,3704970⟩,
  ⟨3415247,3704905⟩,
  ⟨3415176,3704839⟩,
  ⟨3415104,3704773⟩,
  ⟨3415033,3704708⟩,
  ⟨3414962,3704642⟩,
  ⟨3414890,3704576⟩,
  ⟨3414819,3704511⟩,
  ⟨3414748,3704445⟩,
  ⟨3414677,3704379⟩,
  ⟨3414605,3704314⟩,
  ⟨3414534,3704248⟩,
  ⟨3414463,3704182⟩,
  ⟨3414392,3704117⟩,
  ⟨3414320,3704051⟩,
  ⟨3414249,3703986⟩,
  ⟨3414178,3703920⟩,
  ⟨3414107,3703854⟩,
  ⟨3414035,3703789⟩,
  ⟨3413964,3703723⟩,
  ⟨3413893,3703658⟩,
  ⟨3413822,3703592⟩,
  ⟨3413751,3703527⟩,
  ⟨3413679,3703461⟩,
  ⟨3413608,3703395⟩,
  ⟨3413537,3703330⟩,
  ⟨3413466,3703264⟩,
  ⟨3413395,3703199⟩,
  ⟨3413324,3703133⟩
]

theorem screenA102700Block07712_07744 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07712 screenA102700Boundary07744 screenA102700Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7712 screenA102700Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07744_07776 : List CellEndpoint := [
  ⟨3413253,3703068⟩,
  ⟨3413181,3703002⟩,
  ⟨3413110,3702937⟩,
  ⟨3413039,3702871⟩,
  ⟨3412968,3702806⟩,
  ⟨3412897,3702741⟩,
  ⟨3412826,3702675⟩,
  ⟨3412755,3702610⟩,
  ⟨3412684,3702544⟩,
  ⟨3412613,3702479⟩,
  ⟨3412542,3702413⟩,
  ⟨3412471,3702348⟩,
  ⟨3412400,3702283⟩,
  ⟨3412329,3702217⟩,
  ⟨3412258,3702152⟩,
  ⟨3412187,3702086⟩,
  ⟨3412116,3702021⟩,
  ⟨3412045,3701956⟩,
  ⟨3411974,3701890⟩,
  ⟨3411903,3701825⟩,
  ⟨3411832,3701760⟩,
  ⟨3411761,3701694⟩,
  ⟨3411690,3701629⟩,
  ⟨3411619,3701564⟩,
  ⟨3411548,3701498⟩,
  ⟨3411477,3701433⟩,
  ⟨3411406,3701368⟩,
  ⟨3411335,3701302⟩,
  ⟨3411264,3701237⟩,
  ⟨3411193,3701172⟩,
  ⟨3411122,3701106⟩,
  ⟨3411051,3701041⟩
]

theorem screenA102700Block07744_07776 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07744 screenA102700Boundary07776 screenA102700Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7744 screenA102700Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07776_07808 : List CellEndpoint := [
  ⟨3410981,3700976⟩,
  ⟨3410910,3700911⟩,
  ⟨3410839,3700845⟩,
  ⟨3410768,3700780⟩,
  ⟨3410697,3700715⟩,
  ⟨3410626,3700650⟩,
  ⟨3410555,3700585⟩,
  ⟨3410484,3700519⟩,
  ⟨3410414,3700454⟩,
  ⟨3410343,3700389⟩,
  ⟨3410272,3700324⟩,
  ⟨3410201,3700259⟩,
  ⟨3410130,3700193⟩,
  ⟨3410060,3700128⟩,
  ⟨3409989,3700063⟩,
  ⟨3409918,3699998⟩,
  ⟨3409847,3699933⟩,
  ⟨3409777,3699868⟩,
  ⟨3409706,3699802⟩,
  ⟨3409635,3699737⟩,
  ⟨3409564,3699672⟩,
  ⟨3409494,3699607⟩,
  ⟨3409423,3699542⟩,
  ⟨3409352,3699477⟩,
  ⟨3409281,3699412⟩,
  ⟨3409211,3699347⟩,
  ⟨3409140,3699282⟩,
  ⟨3409069,3699217⟩,
  ⟨3408999,3699152⟩,
  ⟨3408928,3699087⟩,
  ⟨3408857,3699022⟩,
  ⟨3408787,3698956⟩
]

theorem screenA102700Block07776_07808 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07776 screenA102700Boundary07808 screenA102700Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7776 screenA102700Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07808_07840 : List CellEndpoint := [
  ⟨3408716,3698891⟩,
  ⟨3408645,3698826⟩,
  ⟨3408575,3698761⟩,
  ⟨3408504,3698696⟩,
  ⟨3408433,3698631⟩,
  ⟨3408363,3698566⟩,
  ⟨3408292,3698501⟩,
  ⟨3408222,3698436⟩,
  ⟨3408151,3698372⟩,
  ⟨3408080,3698307⟩,
  ⟨3408010,3698242⟩,
  ⟨3407939,3698177⟩,
  ⟨3407869,3698112⟩,
  ⟨3407798,3698047⟩,
  ⟨3407728,3697982⟩,
  ⟨3407657,3697917⟩,
  ⟨3407587,3697852⟩,
  ⟨3407516,3697787⟩,
  ⟨3407446,3697722⟩,
  ⟨3407375,3697657⟩,
  ⟨3407305,3697592⟩,
  ⟨3407234,3697528⟩,
  ⟨3407164,3697463⟩,
  ⟨3407093,3697398⟩,
  ⟨3407023,3697333⟩,
  ⟨3406952,3697268⟩,
  ⟨3406882,3697203⟩,
  ⟨3406811,3697139⟩,
  ⟨3406741,3697074⟩,
  ⟨3406670,3697009⟩,
  ⟨3406600,3696944⟩,
  ⟨3406530,3696879⟩
]

theorem screenA102700Block07808_07840 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07808 screenA102700Boundary07840 screenA102700Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7808 screenA102700Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07840_07872 : List CellEndpoint := [
  ⟨3406459,3696814⟩,
  ⟨3406389,3696750⟩,
  ⟨3406318,3696685⟩,
  ⟨3406248,3696620⟩,
  ⟨3406177,3696555⟩,
  ⟨3406107,3696491⟩,
  ⟨3406037,3696426⟩,
  ⟨3405966,3696361⟩,
  ⟨3405896,3696296⟩,
  ⟨3405826,3696232⟩,
  ⟨3405755,3696167⟩,
  ⟨3405685,3696102⟩,
  ⟨3405615,3696038⟩,
  ⟨3405544,3695973⟩,
  ⟨3405474,3695908⟩,
  ⟨3405404,3695843⟩,
  ⟨3405333,3695779⟩,
  ⟨3405263,3695714⟩,
  ⟨3405193,3695649⟩,
  ⟨3405123,3695585⟩,
  ⟨3405052,3695520⟩,
  ⟨3404982,3695456⟩,
  ⟨3404912,3695391⟩,
  ⟨3404841,3695326⟩,
  ⟨3404771,3695262⟩,
  ⟨3404701,3695197⟩,
  ⟨3404631,3695132⟩,
  ⟨3404561,3695068⟩,
  ⟨3404490,3695003⟩,
  ⟨3404420,3694939⟩,
  ⟨3404350,3694874⟩,
  ⟨3404280,3694810⟩
]

theorem screenA102700Block07840_07872 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07840 screenA102700Boundary07872 screenA102700Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7840 screenA102700Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07872_07904 : List CellEndpoint := [
  ⟨3404210,3694745⟩,
  ⟨3404139,3694680⟩,
  ⟨3404069,3694616⟩,
  ⟨3403999,3694551⟩,
  ⟨3403929,3694487⟩,
  ⟨3403859,3694422⟩,
  ⟨3403789,3694358⟩,
  ⟨3403718,3694293⟩,
  ⟨3403648,3694229⟩,
  ⟨3403578,3694164⟩,
  ⟨3403508,3694100⟩,
  ⟨3403438,3694035⟩,
  ⟨3403368,3693971⟩,
  ⟨3403298,3693906⟩,
  ⟨3403228,3693842⟩,
  ⟨3403158,3693777⟩,
  ⟨3403088,3693713⟩,
  ⟨3403018,3693649⟩,
  ⟨3402947,3693584⟩,
  ⟨3402877,3693520⟩,
  ⟨3402807,3693455⟩,
  ⟨3402737,3693391⟩,
  ⟨3402667,3693326⟩,
  ⟨3402597,3693262⟩,
  ⟨3402527,3693198⟩,
  ⟨3402457,3693133⟩,
  ⟨3402387,3693069⟩,
  ⟨3402317,3693005⟩,
  ⟨3402247,3692940⟩,
  ⟨3402177,3692876⟩,
  ⟨3402107,3692811⟩,
  ⟨3402038,3692747⟩
]

theorem screenA102700Block07872_07904 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07872 screenA102700Boundary07904 screenA102700Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7872 screenA102700Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07904_07936 : List CellEndpoint := [
  ⟨3401968,3692683⟩,
  ⟨3401898,3692618⟩,
  ⟨3401828,3692554⟩,
  ⟨3401758,3692490⟩,
  ⟨3401688,3692426⟩,
  ⟨3401618,3692361⟩,
  ⟨3401548,3692297⟩,
  ⟨3401478,3692233⟩,
  ⟨3401408,3692168⟩,
  ⟨3401338,3692104⟩,
  ⟨3401268,3692040⟩,
  ⟨3401199,3691976⟩,
  ⟨3401129,3691911⟩,
  ⟨3401059,3691847⟩,
  ⟨3400989,3691783⟩,
  ⟨3400919,3691719⟩,
  ⟨3400849,3691654⟩,
  ⟨3400779,3691590⟩,
  ⟨3400710,3691526⟩,
  ⟨3400640,3691462⟩,
  ⟨3400570,3691398⟩,
  ⟨3400500,3691333⟩,
  ⟨3400430,3691269⟩,
  ⟨3400361,3691205⟩,
  ⟨3400291,3691141⟩,
  ⟨3400221,3691077⟩,
  ⟨3400151,3691013⟩,
  ⟨3400081,3690949⟩,
  ⟨3400012,3690884⟩,
  ⟨3399942,3690820⟩,
  ⟨3399872,3690756⟩,
  ⟨3399803,3690692⟩
]

theorem screenA102700Block07904_07936 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07904 screenA102700Boundary07936 screenA102700Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7904 screenA102700Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07936_07968 : List CellEndpoint := [
  ⟨3399733,3690628⟩,
  ⟨3399663,3690564⟩,
  ⟨3399593,3690500⟩,
  ⟨3399524,3690436⟩,
  ⟨3399454,3690372⟩,
  ⟨3399384,3690308⟩,
  ⟨3399315,3690243⟩,
  ⟨3399245,3690179⟩,
  ⟨3399175,3690115⟩,
  ⟨3399106,3690051⟩,
  ⟨3399036,3689987⟩,
  ⟨3398966,3689923⟩,
  ⟨3398897,3689859⟩,
  ⟨3398827,3689795⟩,
  ⟨3398757,3689731⟩,
  ⟨3398688,3689667⟩,
  ⟨3398618,3689603⟩,
  ⟨3398549,3689539⟩,
  ⟨3398479,3689475⟩,
  ⟨3398409,3689411⟩,
  ⟨3398340,3689347⟩,
  ⟨3398270,3689283⟩,
  ⟨3398201,3689219⟩,
  ⟨3398131,3689155⟩,
  ⟨3398062,3689092⟩,
  ⟨3397992,3689028⟩,
  ⟨3397922,3688964⟩,
  ⟨3397853,3688900⟩,
  ⟨3397783,3688836⟩,
  ⟨3397714,3688772⟩,
  ⟨3397644,3688708⟩,
  ⟨3397575,3688644⟩
]

theorem screenA102700Block07936_07968 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07936 screenA102700Boundary07968 screenA102700Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7936 screenA102700Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07968_08000 : List CellEndpoint := [
  ⟨3397505,3688580⟩,
  ⟨3397436,3688516⟩,
  ⟨3397366,3688453⟩,
  ⟨3397297,3688389⟩,
  ⟨3397227,3688325⟩,
  ⟨3397158,3688261⟩,
  ⟨3397088,3688197⟩,
  ⟨3397019,3688133⟩,
  ⟨3396950,3688070⟩,
  ⟨3396880,3688006⟩,
  ⟨3396811,3687942⟩,
  ⟨3396741,3687878⟩,
  ⟨3396672,3687814⟩,
  ⟨3396602,3687751⟩,
  ⟨3396533,3687687⟩,
  ⟨3396464,3687623⟩,
  ⟨3396394,3687559⟩,
  ⟨3396325,3687495⟩,
  ⟨3396256,3687432⟩,
  ⟨3396186,3687368⟩,
  ⟨3396117,3687304⟩,
  ⟨3396047,3687241⟩,
  ⟨3395978,3687177⟩,
  ⟨3395909,3687113⟩,
  ⟨3395839,3687049⟩,
  ⟨3395770,3686986⟩,
  ⟨3395701,3686922⟩,
  ⟨3395632,3686858⟩,
  ⟨3395562,3686795⟩,
  ⟨3395493,3686731⟩,
  ⟨3395424,3686667⟩,
  ⟨3395354,3686604⟩
]

theorem screenA102700Block07968_08000 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07968 screenA102700Boundary08000 screenA102700Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 7968 screenA102700Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08000_08032 : List CellEndpoint := [
  ⟨3395285,3686540⟩,
  ⟨3395216,3686476⟩,
  ⟨3395147,3686413⟩,
  ⟨3395077,3686349⟩,
  ⟨3395008,3686285⟩,
  ⟨3394939,3686222⟩,
  ⟨3394870,3686158⟩,
  ⟨3394800,3686095⟩,
  ⟨3394731,3686031⟩,
  ⟨3394662,3685967⟩,
  ⟨3394593,3685904⟩,
  ⟨3394524,3685840⟩,
  ⟨3394454,3685777⟩,
  ⟨3394385,3685713⟩,
  ⟨3394316,3685650⟩,
  ⟨3394247,3685586⟩,
  ⟨3394178,3685522⟩,
  ⟨3394109,3685459⟩,
  ⟨3394039,3685395⟩,
  ⟨3393970,3685332⟩,
  ⟨3393901,3685268⟩,
  ⟨3393832,3685205⟩,
  ⟨3393763,3685141⟩,
  ⟨3393694,3685078⟩,
  ⟨3393625,3685014⟩,
  ⟨3393556,3684951⟩,
  ⟨3393486,3684887⟩,
  ⟨3393417,3684824⟩,
  ⟨3393348,3684760⟩,
  ⟨3393279,3684697⟩,
  ⟨3393210,3684634⟩,
  ⟨3393141,3684570⟩
]

theorem screenA102700Block08000_08032 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08000 screenA102700Boundary08032 screenA102700Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8000 screenA102700Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08032_08064 : List CellEndpoint := [
  ⟨3393072,3684507⟩,
  ⟨3393003,3684443⟩,
  ⟨3392934,3684380⟩,
  ⟨3392865,3684316⟩,
  ⟨3392796,3684253⟩,
  ⟨3392727,3684190⟩,
  ⟨3392658,3684126⟩,
  ⟨3392589,3684063⟩,
  ⟨3392520,3683999⟩,
  ⟨3392451,3683936⟩,
  ⟨3392382,3683873⟩,
  ⟨3392313,3683809⟩,
  ⟨3392244,3683746⟩,
  ⟨3392175,3683683⟩,
  ⟨3392106,3683619⟩,
  ⟨3392037,3683556⟩,
  ⟨3391968,3683493⟩,
  ⟨3391899,3683429⟩,
  ⟨3391830,3683366⟩,
  ⟨3391761,3683303⟩,
  ⟨3391693,3683240⟩,
  ⟨3391624,3683176⟩,
  ⟨3391555,3683113⟩,
  ⟨3391486,3683050⟩,
  ⟨3391417,3682986⟩,
  ⟨3391348,3682923⟩,
  ⟨3391279,3682860⟩,
  ⟨3391210,3682797⟩,
  ⟨3391142,3682733⟩,
  ⟨3391073,3682670⟩,
  ⟨3391004,3682607⟩,
  ⟨3390935,3682544⟩
]

theorem screenA102700Block08032_08064 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08032 screenA102700Boundary08064 screenA102700Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8032 screenA102700Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08064_08096 : List CellEndpoint := [
  ⟨3390866,3682481⟩,
  ⟨3390797,3682417⟩,
  ⟨3390729,3682354⟩,
  ⟨3390660,3682291⟩,
  ⟨3390591,3682228⟩,
  ⟨3390522,3682165⟩,
  ⟨3390453,3682101⟩,
  ⟨3390385,3682038⟩,
  ⟨3390316,3681975⟩,
  ⟨3390247,3681912⟩,
  ⟨3390178,3681849⟩,
  ⟨3390110,3681786⟩,
  ⟨3390041,3681723⟩,
  ⟨3389972,3681659⟩,
  ⟨3389903,3681596⟩,
  ⟨3389835,3681533⟩,
  ⟨3389766,3681470⟩,
  ⟨3389697,3681407⟩,
  ⟨3389628,3681344⟩,
  ⟨3389560,3681281⟩,
  ⟨3389491,3681218⟩,
  ⟨3389422,3681155⟩,
  ⟨3389354,3681092⟩,
  ⟨3389285,3681029⟩,
  ⟨3389216,3680966⟩,
  ⟨3389148,3680903⟩,
  ⟨3389079,3680839⟩,
  ⟨3389010,3680776⟩,
  ⟨3388942,3680713⟩,
  ⟨3388873,3680650⟩,
  ⟨3388805,3680587⟩,
  ⟨3388736,3680524⟩
]

theorem screenA102700Block08064_08096 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08064 screenA102700Boundary08096 screenA102700Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8064 screenA102700Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08096_08128 : List CellEndpoint := [
  ⟨3388667,3680461⟩,
  ⟨3388599,3680398⟩,
  ⟨3388530,3680335⟩,
  ⟨3388461,3680272⟩,
  ⟨3388393,3680210⟩,
  ⟨3388324,3680147⟩,
  ⟨3388256,3680084⟩,
  ⟨3388187,3680021⟩,
  ⟨3388119,3679958⟩,
  ⟨3388050,3679895⟩,
  ⟨3387982,3679832⟩,
  ⟨3387913,3679769⟩,
  ⟨3387844,3679706⟩,
  ⟨3387776,3679643⟩,
  ⟨3387707,3679580⟩,
  ⟨3387639,3679517⟩,
  ⟨3387570,3679454⟩,
  ⟨3387502,3679392⟩,
  ⟨3387433,3679329⟩,
  ⟨3387365,3679266⟩,
  ⟨3387296,3679203⟩,
  ⟨3387228,3679140⟩,
  ⟨3387160,3679077⟩,
  ⟨3387091,3679014⟩,
  ⟨3387023,3678952⟩,
  ⟨3386954,3678889⟩,
  ⟨3386886,3678826⟩,
  ⟨3386817,3678763⟩,
  ⟨3386749,3678700⟩,
  ⟨3386681,3678638⟩,
  ⟨3386612,3678575⟩,
  ⟨3386544,3678512⟩
]

theorem screenA102700Block08096_08128 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08096 screenA102700Boundary08128 screenA102700Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8096 screenA102700Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08128_08160 : List CellEndpoint := [
  ⟨3386475,3678449⟩,
  ⟨3386407,3678387⟩,
  ⟨3386339,3678324⟩,
  ⟨3386270,3678261⟩,
  ⟨3386202,3678198⟩,
  ⟨3386134,3678136⟩,
  ⟨3386065,3678073⟩,
  ⟨3385997,3678010⟩,
  ⟨3385928,3677947⟩,
  ⟨3385860,3677885⟩,
  ⟨3385792,3677822⟩,
  ⟨3385724,3677759⟩,
  ⟨3385655,3677697⟩,
  ⟨3385587,3677634⟩,
  ⟨3385519,3677571⟩,
  ⟨3385450,3677508⟩,
  ⟨3385382,3677446⟩,
  ⟨3385314,3677383⟩,
  ⟨3385245,3677321⟩,
  ⟨3385177,3677258⟩,
  ⟨3385109,3677195⟩,
  ⟨3385041,3677133⟩,
  ⟨3384972,3677070⟩,
  ⟨3384904,3677007⟩,
  ⟨3384836,3676945⟩,
  ⟨3384768,3676882⟩,
  ⟨3384700,3676820⟩,
  ⟨3384631,3676757⟩,
  ⟨3384563,3676694⟩,
  ⟨3384495,3676632⟩,
  ⟨3384427,3676569⟩,
  ⟨3384359,3676507⟩
]

theorem screenA102700Block08128_08160 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08128 screenA102700Boundary08160 screenA102700Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8128 screenA102700Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows08160_08192 : List CellEndpoint := [
  ⟨3384290,3676444⟩,
  ⟨3384222,3676382⟩,
  ⟨3384154,3676319⟩,
  ⟨3384086,3676256⟩,
  ⟨3384018,3676194⟩,
  ⟨3383950,3676131⟩,
  ⟨3383882,3676069⟩,
  ⟨3383813,3676006⟩,
  ⟨3383745,3675944⟩,
  ⟨3383677,3675881⟩,
  ⟨3383609,3675819⟩,
  ⟨3383541,3675756⟩,
  ⟨3383473,3675694⟩,
  ⟨3383405,3675631⟩,
  ⟨3383337,3675569⟩,
  ⟨3383269,3675507⟩,
  ⟨3383201,3675444⟩,
  ⟨3383133,3675382⟩,
  ⟨3383065,3675319⟩,
  ⟨3382997,3675257⟩,
  ⟨3382928,3675194⟩,
  ⟨3382860,3675132⟩,
  ⟨3382792,3675070⟩,
  ⟨3382724,3675007⟩,
  ⟨3382656,3674945⟩,
  ⟨3382588,3674882⟩,
  ⟨3382520,3674820⟩,
  ⟨3382452,3674758⟩,
  ⟨3382384,3674695⟩,
  ⟨3382316,3674633⟩,
  ⟨3382248,3674570⟩,
  ⟨3382180,3674508⟩
]

theorem screenA102700Block08160_08192 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08160 screenA102700Boundary08192 screenA102700Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 8160 screenA102700Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows07680_07744 : List CellEndpoint := screenA102700Rows07680_07712++screenA102700Rows07712_07744
theorem screenA102700Block07680_07744 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07680 screenA102700Boundary07744 screenA102700Rows07680_07744 :=
  screenA102700Block07680_07712.append screenA102700Block07712_07744

def screenA102700Rows07744_07808 : List CellEndpoint := screenA102700Rows07744_07776++screenA102700Rows07776_07808
theorem screenA102700Block07744_07808 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07744 screenA102700Boundary07808 screenA102700Rows07744_07808 :=
  screenA102700Block07744_07776.append screenA102700Block07776_07808

def screenA102700Rows07680_07808 : List CellEndpoint := screenA102700Rows07680_07744++screenA102700Rows07744_07808
theorem screenA102700Block07680_07808 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07680 screenA102700Boundary07808 screenA102700Rows07680_07808 :=
  screenA102700Block07680_07744.append screenA102700Block07744_07808

def screenA102700Rows07808_07872 : List CellEndpoint := screenA102700Rows07808_07840++screenA102700Rows07840_07872
theorem screenA102700Block07808_07872 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07808 screenA102700Boundary07872 screenA102700Rows07808_07872 :=
  screenA102700Block07808_07840.append screenA102700Block07840_07872

def screenA102700Rows07872_07936 : List CellEndpoint := screenA102700Rows07872_07904++screenA102700Rows07904_07936
theorem screenA102700Block07872_07936 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07872 screenA102700Boundary07936 screenA102700Rows07872_07936 :=
  screenA102700Block07872_07904.append screenA102700Block07904_07936

def screenA102700Rows07808_07936 : List CellEndpoint := screenA102700Rows07808_07872++screenA102700Rows07872_07936
theorem screenA102700Block07808_07936 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07808 screenA102700Boundary07936 screenA102700Rows07808_07936 :=
  screenA102700Block07808_07872.append screenA102700Block07872_07936

def screenA102700Rows07680_07936 : List CellEndpoint := screenA102700Rows07680_07808++screenA102700Rows07808_07936
theorem screenA102700Block07680_07936 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07680 screenA102700Boundary07936 screenA102700Rows07680_07936 :=
  screenA102700Block07680_07808.append screenA102700Block07808_07936

def screenA102700Rows07936_08000 : List CellEndpoint := screenA102700Rows07936_07968++screenA102700Rows07968_08000
theorem screenA102700Block07936_08000 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07936 screenA102700Boundary08000 screenA102700Rows07936_08000 :=
  screenA102700Block07936_07968.append screenA102700Block07968_08000

def screenA102700Rows08000_08064 : List CellEndpoint := screenA102700Rows08000_08032++screenA102700Rows08032_08064
theorem screenA102700Block08000_08064 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08000 screenA102700Boundary08064 screenA102700Rows08000_08064 :=
  screenA102700Block08000_08032.append screenA102700Block08032_08064

def screenA102700Rows07936_08064 : List CellEndpoint := screenA102700Rows07936_08000++screenA102700Rows08000_08064
theorem screenA102700Block07936_08064 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07936 screenA102700Boundary08064 screenA102700Rows07936_08064 :=
  screenA102700Block07936_08000.append screenA102700Block08000_08064

def screenA102700Rows08064_08128 : List CellEndpoint := screenA102700Rows08064_08096++screenA102700Rows08096_08128
theorem screenA102700Block08064_08128 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08064 screenA102700Boundary08128 screenA102700Rows08064_08128 :=
  screenA102700Block08064_08096.append screenA102700Block08096_08128

def screenA102700Rows08128_08192 : List CellEndpoint := screenA102700Rows08128_08160++screenA102700Rows08160_08192
theorem screenA102700Block08128_08192 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08128 screenA102700Boundary08192 screenA102700Rows08128_08192 :=
  screenA102700Block08128_08160.append screenA102700Block08160_08192

def screenA102700Rows08064_08192 : List CellEndpoint := screenA102700Rows08064_08128++screenA102700Rows08128_08192
theorem screenA102700Block08064_08192 : GridCertificateBlock screenA102700Parameters screenA102700Boundary08064 screenA102700Boundary08192 screenA102700Rows08064_08192 :=
  screenA102700Block08064_08128.append screenA102700Block08128_08192

def screenA102700Rows07936_08192 : List CellEndpoint := screenA102700Rows07936_08064++screenA102700Rows08064_08192
theorem screenA102700Block07936_08192 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07936 screenA102700Boundary08192 screenA102700Rows07936_08192 :=
  screenA102700Block07936_08064.append screenA102700Block08064_08192

def screenA102700Rows07680_08192 : List CellEndpoint := screenA102700Rows07680_07936++screenA102700Rows07936_08192
theorem screenA102700Block07680_08192 : GridCertificateBlock screenA102700Parameters screenA102700Boundary07680 screenA102700Boundary08192 screenA102700Rows07680_08192 :=
  screenA102700Block07680_07936.append screenA102700Block07936_08192

end V8.RealModel.ScreenGrid
