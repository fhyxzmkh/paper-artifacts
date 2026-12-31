import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows08704_08736 : List CellEndpoint := [
  ⟨3359046,3653317⟩,
  ⟨3358981,3653258⟩,
  ⟨3358917,3653199⟩,
  ⟨3358852,3653140⟩,
  ⟨3358788,3653081⟩,
  ⟨3358723,3653022⟩,
  ⟨3358659,3652963⟩,
  ⟨3358594,3652904⟩,
  ⟨3358530,3652845⟩,
  ⟨3358465,3652786⟩,
  ⟨3358401,3652727⟩,
  ⟨3358337,3652669⟩,
  ⟨3358272,3652610⟩,
  ⟨3358208,3652551⟩,
  ⟨3358143,3652492⟩,
  ⟨3358079,3652433⟩,
  ⟨3358015,3652374⟩,
  ⟨3357950,3652315⟩,
  ⟨3357886,3652256⟩,
  ⟨3357821,3652197⟩,
  ⟨3357757,3652139⟩,
  ⟨3357693,3652080⟩,
  ⟨3357628,3652021⟩,
  ⟨3357564,3651962⟩,
  ⟨3357500,3651903⟩,
  ⟨3357435,3651844⟩,
  ⟨3357371,3651786⟩,
  ⟨3357307,3651727⟩,
  ⟨3357242,3651668⟩,
  ⟨3357178,3651609⟩,
  ⟨3357114,3651550⟩,
  ⟨3357049,3651492⟩
]

theorem screenA106600Block08704_08736 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08704 screenA106600Boundary08736 screenA106600Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8704 screenA106600Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08736_08768 : List CellEndpoint := [
  ⟨3356985,3651433⟩,
  ⟨3356921,3651374⟩,
  ⟨3356856,3651315⟩,
  ⟨3356792,3651256⟩,
  ⟨3356728,3651198⟩,
  ⟨3356664,3651139⟩,
  ⟨3356599,3651080⟩,
  ⟨3356535,3651021⟩,
  ⟨3356471,3650963⟩,
  ⟨3356407,3650904⟩,
  ⟨3356342,3650845⟩,
  ⟨3356278,3650786⟩,
  ⟨3356214,3650728⟩,
  ⟨3356150,3650669⟩,
  ⟨3356085,3650610⟩,
  ⟨3356021,3650552⟩,
  ⟨3355957,3650493⟩,
  ⟨3355893,3650434⟩,
  ⟨3355829,3650376⟩,
  ⟨3355764,3650317⟩,
  ⟨3355700,3650258⟩,
  ⟨3355636,3650200⟩,
  ⟨3355572,3650141⟩,
  ⟨3355508,3650082⟩,
  ⟨3355444,3650024⟩,
  ⟨3355379,3649965⟩,
  ⟨3355315,3649906⟩,
  ⟨3355251,3649848⟩,
  ⟨3355187,3649789⟩,
  ⟨3355123,3649730⟩,
  ⟨3355059,3649672⟩,
  ⟨3354995,3649613⟩
]

theorem screenA106600Block08736_08768 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08736 screenA106600Boundary08768 screenA106600Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8736 screenA106600Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08768_08800 : List CellEndpoint := [
  ⟨3354931,3649555⟩,
  ⟨3354866,3649496⟩,
  ⟨3354802,3649437⟩,
  ⟨3354738,3649379⟩,
  ⟨3354674,3649320⟩,
  ⟨3354610,3649262⟩,
  ⟨3354546,3649203⟩,
  ⟨3354482,3649145⟩,
  ⟨3354418,3649086⟩,
  ⟨3354354,3649027⟩,
  ⟨3354290,3648969⟩,
  ⟨3354226,3648910⟩,
  ⟨3354162,3648852⟩,
  ⟨3354098,3648793⟩,
  ⟨3354033,3648735⟩,
  ⟨3353969,3648676⟩,
  ⟨3353905,3648618⟩,
  ⟨3353841,3648559⟩,
  ⟨3353777,3648501⟩,
  ⟨3353713,3648442⟩,
  ⟨3353649,3648384⟩,
  ⟨3353585,3648325⟩,
  ⟨3353521,3648267⟩,
  ⟨3353457,3648208⟩,
  ⟨3353393,3648150⟩,
  ⟨3353329,3648091⟩,
  ⟨3353265,3648033⟩,
  ⟨3353201,3647975⟩,
  ⟨3353138,3647916⟩,
  ⟨3353074,3647858⟩,
  ⟨3353010,3647799⟩,
  ⟨3352946,3647741⟩
]

theorem screenA106600Block08768_08800 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08768 screenA106600Boundary08800 screenA106600Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8768 screenA106600Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08800_08832 : List CellEndpoint := [
  ⟨3352882,3647682⟩,
  ⟨3352818,3647624⟩,
  ⟨3352754,3647566⟩,
  ⟨3352690,3647507⟩,
  ⟨3352626,3647449⟩,
  ⟨3352562,3647390⟩,
  ⟨3352498,3647332⟩,
  ⟨3352434,3647274⟩,
  ⟨3352370,3647215⟩,
  ⟨3352307,3647157⟩,
  ⟨3352243,3647099⟩,
  ⟨3352179,3647040⟩,
  ⟨3352115,3646982⟩,
  ⟨3352051,3646924⟩,
  ⟨3351987,3646865⟩,
  ⟨3351923,3646807⟩,
  ⟨3351860,3646749⟩,
  ⟨3351796,3646690⟩,
  ⟨3351732,3646632⟩,
  ⟨3351668,3646574⟩,
  ⟨3351604,3646515⟩,
  ⟨3351540,3646457⟩,
  ⟨3351477,3646399⟩,
  ⟨3351413,3646341⟩,
  ⟨3351349,3646282⟩,
  ⟨3351285,3646224⟩,
  ⟨3351221,3646166⟩,
  ⟨3351158,3646107⟩,
  ⟨3351094,3646049⟩,
  ⟨3351030,3645991⟩,
  ⟨3350966,3645933⟩,
  ⟨3350903,3645874⟩
]

theorem screenA106600Block08800_08832 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08800 screenA106600Boundary08832 screenA106600Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8800 screenA106600Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08832_08864 : List CellEndpoint := [
  ⟨3350839,3645816⟩,
  ⟨3350775,3645758⟩,
  ⟨3350711,3645700⟩,
  ⟨3350648,3645642⟩,
  ⟨3350584,3645583⟩,
  ⟨3350520,3645525⟩,
  ⟨3350457,3645467⟩,
  ⟨3350393,3645409⟩,
  ⟨3350329,3645351⟩,
  ⟨3350266,3645292⟩,
  ⟨3350202,3645234⟩,
  ⟨3350138,3645176⟩,
  ⟨3350074,3645118⟩,
  ⟨3350011,3645060⟩,
  ⟨3349947,3645002⟩,
  ⟨3349883,3644944⟩,
  ⟨3349820,3644885⟩,
  ⟨3349756,3644827⟩,
  ⟨3349693,3644769⟩,
  ⟨3349629,3644711⟩,
  ⟨3349565,3644653⟩,
  ⟨3349502,3644595⟩,
  ⟨3349438,3644537⟩,
  ⟨3349374,3644479⟩,
  ⟨3349311,3644420⟩,
  ⟨3349247,3644362⟩,
  ⟨3349184,3644304⟩,
  ⟨3349120,3644246⟩,
  ⟨3349057,3644188⟩,
  ⟨3348993,3644130⟩,
  ⟨3348929,3644072⟩,
  ⟨3348866,3644014⟩
]

theorem screenA106600Block08832_08864 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08832 screenA106600Boundary08864 screenA106600Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8832 screenA106600Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08864_08896 : List CellEndpoint := [
  ⟨3348802,3643956⟩,
  ⟨3348739,3643898⟩,
  ⟨3348675,3643840⟩,
  ⟨3348612,3643782⟩,
  ⟨3348548,3643724⟩,
  ⟨3348484,3643666⟩,
  ⟨3348421,3643608⟩,
  ⟨3348357,3643550⟩,
  ⟨3348294,3643492⟩,
  ⟨3348230,3643434⟩,
  ⟨3348167,3643376⟩,
  ⟨3348103,3643318⟩,
  ⟨3348040,3643260⟩,
  ⟨3347976,3643202⟩,
  ⟨3347913,3643144⟩,
  ⟨3347849,3643086⟩,
  ⟨3347786,3643028⟩,
  ⟨3347722,3642970⟩,
  ⟨3347659,3642912⟩,
  ⟨3347596,3642854⟩,
  ⟨3347532,3642796⟩,
  ⟨3347469,3642738⟩,
  ⟨3347405,3642680⟩,
  ⟨3347342,3642623⟩,
  ⟨3347278,3642565⟩,
  ⟨3347215,3642507⟩,
  ⟨3347151,3642449⟩,
  ⟨3347088,3642391⟩,
  ⟨3347025,3642333⟩,
  ⟨3346961,3642275⟩,
  ⟨3346898,3642217⟩,
  ⟨3346834,3642159⟩
]

theorem screenA106600Block08864_08896 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08864 screenA106600Boundary08896 screenA106600Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8864 screenA106600Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08896_08928 : List CellEndpoint := [
  ⟨3346771,3642102⟩,
  ⟨3346708,3642044⟩,
  ⟨3346644,3641986⟩,
  ⟨3346581,3641928⟩,
  ⟨3346518,3641870⟩,
  ⟨3346454,3641812⟩,
  ⟨3346391,3641755⟩,
  ⟨3346328,3641697⟩,
  ⟨3346264,3641639⟩,
  ⟨3346201,3641581⟩,
  ⟨3346138,3641523⟩,
  ⟨3346074,3641465⟩,
  ⟨3346011,3641408⟩,
  ⟨3345948,3641350⟩,
  ⟨3345884,3641292⟩,
  ⟨3345821,3641234⟩,
  ⟨3345758,3641177⟩,
  ⟨3345694,3641119⟩,
  ⟨3345631,3641061⟩,
  ⟨3345568,3641003⟩,
  ⟨3345505,3640946⟩,
  ⟨3345441,3640888⟩,
  ⟨3345378,3640830⟩,
  ⟨3345315,3640772⟩,
  ⟨3345252,3640715⟩,
  ⟨3345188,3640657⟩,
  ⟨3345125,3640599⟩,
  ⟨3345062,3640541⟩,
  ⟨3344999,3640484⟩,
  ⟨3344935,3640426⟩,
  ⟨3344872,3640368⟩,
  ⟨3344809,3640311⟩
]

theorem screenA106600Block08896_08928 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08896 screenA106600Boundary08928 screenA106600Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8896 screenA106600Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08928_08960 : List CellEndpoint := [
  ⟨3344746,3640253⟩,
  ⟨3344683,3640195⟩,
  ⟨3344619,3640138⟩,
  ⟨3344556,3640080⟩,
  ⟨3344493,3640022⟩,
  ⟨3344430,3639965⟩,
  ⟨3344367,3639907⟩,
  ⟨3344303,3639849⟩,
  ⟨3344240,3639792⟩,
  ⟨3344177,3639734⟩,
  ⟨3344114,3639676⟩,
  ⟨3344051,3639619⟩,
  ⟨3343988,3639561⟩,
  ⟨3343925,3639504⟩,
  ⟨3343862,3639446⟩,
  ⟨3343798,3639388⟩,
  ⟨3343735,3639331⟩,
  ⟨3343672,3639273⟩,
  ⟨3343609,3639216⟩,
  ⟨3343546,3639158⟩,
  ⟨3343483,3639101⟩,
  ⟨3343420,3639043⟩,
  ⟨3343357,3638985⟩,
  ⟨3343294,3638928⟩,
  ⟨3343231,3638870⟩,
  ⟨3343168,3638813⟩,
  ⟨3343104,3638755⟩,
  ⟨3343041,3638698⟩,
  ⟨3342978,3638640⟩,
  ⟨3342915,3638583⟩,
  ⟨3342852,3638525⟩,
  ⟨3342789,3638468⟩
]

theorem screenA106600Block08928_08960 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08928 screenA106600Boundary08960 screenA106600Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8928 screenA106600Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08960_08992 : List CellEndpoint := [
  ⟨3342726,3638410⟩,
  ⟨3342663,3638353⟩,
  ⟨3342600,3638295⟩,
  ⟨3342537,3638238⟩,
  ⟨3342474,3638180⟩,
  ⟨3342411,3638123⟩,
  ⟨3342348,3638065⟩,
  ⟨3342285,3638008⟩,
  ⟨3342222,3637950⟩,
  ⟨3342159,3637893⟩,
  ⟨3342096,3637835⟩,
  ⟨3342033,3637778⟩,
  ⟨3341970,3637721⟩,
  ⟨3341907,3637663⟩,
  ⟨3341844,3637606⟩,
  ⟨3341782,3637548⟩,
  ⟨3341719,3637491⟩,
  ⟨3341656,3637434⟩,
  ⟨3341593,3637376⟩,
  ⟨3341530,3637319⟩,
  ⟨3341467,3637261⟩,
  ⟨3341404,3637204⟩,
  ⟨3341341,3637147⟩,
  ⟨3341278,3637089⟩,
  ⟨3341215,3637032⟩,
  ⟨3341152,3636974⟩,
  ⟨3341089,3636917⟩,
  ⟨3341027,3636860⟩,
  ⟨3340964,3636802⟩,
  ⟨3340901,3636745⟩,
  ⟨3340838,3636688⟩,
  ⟨3340775,3636630⟩
]

theorem screenA106600Block08960_08992 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08960 screenA106600Boundary08992 screenA106600Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8960 screenA106600Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08992_09024 : List CellEndpoint := [
  ⟨3340712,3636573⟩,
  ⟨3340649,3636516⟩,
  ⟨3340587,3636458⟩,
  ⟨3340524,3636401⟩,
  ⟨3340461,3636344⟩,
  ⟨3340398,3636287⟩,
  ⟨3340335,3636229⟩,
  ⟨3340273,3636172⟩,
  ⟨3340210,3636115⟩,
  ⟨3340147,3636057⟩,
  ⟨3340084,3636000⟩,
  ⟨3340021,3635943⟩,
  ⟨3339959,3635886⟩,
  ⟨3339896,3635828⟩,
  ⟨3339833,3635771⟩,
  ⟨3339770,3635714⟩,
  ⟨3339708,3635657⟩,
  ⟨3339645,3635599⟩,
  ⟨3339582,3635542⟩,
  ⟨3339519,3635485⟩,
  ⟨3339457,3635428⟩,
  ⟨3339394,3635371⟩,
  ⟨3339331,3635313⟩,
  ⟨3339268,3635256⟩,
  ⟨3339206,3635199⟩,
  ⟨3339143,3635142⟩,
  ⟨3339080,3635085⟩,
  ⟨3339018,3635028⟩,
  ⟨3338955,3634970⟩,
  ⟨3338892,3634913⟩,
  ⟨3338830,3634856⟩,
  ⟨3338767,3634799⟩
]

theorem screenA106600Block08992_09024 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08992 screenA106600Boundary09024 screenA106600Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 8992 screenA106600Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09024_09056 : List CellEndpoint := [
  ⟨3338704,3634742⟩,
  ⟨3338642,3634685⟩,
  ⟨3338579,3634627⟩,
  ⟨3338516,3634570⟩,
  ⟨3338454,3634513⟩,
  ⟨3338391,3634456⟩,
  ⟨3338328,3634399⟩,
  ⟨3338266,3634342⟩,
  ⟨3338203,3634285⟩,
  ⟨3338141,3634228⟩,
  ⟨3338078,3634171⟩,
  ⟨3338015,3634114⟩,
  ⟨3337953,3634056⟩,
  ⟨3337890,3633999⟩,
  ⟨3337827,3633942⟩,
  ⟨3337765,3633885⟩,
  ⟨3337702,3633828⟩,
  ⟨3337640,3633771⟩,
  ⟨3337577,3633714⟩,
  ⟨3337515,3633657⟩,
  ⟨3337452,3633600⟩,
  ⟨3337389,3633543⟩,
  ⟨3337327,3633486⟩,
  ⟨3337264,3633429⟩,
  ⟨3337202,3633372⟩,
  ⟨3337139,3633315⟩,
  ⟨3337077,3633258⟩,
  ⟨3337014,3633201⟩,
  ⟨3336952,3633144⟩,
  ⟨3336889,3633087⟩,
  ⟨3336827,3633030⟩,
  ⟨3336764,3632973⟩
]

theorem screenA106600Block09024_09056 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09024 screenA106600Boundary09056 screenA106600Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9024 screenA106600Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09056_09088 : List CellEndpoint := [
  ⟨3336702,3632916⟩,
  ⟨3336639,3632859⟩,
  ⟨3336577,3632802⟩,
  ⟨3336514,3632745⟩,
  ⟨3336452,3632688⟩,
  ⟨3336389,3632631⟩,
  ⟨3336327,3632574⟩,
  ⟨3336264,3632517⟩,
  ⟨3336202,3632461⟩,
  ⟨3336139,3632404⟩,
  ⟨3336077,3632347⟩,
  ⟨3336015,3632290⟩,
  ⟨3335952,3632233⟩,
  ⟨3335890,3632176⟩,
  ⟨3335827,3632119⟩,
  ⟨3335765,3632062⟩,
  ⟨3335702,3632005⟩,
  ⟨3335640,3631948⟩,
  ⟨3335578,3631892⟩,
  ⟨3335515,3631835⟩,
  ⟨3335453,3631778⟩,
  ⟨3335390,3631721⟩,
  ⟨3335328,3631664⟩,
  ⟨3335266,3631607⟩,
  ⟨3335203,3631550⟩,
  ⟨3335141,3631494⟩,
  ⟨3335079,3631437⟩,
  ⟨3335016,3631380⟩,
  ⟨3334954,3631323⟩,
  ⟨3334892,3631266⟩,
  ⟨3334829,3631210⟩,
  ⟨3334767,3631153⟩
]

theorem screenA106600Block09056_09088 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09056 screenA106600Boundary09088 screenA106600Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9056 screenA106600Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09088_09120 : List CellEndpoint := [
  ⟨3334705,3631096⟩,
  ⟨3334642,3631039⟩,
  ⟨3334580,3630982⟩,
  ⟨3334518,3630926⟩,
  ⟨3334455,3630869⟩,
  ⟨3334393,3630812⟩,
  ⟨3334331,3630755⟩,
  ⟨3334268,3630699⟩,
  ⟨3334206,3630642⟩,
  ⟨3334144,3630585⟩,
  ⟨3334082,3630528⟩,
  ⟨3334019,3630472⟩,
  ⟨3333957,3630415⟩,
  ⟨3333895,3630358⟩,
  ⟨3333833,3630301⟩,
  ⟨3333770,3630245⟩,
  ⟨3333708,3630188⟩,
  ⟨3333646,3630131⟩,
  ⟨3333584,3630075⟩,
  ⟨3333521,3630018⟩,
  ⟨3333459,3629961⟩,
  ⟨3333397,3629905⟩,
  ⟨3333335,3629848⟩,
  ⟨3333273,3629791⟩,
  ⟨3333210,3629735⟩,
  ⟨3333148,3629678⟩,
  ⟨3333086,3629621⟩,
  ⟨3333024,3629565⟩,
  ⟨3332962,3629508⟩,
  ⟨3332900,3629451⟩,
  ⟨3332837,3629395⟩,
  ⟨3332775,3629338⟩
]

theorem screenA106600Block09088_09120 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09088 screenA106600Boundary09120 screenA106600Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9088 screenA106600Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09120_09152 : List CellEndpoint := [
  ⟨3332713,3629282⟩,
  ⟨3332651,3629225⟩,
  ⟨3332589,3629168⟩,
  ⟨3332527,3629112⟩,
  ⟨3332465,3629055⟩,
  ⟨3332403,3628999⟩,
  ⟨3332340,3628942⟩,
  ⟨3332278,3628885⟩,
  ⟨3332216,3628829⟩,
  ⟨3332154,3628772⟩,
  ⟨3332092,3628716⟩,
  ⟨3332030,3628659⟩,
  ⟨3331968,3628603⟩,
  ⟨3331906,3628546⟩,
  ⟨3331844,3628489⟩,
  ⟨3331782,3628433⟩,
  ⟨3331720,3628376⟩,
  ⟨3331658,3628320⟩,
  ⟨3331595,3628263⟩,
  ⟨3331533,3628207⟩,
  ⟨3331471,3628150⟩,
  ⟨3331409,3628094⟩,
  ⟨3331347,3628037⟩,
  ⟨3331285,3627981⟩,
  ⟨3331223,3627924⟩,
  ⟨3331161,3627868⟩,
  ⟨3331099,3627811⟩,
  ⟨3331037,3627755⟩,
  ⟨3330975,3627698⟩,
  ⟨3330913,3627642⟩,
  ⟨3330851,3627586⟩,
  ⟨3330789,3627529⟩
]

theorem screenA106600Block09120_09152 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09120 screenA106600Boundary09152 screenA106600Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9120 screenA106600Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09152_09184 : List CellEndpoint := [
  ⟨3330727,3627473⟩,
  ⟨3330665,3627416⟩,
  ⟨3330603,3627360⟩,
  ⟨3330541,3627303⟩,
  ⟨3330479,3627247⟩,
  ⟨3330417,3627190⟩,
  ⟨3330355,3627134⟩,
  ⟨3330294,3627078⟩,
  ⟨3330232,3627021⟩,
  ⟨3330170,3626965⟩,
  ⟨3330108,3626908⟩,
  ⟨3330046,3626852⟩,
  ⟨3329984,3626796⟩,
  ⟨3329922,3626739⟩,
  ⟨3329860,3626683⟩,
  ⟨3329798,3626627⟩,
  ⟨3329736,3626570⟩,
  ⟨3329674,3626514⟩,
  ⟨3329613,3626458⟩,
  ⟨3329551,3626401⟩,
  ⟨3329489,3626345⟩,
  ⟨3329427,3626289⟩,
  ⟨3329365,3626232⟩,
  ⟨3329303,3626176⟩,
  ⟨3329241,3626120⟩,
  ⟨3329179,3626063⟩,
  ⟨3329118,3626007⟩,
  ⟨3329056,3625951⟩,
  ⟨3328994,3625894⟩,
  ⟨3328932,3625838⟩,
  ⟨3328870,3625782⟩,
  ⟨3328808,3625726⟩
]

theorem screenA106600Block09152_09184 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09152 screenA106600Boundary09184 screenA106600Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9152 screenA106600Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows09184_09216 : List CellEndpoint := [
  ⟨3328747,3625669⟩,
  ⟨3328685,3625613⟩,
  ⟨3328623,3625557⟩,
  ⟨3328561,3625500⟩,
  ⟨3328499,3625444⟩,
  ⟨3328438,3625388⟩,
  ⟨3328376,3625332⟩,
  ⟨3328314,3625275⟩,
  ⟨3328252,3625219⟩,
  ⟨3328191,3625163⟩,
  ⟨3328129,3625107⟩,
  ⟨3328067,3625051⟩,
  ⟨3328005,3624994⟩,
  ⟨3327944,3624938⟩,
  ⟨3327882,3624882⟩,
  ⟨3327820,3624826⟩,
  ⟨3327758,3624770⟩,
  ⟨3327697,3624713⟩,
  ⟨3327635,3624657⟩,
  ⟨3327573,3624601⟩,
  ⟨3327512,3624545⟩,
  ⟨3327450,3624489⟩,
  ⟨3327388,3624433⟩,
  ⟨3327327,3624376⟩,
  ⟨3327265,3624320⟩,
  ⟨3327203,3624264⟩,
  ⟨3327142,3624208⟩,
  ⟨3327080,3624152⟩,
  ⟨3327018,3624096⟩,
  ⟨3326957,3624040⟩,
  ⟨3326895,3623984⟩,
  ⟨3326833,3623927⟩
]

theorem screenA106600Block09184_09216 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09184 screenA106600Boundary09216 screenA106600Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 9184 screenA106600Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows08704_08768 : List CellEndpoint := screenA106600Rows08704_08736++screenA106600Rows08736_08768
theorem screenA106600Block08704_08768 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08704 screenA106600Boundary08768 screenA106600Rows08704_08768 :=
  screenA106600Block08704_08736.append screenA106600Block08736_08768

def screenA106600Rows08768_08832 : List CellEndpoint := screenA106600Rows08768_08800++screenA106600Rows08800_08832
theorem screenA106600Block08768_08832 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08768 screenA106600Boundary08832 screenA106600Rows08768_08832 :=
  screenA106600Block08768_08800.append screenA106600Block08800_08832

def screenA106600Rows08704_08832 : List CellEndpoint := screenA106600Rows08704_08768++screenA106600Rows08768_08832
theorem screenA106600Block08704_08832 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08704 screenA106600Boundary08832 screenA106600Rows08704_08832 :=
  screenA106600Block08704_08768.append screenA106600Block08768_08832

def screenA106600Rows08832_08896 : List CellEndpoint := screenA106600Rows08832_08864++screenA106600Rows08864_08896
theorem screenA106600Block08832_08896 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08832 screenA106600Boundary08896 screenA106600Rows08832_08896 :=
  screenA106600Block08832_08864.append screenA106600Block08864_08896

def screenA106600Rows08896_08960 : List CellEndpoint := screenA106600Rows08896_08928++screenA106600Rows08928_08960
theorem screenA106600Block08896_08960 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08896 screenA106600Boundary08960 screenA106600Rows08896_08960 :=
  screenA106600Block08896_08928.append screenA106600Block08928_08960

def screenA106600Rows08832_08960 : List CellEndpoint := screenA106600Rows08832_08896++screenA106600Rows08896_08960
theorem screenA106600Block08832_08960 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08832 screenA106600Boundary08960 screenA106600Rows08832_08960 :=
  screenA106600Block08832_08896.append screenA106600Block08896_08960

def screenA106600Rows08704_08960 : List CellEndpoint := screenA106600Rows08704_08832++screenA106600Rows08832_08960
theorem screenA106600Block08704_08960 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08704 screenA106600Boundary08960 screenA106600Rows08704_08960 :=
  screenA106600Block08704_08832.append screenA106600Block08832_08960

def screenA106600Rows08960_09024 : List CellEndpoint := screenA106600Rows08960_08992++screenA106600Rows08992_09024
theorem screenA106600Block08960_09024 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08960 screenA106600Boundary09024 screenA106600Rows08960_09024 :=
  screenA106600Block08960_08992.append screenA106600Block08992_09024

def screenA106600Rows09024_09088 : List CellEndpoint := screenA106600Rows09024_09056++screenA106600Rows09056_09088
theorem screenA106600Block09024_09088 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09024 screenA106600Boundary09088 screenA106600Rows09024_09088 :=
  screenA106600Block09024_09056.append screenA106600Block09056_09088

def screenA106600Rows08960_09088 : List CellEndpoint := screenA106600Rows08960_09024++screenA106600Rows09024_09088
theorem screenA106600Block08960_09088 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08960 screenA106600Boundary09088 screenA106600Rows08960_09088 :=
  screenA106600Block08960_09024.append screenA106600Block09024_09088

def screenA106600Rows09088_09152 : List CellEndpoint := screenA106600Rows09088_09120++screenA106600Rows09120_09152
theorem screenA106600Block09088_09152 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09088 screenA106600Boundary09152 screenA106600Rows09088_09152 :=
  screenA106600Block09088_09120.append screenA106600Block09120_09152

def screenA106600Rows09152_09216 : List CellEndpoint := screenA106600Rows09152_09184++screenA106600Rows09184_09216
theorem screenA106600Block09152_09216 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09152 screenA106600Boundary09216 screenA106600Rows09152_09216 :=
  screenA106600Block09152_09184.append screenA106600Block09184_09216

def screenA106600Rows09088_09216 : List CellEndpoint := screenA106600Rows09088_09152++screenA106600Rows09152_09216
theorem screenA106600Block09088_09216 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09088 screenA106600Boundary09216 screenA106600Rows09088_09216 :=
  screenA106600Block09088_09152.append screenA106600Block09152_09216

def screenA106600Rows08960_09216 : List CellEndpoint := screenA106600Rows08960_09088++screenA106600Rows09088_09216
theorem screenA106600Block08960_09216 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08960 screenA106600Boundary09216 screenA106600Rows08960_09216 :=
  screenA106600Block08960_09088.append screenA106600Block09088_09216

def screenA106600Rows08704_09216 : List CellEndpoint := screenA106600Rows08704_08960++screenA106600Rows08960_09216
theorem screenA106600Block08704_09216 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08704 screenA106600Boundary09216 screenA106600Rows08704_09216 :=
  screenA106600Block08704_08960.append screenA106600Block08960_09216

end V8.RealModel.ScreenGrid
