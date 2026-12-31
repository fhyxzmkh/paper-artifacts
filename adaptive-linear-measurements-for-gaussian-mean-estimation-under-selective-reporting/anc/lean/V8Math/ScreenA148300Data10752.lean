import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows10752_10784 : List CellEndpoint := [
  ⟨3338396,3636683⟩,
  ⟨3338343,3636635⟩,
  ⟨3338290,3636587⟩,
  ⟨3338236,3636539⟩,
  ⟨3338183,3636491⟩,
  ⟨3338130,3636444⟩,
  ⟨3338077,3636396⟩,
  ⟨3338023,3636348⟩,
  ⟨3337970,3636300⟩,
  ⟨3337917,3636252⟩,
  ⟨3337864,3636204⟩,
  ⟨3337811,3636156⟩,
  ⟨3337757,3636108⟩,
  ⟨3337704,3636060⟩,
  ⟨3337651,3636012⟩,
  ⟨3337598,3635965⟩,
  ⟨3337545,3635917⟩,
  ⟨3337491,3635869⟩,
  ⟨3337438,3635821⟩,
  ⟨3337385,3635773⟩,
  ⟨3337332,3635725⟩,
  ⟨3337279,3635677⟩,
  ⟨3337225,3635630⟩,
  ⟨3337172,3635582⟩,
  ⟨3337119,3635534⟩,
  ⟨3337066,3635486⟩,
  ⟨3337013,3635438⟩,
  ⟨3336960,3635390⟩,
  ⟨3336906,3635342⟩,
  ⟨3336853,3635295⟩,
  ⟨3336800,3635247⟩,
  ⟨3336747,3635199⟩
]

theorem screenA148300Block10752_10784 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10752 screenA148300Boundary10784 screenA148300Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10752 screenA148300Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10784_10816 : List CellEndpoint := [
  ⟨3336694,3635151⟩,
  ⟨3336641,3635103⟩,
  ⟨3336587,3635056⟩,
  ⟨3336534,3635008⟩,
  ⟨3336481,3634960⟩,
  ⟨3336428,3634912⟩,
  ⟨3336375,3634864⟩,
  ⟨3336322,3634817⟩,
  ⟨3336269,3634769⟩,
  ⟨3336216,3634721⟩,
  ⟨3336162,3634673⟩,
  ⟨3336109,3634626⟩,
  ⟨3336056,3634578⟩,
  ⟨3336003,3634530⟩,
  ⟨3335950,3634482⟩,
  ⟨3335897,3634434⟩,
  ⟨3335844,3634387⟩,
  ⟨3335791,3634339⟩,
  ⟨3335738,3634291⟩,
  ⟨3335685,3634244⟩,
  ⟨3335632,3634196⟩,
  ⟨3335579,3634148⟩,
  ⟨3335526,3634100⟩,
  ⟨3335472,3634053⟩,
  ⟨3335419,3634005⟩,
  ⟨3335366,3633957⟩,
  ⟨3335313,3633909⟩,
  ⟨3335260,3633862⟩,
  ⟨3335207,3633814⟩,
  ⟨3335154,3633766⟩,
  ⟨3335101,3633719⟩,
  ⟨3335048,3633671⟩
]

theorem screenA148300Block10784_10816 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10784 screenA148300Boundary10816 screenA148300Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10784 screenA148300Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10816_10848 : List CellEndpoint := [
  ⟨3334995,3633623⟩,
  ⟨3334942,3633576⟩,
  ⟨3334889,3633528⟩,
  ⟨3334836,3633480⟩,
  ⟨3334783,3633433⟩,
  ⟨3334730,3633385⟩,
  ⟨3334677,3633337⟩,
  ⟨3334624,3633290⟩,
  ⟨3334571,3633242⟩,
  ⟨3334518,3633194⟩,
  ⟨3334465,3633147⟩,
  ⟨3334412,3633099⟩,
  ⟨3334359,3633051⟩,
  ⟨3334306,3633004⟩,
  ⟨3334253,3632956⟩,
  ⟨3334200,3632908⟩,
  ⟨3334147,3632861⟩,
  ⟨3334094,3632813⟩,
  ⟨3334041,3632766⟩,
  ⟨3333988,3632718⟩,
  ⟨3333935,3632670⟩,
  ⟨3333882,3632623⟩,
  ⟨3333830,3632575⟩,
  ⟨3333777,3632527⟩,
  ⟨3333724,3632480⟩,
  ⟨3333671,3632432⟩,
  ⟨3333618,3632385⟩,
  ⟨3333565,3632337⟩,
  ⟨3333512,3632290⟩,
  ⟨3333459,3632242⟩,
  ⟨3333406,3632194⟩,
  ⟨3333353,3632147⟩
]

theorem screenA148300Block10816_10848 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10816 screenA148300Boundary10848 screenA148300Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10816 screenA148300Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10848_10880 : List CellEndpoint := [
  ⟨3333300,3632099⟩,
  ⟨3333247,3632052⟩,
  ⟨3333195,3632004⟩,
  ⟨3333142,3631957⟩,
  ⟨3333089,3631909⟩,
  ⟨3333036,3631861⟩,
  ⟨3332983,3631814⟩,
  ⟨3332930,3631766⟩,
  ⟨3332877,3631719⟩,
  ⟨3332824,3631671⟩,
  ⟨3332772,3631624⟩,
  ⟨3332719,3631576⟩,
  ⟨3332666,3631529⟩,
  ⟨3332613,3631481⟩,
  ⟨3332560,3631434⟩,
  ⟨3332507,3631386⟩,
  ⟨3332454,3631339⟩,
  ⟨3332402,3631291⟩,
  ⟨3332349,3631244⟩,
  ⟨3332296,3631196⟩,
  ⟨3332243,3631149⟩,
  ⟨3332190,3631101⟩,
  ⟨3332138,3631054⟩,
  ⟨3332085,3631006⟩,
  ⟨3332032,3630959⟩,
  ⟨3331979,3630911⟩,
  ⟨3331926,3630864⟩,
  ⟨3331873,3630816⟩,
  ⟨3331821,3630769⟩,
  ⟨3331768,3630721⟩,
  ⟨3331715,3630674⟩,
  ⟨3331662,3630627⟩
]

theorem screenA148300Block10848_10880 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10848 screenA148300Boundary10880 screenA148300Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10848 screenA148300Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10880_10912 : List CellEndpoint := [
  ⟨3331610,3630579⟩,
  ⟨3331557,3630532⟩,
  ⟨3331504,3630484⟩,
  ⟨3331451,3630437⟩,
  ⟨3331398,3630389⟩,
  ⟨3331346,3630342⟩,
  ⟨3331293,3630295⟩,
  ⟨3331240,3630247⟩,
  ⟨3331187,3630200⟩,
  ⟨3331135,3630152⟩,
  ⟨3331082,3630105⟩,
  ⟨3331029,3630058⟩,
  ⟨3330976,3630010⟩,
  ⟨3330924,3629963⟩,
  ⟨3330871,3629915⟩,
  ⟨3330818,3629868⟩,
  ⟨3330765,3629821⟩,
  ⟨3330713,3629773⟩,
  ⟨3330660,3629726⟩,
  ⟨3330607,3629678⟩,
  ⟨3330555,3629631⟩,
  ⟨3330502,3629584⟩,
  ⟨3330449,3629536⟩,
  ⟨3330396,3629489⟩,
  ⟨3330344,3629442⟩,
  ⟨3330291,3629394⟩,
  ⟨3330238,3629347⟩,
  ⟨3330186,3629300⟩,
  ⟨3330133,3629252⟩,
  ⟨3330080,3629205⟩,
  ⟨3330028,3629158⟩,
  ⟨3329975,3629110⟩
]

theorem screenA148300Block10880_10912 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10880 screenA148300Boundary10912 screenA148300Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10880 screenA148300Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10912_10944 : List CellEndpoint := [
  ⟨3329922,3629063⟩,
  ⟨3329870,3629016⟩,
  ⟨3329817,3628968⟩,
  ⟨3329764,3628921⟩,
  ⟨3329712,3628874⟩,
  ⟨3329659,3628826⟩,
  ⟨3329606,3628779⟩,
  ⟨3329554,3628732⟩,
  ⟨3329501,3628685⟩,
  ⟨3329448,3628637⟩,
  ⟨3329396,3628590⟩,
  ⟨3329343,3628543⟩,
  ⟨3329291,3628495⟩,
  ⟨3329238,3628448⟩,
  ⟨3329185,3628401⟩,
  ⟨3329133,3628354⟩,
  ⟨3329080,3628306⟩,
  ⟨3329028,3628259⟩,
  ⟨3328975,3628212⟩,
  ⟨3328922,3628165⟩,
  ⟨3328870,3628117⟩,
  ⟨3328817,3628070⟩,
  ⟨3328765,3628023⟩,
  ⟨3328712,3627976⟩,
  ⟨3328659,3627928⟩,
  ⟨3328607,3627881⟩,
  ⟨3328554,3627834⟩,
  ⟨3328502,3627787⟩,
  ⟨3328449,3627739⟩,
  ⟨3328397,3627692⟩,
  ⟨3328344,3627645⟩,
  ⟨3328291,3627598⟩
]

theorem screenA148300Block10912_10944 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10912 screenA148300Boundary10944 screenA148300Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10912 screenA148300Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10944_10976 : List CellEndpoint := [
  ⟨3328239,3627551⟩,
  ⟨3328186,3627503⟩,
  ⟨3328134,3627456⟩,
  ⟨3328081,3627409⟩,
  ⟨3328029,3627362⟩,
  ⟨3327976,3627315⟩,
  ⟨3327924,3627268⟩,
  ⟨3327871,3627220⟩,
  ⟨3327819,3627173⟩,
  ⟨3327766,3627126⟩,
  ⟨3327714,3627079⟩,
  ⟨3327661,3627032⟩,
  ⟨3327609,3626985⟩,
  ⟨3327556,3626937⟩,
  ⟨3327504,3626890⟩,
  ⟨3327451,3626843⟩,
  ⟨3327399,3626796⟩,
  ⟨3327346,3626749⟩,
  ⟨3327294,3626702⟩,
  ⟨3327241,3626655⟩,
  ⟨3327189,3626607⟩,
  ⟨3327136,3626560⟩,
  ⟨3327084,3626513⟩,
  ⟨3327031,3626466⟩,
  ⟨3326979,3626419⟩,
  ⟨3326926,3626372⟩,
  ⟨3326874,3626325⟩,
  ⟨3326822,3626278⟩,
  ⟨3326769,3626231⟩,
  ⟨3326717,3626183⟩,
  ⟨3326664,3626136⟩,
  ⟨3326612,3626089⟩
]

theorem screenA148300Block10944_10976 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10944 screenA148300Boundary10976 screenA148300Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10944 screenA148300Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10976_11008 : List CellEndpoint := [
  ⟨3326559,3626042⟩,
  ⟨3326507,3625995⟩,
  ⟨3326455,3625948⟩,
  ⟨3326402,3625901⟩,
  ⟨3326350,3625854⟩,
  ⟨3326297,3625807⟩,
  ⟨3326245,3625760⟩,
  ⟨3326192,3625713⟩,
  ⟨3326140,3625666⟩,
  ⟨3326088,3625619⟩,
  ⟨3326035,3625572⟩,
  ⟨3325983,3625525⟩,
  ⟨3325931,3625478⟩,
  ⟨3325878,3625431⟩,
  ⟨3325826,3625383⟩,
  ⟨3325773,3625336⟩,
  ⟨3325721,3625289⟩,
  ⟨3325669,3625242⟩,
  ⟨3325616,3625195⟩,
  ⟨3325564,3625148⟩,
  ⟨3325512,3625101⟩,
  ⟨3325459,3625054⟩,
  ⟨3325407,3625007⟩,
  ⟨3325355,3624960⟩,
  ⟨3325302,3624913⟩,
  ⟨3325250,3624866⟩,
  ⟨3325198,3624819⟩,
  ⟨3325145,3624772⟩,
  ⟨3325093,3624725⟩,
  ⟨3325041,3624678⟩,
  ⟨3324988,3624632⟩,
  ⟨3324936,3624585⟩
]

theorem screenA148300Block10976_11008 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10976 screenA148300Boundary11008 screenA148300Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 10976 screenA148300Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11008_11040 : List CellEndpoint := [
  ⟨3324884,3624538⟩,
  ⟨3324831,3624491⟩,
  ⟨3324779,3624444⟩,
  ⟨3324727,3624397⟩,
  ⟨3324674,3624350⟩,
  ⟨3324622,3624303⟩,
  ⟨3324570,3624256⟩,
  ⟨3324517,3624209⟩,
  ⟨3324465,3624162⟩,
  ⟨3324413,3624115⟩,
  ⟨3324361,3624068⟩,
  ⟨3324308,3624021⟩,
  ⟨3324256,3623974⟩,
  ⟨3324204,3623927⟩,
  ⟨3324152,3623881⟩,
  ⟨3324099,3623834⟩,
  ⟨3324047,3623787⟩,
  ⟨3323995,3623740⟩,
  ⟨3323943,3623693⟩,
  ⟨3323890,3623646⟩,
  ⟨3323838,3623599⟩,
  ⟨3323786,3623552⟩,
  ⟨3323734,3623505⟩,
  ⟨3323681,3623459⟩,
  ⟨3323629,3623412⟩,
  ⟨3323577,3623365⟩,
  ⟨3323525,3623318⟩,
  ⟨3323473,3623271⟩,
  ⟨3323420,3623224⟩,
  ⟨3323368,3623177⟩,
  ⟨3323316,3623131⟩,
  ⟨3323264,3623084⟩
]

theorem screenA148300Block11008_11040 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11008 screenA148300Boundary11040 screenA148300Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11008 screenA148300Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11040_11072 : List CellEndpoint := [
  ⟨3323212,3623037⟩,
  ⟨3323159,3622990⟩,
  ⟨3323107,3622943⟩,
  ⟨3323055,3622896⟩,
  ⟨3323003,3622849⟩,
  ⟨3322951,3622803⟩,
  ⟨3322898,3622756⟩,
  ⟨3322846,3622709⟩,
  ⟨3322794,3622662⟩,
  ⟨3322742,3622615⟩,
  ⟨3322690,3622569⟩,
  ⟨3322638,3622522⟩,
  ⟨3322585,3622475⟩,
  ⟨3322533,3622428⟩,
  ⟨3322481,3622381⟩,
  ⟨3322429,3622335⟩,
  ⟨3322377,3622288⟩,
  ⟨3322325,3622241⟩,
  ⟨3322273,3622194⟩,
  ⟨3322220,3622148⟩,
  ⟨3322168,3622101⟩,
  ⟨3322116,3622054⟩,
  ⟨3322064,3622007⟩,
  ⟨3322012,3621960⟩,
  ⟨3321960,3621914⟩,
  ⟨3321908,3621867⟩,
  ⟨3321856,3621820⟩,
  ⟨3321804,3621773⟩,
  ⟨3321751,3621727⟩,
  ⟨3321699,3621680⟩,
  ⟨3321647,3621633⟩,
  ⟨3321595,3621587⟩
]

theorem screenA148300Block11040_11072 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11040 screenA148300Boundary11072 screenA148300Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11040 screenA148300Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11072_11104 : List CellEndpoint := [
  ⟨3321543,3621540⟩,
  ⟨3321491,3621493⟩,
  ⟨3321439,3621446⟩,
  ⟨3321387,3621400⟩,
  ⟨3321335,3621353⟩,
  ⟨3321283,3621306⟩,
  ⟨3321231,3621260⟩,
  ⟨3321179,3621213⟩,
  ⟨3321127,3621166⟩,
  ⟨3321075,3621119⟩,
  ⟨3321022,3621073⟩,
  ⟨3320970,3621026⟩,
  ⟨3320918,3620979⟩,
  ⟨3320866,3620933⟩,
  ⟨3320814,3620886⟩,
  ⟨3320762,3620839⟩,
  ⟨3320710,3620793⟩,
  ⟨3320658,3620746⟩,
  ⟨3320606,3620699⟩,
  ⟨3320554,3620653⟩,
  ⟨3320502,3620606⟩,
  ⟨3320450,3620559⟩,
  ⟨3320398,3620513⟩,
  ⟨3320346,3620466⟩,
  ⟨3320294,3620420⟩,
  ⟨3320242,3620373⟩,
  ⟨3320190,3620326⟩,
  ⟨3320138,3620280⟩,
  ⟨3320086,3620233⟩,
  ⟨3320034,3620186⟩,
  ⟨3319982,3620140⟩,
  ⟨3319930,3620093⟩
]

theorem screenA148300Block11072_11104 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11072 screenA148300Boundary11104 screenA148300Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11072 screenA148300Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11104_11136 : List CellEndpoint := [
  ⟨3319878,3620047⟩,
  ⟨3319826,3620000⟩,
  ⟨3319774,3619953⟩,
  ⟨3319722,3619907⟩,
  ⟨3319670,3619860⟩,
  ⟨3319619,3619814⟩,
  ⟨3319567,3619767⟩,
  ⟨3319515,3619720⟩,
  ⟨3319463,3619674⟩,
  ⟨3319411,3619627⟩,
  ⟨3319359,3619581⟩,
  ⟨3319307,3619534⟩,
  ⟨3319255,3619488⟩,
  ⟨3319203,3619441⟩,
  ⟨3319151,3619394⟩,
  ⟨3319099,3619348⟩,
  ⟨3319047,3619301⟩,
  ⟨3318995,3619255⟩,
  ⟨3318944,3619208⟩,
  ⟨3318892,3619162⟩,
  ⟨3318840,3619115⟩,
  ⟨3318788,3619069⟩,
  ⟨3318736,3619022⟩,
  ⟨3318684,3618976⟩,
  ⟨3318632,3618929⟩,
  ⟨3318580,3618883⟩,
  ⟨3318529,3618836⟩,
  ⟨3318477,3618790⟩,
  ⟨3318425,3618743⟩,
  ⟨3318373,3618697⟩,
  ⟨3318321,3618650⟩,
  ⟨3318269,3618604⟩
]

theorem screenA148300Block11104_11136 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11104 screenA148300Boundary11136 screenA148300Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11104 screenA148300Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11136_11168 : List CellEndpoint := [
  ⟨3318217,3618557⟩,
  ⟨3318166,3618511⟩,
  ⟨3318114,3618464⟩,
  ⟨3318062,3618418⟩,
  ⟨3318010,3618371⟩,
  ⟨3317958,3618325⟩,
  ⟨3317906,3618278⟩,
  ⟨3317855,3618232⟩,
  ⟨3317803,3618185⟩,
  ⟨3317751,3618139⟩,
  ⟨3317699,3618092⟩,
  ⟨3317647,3618046⟩,
  ⟨3317595,3618000⟩,
  ⟨3317544,3617953⟩,
  ⟨3317492,3617907⟩,
  ⟨3317440,3617860⟩,
  ⟨3317388,3617814⟩,
  ⟨3317336,3617767⟩,
  ⟨3317285,3617721⟩,
  ⟨3317233,3617675⟩,
  ⟨3317181,3617628⟩,
  ⟨3317129,3617582⟩,
  ⟨3317077,3617535⟩,
  ⟨3317026,3617489⟩,
  ⟨3316974,3617442⟩,
  ⟨3316922,3617396⟩,
  ⟨3316870,3617350⟩,
  ⟨3316819,3617303⟩,
  ⟨3316767,3617257⟩,
  ⟨3316715,3617211⟩,
  ⟨3316663,3617164⟩,
  ⟨3316612,3617118⟩
]

theorem screenA148300Block11136_11168 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11136 screenA148300Boundary11168 screenA148300Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11136 screenA148300Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11168_11200 : List CellEndpoint := [
  ⟨3316560,3617071⟩,
  ⟨3316508,3617025⟩,
  ⟨3316456,3616979⟩,
  ⟨3316405,3616932⟩,
  ⟨3316353,3616886⟩,
  ⟨3316301,3616840⟩,
  ⟨3316250,3616793⟩,
  ⟨3316198,3616747⟩,
  ⟨3316146,3616701⟩,
  ⟨3316094,3616654⟩,
  ⟨3316043,3616608⟩,
  ⟨3315991,3616562⟩,
  ⟨3315939,3616515⟩,
  ⟨3315888,3616469⟩,
  ⟨3315836,3616423⟩,
  ⟨3315784,3616376⟩,
  ⟨3315733,3616330⟩,
  ⟨3315681,3616284⟩,
  ⟨3315629,3616237⟩,
  ⟨3315577,3616191⟩,
  ⟨3315526,3616145⟩,
  ⟨3315474,3616098⟩,
  ⟨3315422,3616052⟩,
  ⟨3315371,3616006⟩,
  ⟨3315319,3615960⟩,
  ⟨3315268,3615913⟩,
  ⟨3315216,3615867⟩,
  ⟨3315164,3615821⟩,
  ⟨3315113,3615774⟩,
  ⟨3315061,3615728⟩,
  ⟨3315009,3615682⟩,
  ⟨3314958,3615636⟩
]

theorem screenA148300Block11168_11200 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11168 screenA148300Boundary11200 screenA148300Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11168 screenA148300Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11200_11232 : List CellEndpoint := [
  ⟨3314906,3615589⟩,
  ⟨3314854,3615543⟩,
  ⟨3314803,3615497⟩,
  ⟨3314751,3615451⟩,
  ⟨3314700,3615404⟩,
  ⟨3314648,3615358⟩,
  ⟨3314596,3615312⟩,
  ⟨3314545,3615266⟩,
  ⟨3314493,3615219⟩,
  ⟨3314442,3615173⟩,
  ⟨3314390,3615127⟩,
  ⟨3314338,3615081⟩,
  ⟨3314287,3615035⟩,
  ⟨3314235,3614988⟩,
  ⟨3314184,3614942⟩,
  ⟨3314132,3614896⟩,
  ⟨3314081,3614850⟩,
  ⟨3314029,3614804⟩,
  ⟨3313977,3614757⟩,
  ⟨3313926,3614711⟩,
  ⟨3313874,3614665⟩,
  ⟨3313823,3614619⟩,
  ⟨3313771,3614573⟩,
  ⟨3313720,3614526⟩,
  ⟨3313668,3614480⟩,
  ⟨3313617,3614434⟩,
  ⟨3313565,3614388⟩,
  ⟨3313513,3614342⟩,
  ⟨3313462,3614296⟩,
  ⟨3313410,3614249⟩,
  ⟨3313359,3614203⟩,
  ⟨3313307,3614157⟩
]

theorem screenA148300Block11200_11232 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11200 screenA148300Boundary11232 screenA148300Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11200 screenA148300Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows11232_11264 : List CellEndpoint := [
  ⟨3313256,3614111⟩,
  ⟨3313204,3614065⟩,
  ⟨3313153,3614019⟩,
  ⟨3313101,3613973⟩,
  ⟨3313050,3613927⟩,
  ⟨3312998,3613880⟩,
  ⟨3312947,3613834⟩,
  ⟨3312895,3613788⟩,
  ⟨3312844,3613742⟩,
  ⟨3312792,3613696⟩,
  ⟨3312741,3613650⟩,
  ⟨3312690,3613604⟩,
  ⟨3312638,3613558⟩,
  ⟨3312587,3613512⟩,
  ⟨3312535,3613465⟩,
  ⟨3312484,3613419⟩,
  ⟨3312432,3613373⟩,
  ⟨3312381,3613327⟩,
  ⟨3312329,3613281⟩,
  ⟨3312278,3613235⟩,
  ⟨3312226,3613189⟩,
  ⟨3312175,3613143⟩,
  ⟨3312124,3613097⟩,
  ⟨3312072,3613051⟩,
  ⟨3312021,3613005⟩,
  ⟨3311969,3612959⟩,
  ⟨3311918,3612913⟩,
  ⟨3311867,3612867⟩,
  ⟨3311815,3612821⟩,
  ⟨3311764,3612774⟩,
  ⟨3311712,3612728⟩,
  ⟨3311661,3612682⟩
]

theorem screenA148300Block11232_11264 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11232 screenA148300Boundary11264 screenA148300Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 11232 screenA148300Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows10752_10816 : List CellEndpoint := screenA148300Rows10752_10784++screenA148300Rows10784_10816
theorem screenA148300Block10752_10816 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10752 screenA148300Boundary10816 screenA148300Rows10752_10816 :=
  screenA148300Block10752_10784.append screenA148300Block10784_10816

def screenA148300Rows10816_10880 : List CellEndpoint := screenA148300Rows10816_10848++screenA148300Rows10848_10880
theorem screenA148300Block10816_10880 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10816 screenA148300Boundary10880 screenA148300Rows10816_10880 :=
  screenA148300Block10816_10848.append screenA148300Block10848_10880

def screenA148300Rows10752_10880 : List CellEndpoint := screenA148300Rows10752_10816++screenA148300Rows10816_10880
theorem screenA148300Block10752_10880 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10752 screenA148300Boundary10880 screenA148300Rows10752_10880 :=
  screenA148300Block10752_10816.append screenA148300Block10816_10880

def screenA148300Rows10880_10944 : List CellEndpoint := screenA148300Rows10880_10912++screenA148300Rows10912_10944
theorem screenA148300Block10880_10944 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10880 screenA148300Boundary10944 screenA148300Rows10880_10944 :=
  screenA148300Block10880_10912.append screenA148300Block10912_10944

def screenA148300Rows10944_11008 : List CellEndpoint := screenA148300Rows10944_10976++screenA148300Rows10976_11008
theorem screenA148300Block10944_11008 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10944 screenA148300Boundary11008 screenA148300Rows10944_11008 :=
  screenA148300Block10944_10976.append screenA148300Block10976_11008

def screenA148300Rows10880_11008 : List CellEndpoint := screenA148300Rows10880_10944++screenA148300Rows10944_11008
theorem screenA148300Block10880_11008 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10880 screenA148300Boundary11008 screenA148300Rows10880_11008 :=
  screenA148300Block10880_10944.append screenA148300Block10944_11008

def screenA148300Rows10752_11008 : List CellEndpoint := screenA148300Rows10752_10880++screenA148300Rows10880_11008
theorem screenA148300Block10752_11008 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10752 screenA148300Boundary11008 screenA148300Rows10752_11008 :=
  screenA148300Block10752_10880.append screenA148300Block10880_11008

def screenA148300Rows11008_11072 : List CellEndpoint := screenA148300Rows11008_11040++screenA148300Rows11040_11072
theorem screenA148300Block11008_11072 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11008 screenA148300Boundary11072 screenA148300Rows11008_11072 :=
  screenA148300Block11008_11040.append screenA148300Block11040_11072

def screenA148300Rows11072_11136 : List CellEndpoint := screenA148300Rows11072_11104++screenA148300Rows11104_11136
theorem screenA148300Block11072_11136 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11072 screenA148300Boundary11136 screenA148300Rows11072_11136 :=
  screenA148300Block11072_11104.append screenA148300Block11104_11136

def screenA148300Rows11008_11136 : List CellEndpoint := screenA148300Rows11008_11072++screenA148300Rows11072_11136
theorem screenA148300Block11008_11136 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11008 screenA148300Boundary11136 screenA148300Rows11008_11136 :=
  screenA148300Block11008_11072.append screenA148300Block11072_11136

def screenA148300Rows11136_11200 : List CellEndpoint := screenA148300Rows11136_11168++screenA148300Rows11168_11200
theorem screenA148300Block11136_11200 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11136 screenA148300Boundary11200 screenA148300Rows11136_11200 :=
  screenA148300Block11136_11168.append screenA148300Block11168_11200

def screenA148300Rows11200_11264 : List CellEndpoint := screenA148300Rows11200_11232++screenA148300Rows11232_11264
theorem screenA148300Block11200_11264 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11200 screenA148300Boundary11264 screenA148300Rows11200_11264 :=
  screenA148300Block11200_11232.append screenA148300Block11232_11264

def screenA148300Rows11136_11264 : List CellEndpoint := screenA148300Rows11136_11200++screenA148300Rows11200_11264
theorem screenA148300Block11136_11264 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11136 screenA148300Boundary11264 screenA148300Rows11136_11264 :=
  screenA148300Block11136_11200.append screenA148300Block11200_11264

def screenA148300Rows11008_11264 : List CellEndpoint := screenA148300Rows11008_11136++screenA148300Rows11136_11264
theorem screenA148300Block11008_11264 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11008 screenA148300Boundary11264 screenA148300Rows11008_11264 :=
  screenA148300Block11008_11136.append screenA148300Block11136_11264

def screenA148300Rows10752_11264 : List CellEndpoint := screenA148300Rows10752_11008++screenA148300Rows11008_11264
theorem screenA148300Block10752_11264 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10752 screenA148300Boundary11264 screenA148300Rows10752_11264 :=
  screenA148300Block10752_11008.append screenA148300Block11008_11264

end V8.RealModel.ScreenGrid
